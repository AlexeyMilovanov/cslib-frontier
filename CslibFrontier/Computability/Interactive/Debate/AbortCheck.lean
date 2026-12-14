/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Time.Countdown
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists

/-!
# The verifier's abort check and the honest proposer's count as oracle machines

After an abort in the round after the prefix `bits`, the verifier of `Debate.run`
(`Cslib.Interactive.Debate.verdict`: the rule of [BrownCohenIrvingPiliouras2024, Figure 1] after an
abort, with the claim on a grid) samples the step after `bits` `r` times and accepts when the claim
`claim / N` and the sample mean differ by less than its tolerance. This module takes the tolerance
as `1 / (4 d)` for a natural number `d`, as at `Params.figure1`. Over the naturals the test is
`|X - acc| < Z` with `X = 4 d claim r`, `acc = 4 d N count` and `Z = N r`, so the machine keeps a
running sum and adds `B = 4 d N` on each `true` reply. The honest proposer's count in one round
(`proposerCount`) is the same sampling loop with increment `1`, and outputs the sum.

## Main definitions

* `AbortCheckInput`, `encAbortCheckInput`: the prefix and the numbers `claim`, `N`, `r`, `d`.
* `abortCheck`: the whole check as a function oracle program, `r` rounds of
  `Cslib.Probability.countdownStep`.
* `stepCodec`: the step law's queries on word requests, with one-bit replies.
* `ProposerCountInput`, `encProposerCountInput`, `proposerCount`: the honest proposer's count in
  one round, the same loop with increment `1` and the count as output.

## Main results

* `evalWith_abortCheck`: against any stateless function oracle, the abort check counts a reply by
  its first bit, an empty reply as `false`.
* `evalWith_adapt_abortCheck`: read through `stepCodec`, under the step law, the abort check has
  the law of `verdict`.
* `exists_computesOracleInTimeAndQueriesOn_abortCheck`: one machine runs the abort check within
  a constant times `(r + 1) (|bits| + ℓ + 1) + (ℓ + 1) ^ 3` steps with at most `r` queries, where
  `ℓ` is the bit length of the four numbers; the loop is
  `Cslib.Probability.exists_computesOracleInTimeAndQueriesOn_countdown`.
* `evalWith_proposerCount`, `evalWith_adapt_proposerCount`: the proposer's count against any
  stateless function oracle, and, read through `stepCodec`, the law of the honest proposer's claim.
* `exists_computesOracleInTimeAndQueriesOn_proposerCount`: one machine computes the proposer's
  count within a constant times `(R + 1) (|bits| + ℓ + 1)` steps with at most `R` queries, where
  `ℓ` is the bit length of `R`, a step toward the source's prover time.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, *Scalable AI safety via doubly-efficient debate*,
  Section 6 and Appendix D][BrownCohenIrvingPiliouras2024]
-/

public section

namespace Cslib.Interactive.Debate

open Cslib.Encoding Cslib.Probability
open OracleComp (sumHandler)

/-- The abort check's input: the prefix, the claim, the grid size `N`, the sample count `r` and
the tolerance parameter `d`. -/
structure AbortCheckInput where
  /-- The prefix after which the step is sampled. -/
  bits : List Bool
  /-- The claim, a number of grid points. -/
  claim : ℕ
  /-- The grid size `N`. -/
  grid : ℕ
  /-- The sample count `r`. -/
  samples : ℕ
  /-- The tolerance is `1 / (4 d)`. -/
  d : ℕ

/-- The abort check's input as the framed tuple `(bits, claim, N, r, d)`, with the four numbers in
binary. -/
enc_structure encAbortCheckInput : AbortCheckInput where
  bits : encBits,
  claim : encNat,
  grid : encNat,
  samples : encNat,
  d : encNat

/-- The total bit length of the four numbers of the input. -/
@[expose] def AbortCheckInput.numLength (v : AbortCheckInput) : ℕ :=
  (encNat v.claim).length + (encNat v.grid).length + (encNat v.samples).length +
    (encNat v.d).length

/-- The state of the abort check's loop: the prefix, the increment `B`, the running sum and the
number of samples left. -/
private structure AbortLoopState where
  /-- The prefix after which the step is sampled. -/
  bits : List Bool
  /-- The increment `B = 4 d N` added on each `true` reply. -/
  inc : ℕ
  /-- The running sum, `B` times the number of `true` replies so far. -/
  acc : ℕ
  /-- The number of samples left. -/
  remaining : ℕ

/-- The loop state as the framed tuple of the prefix and the three numbers. -/
private enc_structure encAbortLoopState : AbortLoopState where
  bits : encBits,
  inc : encNat,
  acc : encNat,
  remaining : encNat

/-- The update after one sample, from the old state and the kept reply: the increment is added
to the running sum when the reply's first bit is `true`, and the counter goes down by one. An empty
reply, which a function oracle may give and the step law's oracle never does, counts as `false`, and
only the first bit of a longer reply is read. -/
private def abortUpdate (p : AbortLoopState × List Bool) : AbortLoopState :=
  ⟨p.1.bits, p.1.inc, if p.2.headD false then p.1.acc + p.1.inc else p.1.acc, p.1.remaining - 1⟩

/-- The loop's initial state: the prefix, the increment `4 d N`, an empty sum and `r` samples. -/
private def abortPrepare (v : AbortCheckInput) : AbortLoopState :=
  ⟨v.bits, 4 * v.d * v.grid, 0, v.samples⟩

/-- The two numbers the final comparison needs, `X = 4 d claim r` and `Z = N r`. -/
private def abortKeep (v : AbortCheckInput) : ℕ × ℕ :=
  (4 * v.d * v.claim * v.samples, v.grid * v.samples)

/-- The final comparison `X < acc + Z ∧ acc < X + Z`, from the kept pair and the final state. -/
private def abortPost : (ℕ × ℕ) × AbortLoopState → Bool
  | ((X, Z), z) => decide (X < z.acc + Z ∧ z.acc < X + Z)

/-- The abort check: from the initial state `abortPrepare v` (the prefix, the increment `4 d N`, an
empty sum and `r` samples left), `r` rounds of `countdownStep` (query the step after `bits`, keep
the first bit of the reply, update), then `abortPost`, the comparison `X < acc + Z ∧ acc < X + Z`
with the pair `(X, Z) = (4 d claim r, N r)` of `abortKeep v`. The products are computed by the
machine. -/
def abortCheck (v : AbortCheckInput) : FunctionOracleComp Unit Bool :=
  (fun s => abortPost (abortKeep v, s)) <$>
    OracleComp.iterate (abortPrepare v).remaining
      (countdownStep () AbortLoopState.bits (fun _ => 1) abortUpdate) (abortPrepare v)

/-- The law of a reply's first bit, `false` for an empty reply. -/
private noncomputable def firstBitLaw (O : Unit × List Bool → PMF (List Bool)) (bits : List Bool) :
    PMF Bool :=
  (O ((), bits)).map (·.headD false)

/-- One sample against a stateless function oracle: the reply's first bit, `false` for an empty
reply, decides whether the increment is added. -/
private theorem evalWith_abortStep (O : Unit × List Bool → PMF (List Bool)) (s : AbortLoopState) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
        (countdownStep () AbortLoopState.bits (fun _ => 1) abortUpdate s) =
      (firstBitLaw O s.bits).map fun b =>
        ⟨s.bits, s.inc, if b then s.acc + s.inc else s.acc, s.remaining - 1⟩ := by
  simp [countdownStep, abortUpdate, firstBitLaw, ProbOracleComp.evalWith_sumHandler_query,
    PMF.map_comp, Function.comp_def, List.head?_take]

/-- `n` samples add `B` times the number of `true` first bits, whose law is that of `countTrue`
under the law of the first bit. -/
private theorem evalWith_iterate_abortStep (O : Unit × List Bool → PMF (List Bool))
    (bits : List Bool) (B a m : ℕ) : ∀ n,
    OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
        (OracleComp.iterate n (countdownStep () AbortLoopState.bits (fun _ => 1) abortUpdate)
          ⟨bits, B, a, m⟩) =
      (OracleComp.evalWith (sumHandler ProbComp.unifOracle (firstBitLaw O))
          (countTrue bits n)).map
        fun c => ⟨bits, B, a + B * c, m - n⟩
  | 0 => by simp [OracleComp.iterate, countTrue]
  | n + 1 => by
    rw [OracleComp.iterate, OracleComp.evalWith_bind,
      evalWith_iterate_abortStep O bits B a m n]
    simp only [countTrue, OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query,
      OracleComp.evalWith_pure,
      PMF.bind_map, PMF.map_bind, evalWith_abortStep]
    congr 1
    funext c
    simp only [Function.comp_apply, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext b
    cases b <;> simp [Fin.val_succ, Nat.sub_sub, mul_add, add_assoc]

/-- The step law's queries on word requests: the query `bits` is the request `((), bits)`, and a
sampled bit is the one-bit reply `[b]`. -/
@[expose] def stepCodec : OracleCodec Unit (List Bool) StepSpec where
  encodeQuery bits := ((), bits)
  decodeQuery request := some request.2
  decodeQuery_eq_some_iff request bits := by
    obtain ⟨⟨⟩, w⟩ := request
    simp [eq_comm]
  encodeReply _ := encBool

private theorem stepCodec_functionOracle (law : List Bool → PMF Bool) :
    stepCodec.functionOracle law = fun q => (law q.2).map fun b => [b] := by
  funext q
  obtain ⟨⟨⟩, w⟩ := q
  simp only [OracleCodec.functionOracle, stepCodec, PMF.monad_map_eq_map]
  rfl

/-- The abort check's test over the naturals is the verifier's test over the reals: multiply
`|claim / N - c / r| < 1 / (4 d)` by `4 d N r`. -/
private theorem abortTest_iff {claim N r d c : ℕ} (hN : 0 < N) (hr : 0 < r) (hd : 0 < d) :
    (4 * d * claim * r < 4 * d * N * c + N * r ∧ 4 * d * N * c < 4 * d * claim * r + N * r) ↔
      |(claim : ℝ) / N - (c : ℝ) / r| < 1 / (4 * d) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h4d : (0 : ℝ) < 4 * d := by positivity
  have key : (claim : ℝ) / N - c / r = ((claim : ℝ) * r - N * c) / (N * r) := by
    field_simp
  rw [key, abs_div, abs_of_pos (mul_pos hN' hr'), div_lt_div_iff₀ (mul_pos hN' hr') h4d, one_mul,
    ← abs_of_pos h4d, ← abs_mul, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> cast_linarith [h1, h2]
  · rintro ⟨h1, h2⟩
    constructor <;> cast_linarith [h1, h2]

open Turing.MultiTapeTM (ComputableInO ComputableInDegree) in
/-- The update is linear in the framed pair of the old state and the reply. -/
private theorem abortUpdate_inO :
    ComputableInO abortUpdate (encProd encAbortLoopState encBits) encAbortLoopState
      (fun p => (encProd encAbortLoopState encBits p).length)
      (fun p => (encProd encAbortLoopState encBits p).length) := by
  have hfst := ComputableInO.fst encAbortLoopState encBits
  have hbits := encAbortLoopState_bits_inO.comp hfst
  have hinc := encAbortLoopState_inc_inO.comp hfst
  have hacc := encAbortLoopState_acc_inO.comp hfst
  have hrem := (ComputableInO.of_linear ComputableInDegree.natPred).comp
    (encAbortLoopState_remaining_inO.comp hfst)
  have hbit := (ComputableInO.of_linear Turing.MultiTapeTM.Internal.DecoderWords.bool_degree).comp
    (ComputableInO.snd encAbortLoopState encBits)
  have hadd := (ComputableInO.of_linear ComputableInDegree.natAdd).comp
    (ComputableInO.prod hacc hinc)
  have hnew := ComputableInO.ite hbit hadd hacc
  have h := encAbortLoopState_mk_inO hbits hinc hnew hrem
  refine h.mono 40 (fun p => ?_) (fun p => ?_)
  all_goals
    obtain ⟨x, w⟩ := p
    have h1 := encAbortLoopState_acc_length_le x
    have h2 := encAbortLoopState_inc_length_le x
    have h3 := encAbortLoopState_remaining_length_le x
    have h4 := encAbortLoopState_bits_length_le x
    have h5 : (Turing.MultiTapeTM.encBits w).length = (encBits w).length := rfl
    simp only [Function.comp_apply, encProd_apply, List.length_append, length_delimit]
    split <;> omega

/-- The loop's states are no longer than the initial state with the final bound on the running
sum in place of its own. -/
private theorem length_encAbortLoopState_le {a x : AbortLoopState} (h1 : x.bits = a.bits)
    (h2 : x.inc = a.inc) (h3 : x.acc ≤ a.acc + a.inc * a.remaining)
    (h4 : x.remaining ≤ a.remaining) :
    (encAbortLoopState x).length ≤
      (encAbortLoopState a).length + 2 * (encNat (a.acc + a.inc * a.remaining)).length := by
  have l3 := Turing.MultiTapeTM.length_encNat_mono h3
  have l4 := Turing.MultiTapeTM.length_encNat_mono h4
  enc_len [encAbortLoopState_apply, encAbortLoopStateFields, h1, h2]

/-- A cube of a number at most `8 (n + 1)`. -/
private theorem cube_le_of_le {x n : ℕ} (h : x ≤ 8 * (n + 1)) : x ^ 3 ≤ 512 * (n + 1) ^ 3 :=
  calc x ^ 3 ≤ (8 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 512 * (n + 1) ^ 3 := by ring

private theorem length_encNat_four_le : (encNat 4).length ≤ 3 := by
  rw [Turing.MultiTapeTM.length_encNat_eq_size]; decide

open Turing.MultiTapeTM (ComputableInO ComputableInDegree) in
/-- The initial state within the input's length plus the cube of the numbers' length. -/
private theorem abortPrepare_inO :
    ComputableInO abortPrepare encAbortCheckInput encAbortLoopState
      (fun v => (encAbortCheckInput v).length + (v.numLength + 1) ^ 3)
      (fun v => (encAbortCheckInput v).length + (v.numLength + 1) ^ 3) := by
  have h4d := Turing.MultiTapeTM.ComputableInO.natMul.comp
    (ComputableInO.prod (ComputableInO.const (encMid := encNat) 4) encAbortCheckInput_d_inO)
  have hinc := Turing.MultiTapeTM.ComputableInO.natMul.comp
    (ComputableInO.prod h4d encAbortCheckInput_grid_inO)
  have h := encAbortLoopState_mk_inO encAbortCheckInput_bits_inO hinc
    (ComputableInO.const (encMid := encNat) 0) encAbortCheckInput_samples_inO
  refine h.mono 2000 (fun v => ?_) (fun v => ?_)
  all_goals
    obtain ⟨b, c, g, r, d⟩ := v
    simp only [Function.comp_apply, encAbortCheckInput_apply, encAbortCheckInputFields,
      encProd_apply, List.length_append, length_delimit, AbortCheckInput.numLength]
    have h4 := length_encNat_four_le
    have m4 := Turing.MultiTapeTM.length_encNat_mul_le 4 d
    set n := (encNat c).length + (encNat g).length + (encNat r).length + (encNat d).length with hn
    have k1 : (2 * (encNat 4).length + 1 + (encNat d).length + 1) ^ 3 ≤ 512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    have k2 : (2 * (encNat (4 * d)).length + 1 + (encNat g).length + 1) ^ 3 ≤ 512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    omega

open Turing.MultiTapeTM (ComputableInO ComputableInDegree) in
/-- The framed pair `(X, Z)` within the input's length plus the cube of the numbers' length. -/
private theorem abortKeep_inO :
    ComputableInO (fun v => delimit (encProd encNat encNat (abortKeep v))) encAbortCheckInput
      encBits
      (fun v => (encAbortCheckInput v).length + (v.numLength + 1) ^ 3)
      (fun v => (encAbortCheckInput v).length + (v.numLength + 1) ^ 3) := by
  have hmul := Turing.MultiTapeTM.ComputableInO.natMul
  have h4d := hmul.comp
    (ComputableInO.prod (ComputableInO.const (encMid := encNat) 4) encAbortCheckInput_d_inO)
  have h4dc := hmul.comp (ComputableInO.prod h4d encAbortCheckInput_claim_inO)
  have hX := hmul.comp (ComputableInO.prod h4dc encAbortCheckInput_samples_inO)
  have hZ := hmul.comp
    (ComputableInO.prod encAbortCheckInput_grid_inO encAbortCheckInput_samples_inO)
  have hpair := (ComputableInO.prod hX hZ).of_enc_eq (encC := encBits)
    (g := fun v => encProd encNat encNat (abortKeep v)) fun v => by
      simp only [encBits_apply, id_eq, abortKeep, Function.comp_apply]
  have h := ComputableInO.delimit' hpair
  refine h.mono 4000 (fun v => ?_) (fun v => ?_)
  all_goals
    obtain ⟨b, c, g, r, d⟩ := v
    simp only [Function.comp_apply, encAbortCheckInput_apply, encAbortCheckInputFields,
      encProd_apply, List.length_append, length_delimit, AbortCheckInput.numLength]
    have h4 := length_encNat_four_le
    have m1 := Turing.MultiTapeTM.length_encNat_mul_le 4 d
    have m2 := Turing.MultiTapeTM.length_encNat_mul_le (4 * d) c
    have m3 := Turing.MultiTapeTM.length_encNat_mul_le (4 * d * c) r
    have m4 := Turing.MultiTapeTM.length_encNat_mul_le g r
    set n := (encNat c).length + (encNat g).length + (encNat r).length + (encNat d).length with hn
    have k1 : (2 * (encNat 4).length + 1 + (encNat d).length + 1) ^ 3 ≤ 512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    have k2 : (2 * (encNat (4 * d)).length + 1 + (encNat c).length + 1) ^ 3 ≤ 512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    have k3 : (2 * (encNat (4 * d * c)).length + 1 + (encNat r).length + 1) ^ 3 ≤
        512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    have k4 : (2 * (encNat g).length + 1 + (encNat r).length + 1) ^ 3 ≤ 512 * (n + 1) ^ 3 :=
      cube_le_of_le (by omega)
    omega

open Turing.MultiTapeTM (ComputableInO ComputableInDegree) in
/-- The final comparison is linear in the framed pair of the kept numbers and the final state. -/
private theorem abortPost_inO :
    ComputableInO abortPost (encProd (encProd encNat encNat) encAbortLoopState) encBool
      (fun p => (encProd (encProd encNat encNat) encAbortLoopState p).length)
      (fun p => (encProd (encProd encNat encNat) encAbortLoopState p).length) := by
  have hk := ComputableInO.fst (encProd encNat encNat) encAbortLoopState
  have hX := (ComputableInO.fst encNat encNat).comp hk
  have hZ := (ComputableInO.snd encNat encNat).comp hk
  have hacc := encAbortLoopState_acc_inO.comp
    (ComputableInO.snd (encProd encNat encNat) encAbortLoopState)
  have hadd := ComputableInO.of_linear ComputableInDegree.natAdd
  have hlt := ComputableInO.of_linear ComputableInDegree.natLt
  have h1 := hlt.comp (ComputableInO.prod hX (hadd.comp (ComputableInO.prod hacc hZ)))
  have h2 := hlt.comp (ComputableInO.prod hacc (hadd.comp (ComputableInO.prod hX hZ)))
  have h := (ComputableInO.ite h1 h2 (ComputableInO.const (encMid := encBool) false)).of_enc_eq
    (encC := encBool) (g := abortPost) fun ⟨⟨X, Z⟩, z⟩ => by
      simp only [abortPost, Function.comp_apply]
      by_cases a : X < z.acc + Z <;> simp [a]
  refine h.mono 100 (fun p => ?_) (fun p => ?_)
  all_goals
    obtain ⟨⟨X, Z⟩, z⟩ := p
    have l1 := encAbortLoopState_acc_length_le z
    simp only [Function.comp_apply, encProd_apply, List.length_append, length_delimit]
    have a1 := Turing.MultiTapeTM.length_encNat_add_le_add z.acc Z
    have a2 := Turing.MultiTapeTM.length_encNat_add_le_add X Z
    split <;> omega

/-- **The abort check against any stateless function oracle.** Against a function oracle `O` that
answers each query with a law on words and keeps no state, the abort check counts a reply by its
first bit, an empty reply counting as `false`: its law is that of `countTrue` under the law of that
bit, followed by the comparison over the naturals `X < 4 d N c + Z ∧ 4 d N c < X + Z`, with
`X = 4 d claim r` and `Z = N r`. No hypothesis is needed. `evalWith_adapt_abortCheck` reads this at
the step law's oracle. -/
theorem evalWith_abortCheck (O : Unit × List Bool → PMF (List Bool)) (v : AbortCheckInput) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle O) (abortCheck v) =
      (OracleComp.evalWith
          (sumHandler ProbComp.unifOracle fun bits => (O ((), bits)).map (·.headD false))
          (countTrue v.bits v.samples)).map fun c : Fin (v.samples + 1) =>
        decide (4 * v.d * v.claim * v.samples < 4 * v.d * v.grid * (c : ℕ) + v.grid * v.samples ∧
          4 * v.d * v.grid * (c : ℕ) < 4 * v.d * v.claim * v.samples + v.grid * v.samples) := by
  change _ = PMF.map _ (OracleComp.evalWith (sumHandler ProbComp.unifOracle (firstBitLaw O)) _)
  simp only [abortCheck, abortPrepare, abortKeep, abortPost, OracleComp.evalWith_map,
    evalWith_iterate_abortStep, PMF.map_comp, zero_add]
  rfl

-- Boundary witnesses for empty and overlong replies. `abortCheck` runs against a function oracle,
-- which may answer with any word, while the step law's oracle answers with one bit. These
-- examples evaluate the program against constant replies, through its public law
-- `evalWith_abortCheck`, for claim `0`, grid `N = 1`, two samples and `d = 1`, so that `X = 0`,
-- `Z = 2` and the increment is `4`:
-- * the empty reply counts as `false`: the sum stays `0`, and the check accepts;
-- * of the reply `[false, true]` only the first bit is read: the sum stays `0`, and the check
--   accepts;
-- * of the reply `[true, false]` only the first bit is read: the sum becomes `8`, and the check
--   rejects.

/-- An empty reply counts as `false`. -/
private example :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle fun _ => PMF.pure [])
      (abortCheck ⟨[], 0, 1, 2, 1⟩) = PMF.pure true := by
  rw [evalWith_abortCheck]
  simp [countTrue, ProbOracleComp.evalWith_sumHandler_query]

/-- Only the first bit of a longer reply is read: `[false, true]` counts as `false`. -/
private example :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle fun _ => PMF.pure [false, true])
      (abortCheck ⟨[], 0, 1, 2, 1⟩) = PMF.pure true := by
  rw [evalWith_abortCheck]
  simp [countTrue, ProbOracleComp.evalWith_sumHandler_query]

/-- Only the first bit of a longer reply is read: `[true, false]` counts as `true`. -/
private example :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle fun _ => PMF.pure [true, false])
      (abortCheck ⟨[], 0, 1, 2, 1⟩) = PMF.pure false := by
  rw [evalWith_abortCheck]
  simp [countTrue, ProbOracleComp.evalWith_sumHandler_query]

/-- **The abort check computes `verdict`.** Read through `stepCodec` as a program over the step
law's queries, the abort check has, under the step law, the law of `verdict P bits claim`, when the
tolerance is `1 / (4 d)` for a positive `d` and the grid and the sample count are positive. The
proof reads `evalWith_abortCheck` at the step law's oracle, which answers every query with one bit,
and multiplies the verifier's test `|claim / N - c / r| < 1 / (4 d)` by `4 d N r`. The statement is
for a stateless step law. For a stateful typed oracle, `OracleCodec.runWith_adapt` turns a run
through `stepCodec` into a run of `abortCheck` against `stepCodec.functionOracle`; agreement with
`verdict` there is not proved. -/
theorem evalWith_adapt_abortCheck (law : List Bool → PMF Bool) (P : Params) {d : ℕ}
    (hd : 0 < d) (htol : P.verifierTolerance = 1 / (4 * d)) (hN : 0 < P.grid)
    (hr : 0 < P.verifierSamples) (bits : List Bool) (claim : Fin (P.grid + 1)) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (stepCodec.adapt (abortCheck ⟨bits, claim, P.grid, P.verifierSamples, d⟩)) =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P bits claim) := by
  rw [OracleComp.evalWith_eq_interpret, stepCodec.interpret_adapt,
    ← OracleComp.evalWith_eq_interpret, stepCodec_functionOracle, evalWith_abortCheck]
  have hlaw : (fun bits => ((law bits).map fun b => [b]).map (·.headD false)) = law := by
    funext bits
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp only [hlaw, verdict, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext c
  simp only [Function.comp_apply, htol]
  congr 2
  exact propext (abortTest_iff hN hr hd)

/-- The bound on the abort loop's states: the state's word, and twice the length of the largest
sum the loop can reach. -/
private def abortLoopBound (a : AbortLoopState) : ℕ :=
  (encAbortLoopState a).length + 2 * (encNat (a.acc + a.inc * a.remaining)).length

/-- **The countdown rule at the abort loop.** A program that prepares a loop state, keeps a framed
word, runs the loop of `abortUpdate` from the prepared state and computes its output runs within a
constant times `read + (r + 1) (7 L + 3) + finish + 1` steps with at most `r` queries, where `r` is
the prepared counter and `L = abortLoopBound` of the prepared state bounds every state the loop
reaches. Both the abort check and the proposer's count are such programs. -/
private theorem exists_computesOracleInTimeAndQueriesOn_abortLoop {α κ δ : Type}
    {input : α ↪ List Bool} {frame : κ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → AbortLoopState} {keep : α → κ} {post : κ × AbortLoopState → δ}
    {read Sprepare Skeep finish : α → ℕ} {Tp Sp : κ × AbortLoopState → ℕ}
    (hprepare : Turing.MultiTapeTM.ComputableInO prepare input encAbortLoopState read Sprepare)
    (hkeep : Turing.MultiTapeTM.ComputableInO (fun a => delimit (frame (keep a))) input encBits
      read Skeep)
    (hpost : Turing.MultiTapeTM.ComputableInO post (encProd frame encAbortLoopState) output Tp Sp)
    (hfinish : ∀ a s, (encAbortLoopState s).length ≤ abortLoopBound (prepare a) →
      Tp (keep a, s) ≤ finish a) :
    ∃ c, ComputesOracleInTimeAndQueriesOn input output
      (fun a => c * (read a + ((prepare a).remaining + 1) *
        (6 * abortLoopBound (prepare a) + 2 + abortLoopBound (prepare a) + 1) + finish a + 1))
      (fun a => (prepare a).remaining)
      (fun a => (fun s => post (keep a, s)) <$>
        OracleComp.iterate (prepare a).remaining
          (countdownStep () AbortLoopState.bits (fun _ => 1) abortUpdate) (prepare a)) := by
  let inv (a : AbortLoopState) (i : ℕ) (x : AbortLoopState) : Prop :=
    x.bits = a.bits ∧ x.inc = a.inc ∧ x.acc ≤ a.acc + a.inc * i ∧ x.remaining + i = a.remaining
  have hinvL : ∀ a i x, i ≤ a.remaining → inv a i x →
      (encAbortLoopState x).length ≤ abortLoopBound a := by
    rintro a i x hi ⟨h1, h2, h3, h4⟩
    exact length_encAbortLoopState_le h1 h2
      (h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)) (by omega)
  have hrequest := Turing.MultiTapeTM.ComputableInO.prod (encIn := encAbortLoopState)
    encAbortLoopState_bits_inO
    (Turing.MultiTapeTM.ComputableInO.const (encMid := Turing.MultiTapeTM.encUnary) 1)
  have hzero := Turing.MultiTapeTM.ComputableInO.natIsZero.comp encAbortLoopState_remaining_inO
  exact exists_computesOracleInTimeAndQueriesOn_countdown () (state := encAbortLoopState)
    (frame := frame) (output := output) (prepare := prepare) (keep := keep) (post := post)
    (request := AbortLoopState.bits) (limit := fun _ => 1) (update := abortUpdate)
    (remaining := AbortLoopState.remaining) hprepare hkeep hrequest abortUpdate_inO hzero hpost
    (fun s => by simp [encAbortLoopState_apply, encAbortLoopStateFields, encProd_apply])
    (fun s reply hs _ => by simp only [abortUpdate]; omega)
    inv (fun a => ⟨rfl, rfl, by simp, by simp⟩)
    (fun a i x reply hi hx _ => by
      obtain ⟨h1, h2, h3, h4⟩ := hx
      refine ⟨h1, h2, ?_, by simp only [abortUpdate]; omega⟩
      simp only [abortUpdate]
      rw [Nat.mul_succ, h2]
      split <;> omega)
    (round := fun a => 6 * abortLoopBound a + 2)
    (fun a i x reply hi hx hl => by
      have hx' := hinvL a i x hi hx
      have hr := encAbortLoopState_remaining_length_le x
      simp only [encProd_apply, List.length_append, length_delimit, encBits_apply, id_eq]
      omega)
    (L := abortLoopBound) hinvL (finish := finish)
    (fun a s hs => hfinish a s (hinvL _ _ s le_rfl hs))

/-- **The abort check's running time, as a step.** A step toward the verifier time of
[BrownCohenIrvingPiliouras2024, Theorem 6.2], not that bound; the gap is tracked in cslib-frontier
issue #7579. One machine runs the abort check within a constant times
`(r + 1) (|bits| + ℓ + 1) + (ℓ + 1) ^ 3` steps, where `ℓ` is the bit length of the four numbers, and
makes at most `r` queries. The loop is
`Cslib.Probability.exists_computesOracleInTimeAndQueriesOn_countdown`. In the current prefix model
each of the `r` samples writes the whole prefix as its query. The cube is the four multiplications
(`d N`, `d claim`, its product with `r`, and `N r`), charged through
`Turing.MultiTapeTM.ComputableInO.natMul`. At `Params.figure1 K T` the sample count is at most
`42000000 K ^ 2 + 1868` (`Params.figure1_verifierSamples_le_mul_sq`) and a prefix has length at most
`T`, so the clock is a constant times `(K ^ 2 + 1) (T + ℓ + 1) + (ℓ + 1) ^ 3` (a substitution, not
stated in Lean). -/
theorem exists_computesOracleInTimeAndQueriesOn_abortCheck : ∃ c,
    ComputesOracleInTimeAndQueriesOn encAbortCheckInput encBool
      (fun v => c * ((v.samples + 1) * (v.bits.length + v.numLength + 1) +
        (v.numLength + 1) ^ 3))
      (fun v => v.samples) abortCheck := by
  obtain ⟨c, h⟩ := exists_computesOracleInTimeAndQueriesOn_abortLoop abortPrepare_inO
    abortKeep_inO abortPost_inO
    (finish := fun v => 2 * (encProd encNat encNat (abortKeep v)).length + 1 +
      abortLoopBound (abortPrepare v))
    (fun v x hx => by
      simp only [encProd_apply, List.length_append, length_delimit]
      omega)
  refine ⟨c * 400, h.mono (fun v => ?_) (fun v => le_rfl)⟩
  have h4 := length_encNat_four_le
  have h0 : (encNat 0).length = 0 := rfl
  have l1 := Turing.MultiTapeTM.length_encNat_mul_le 4 v.d
  have l2 := Turing.MultiTapeTM.length_encNat_mul_le (4 * v.d) v.grid
  have l3 := Turing.MultiTapeTM.length_encNat_mul_le (4 * v.d * v.grid) v.samples
  have l4 := Turing.MultiTapeTM.length_encNat_mul_le (4 * v.d) v.claim
  have l5 := Turing.MultiTapeTM.length_encNat_mul_le (4 * v.d * v.claim) v.samples
  have l6 := Turing.MultiTapeTM.length_encNat_mul_le v.grid v.samples
  have hL : abortLoopBound (abortPrepare v) ≤ 20 * (v.bits.length + v.numLength + 1) := by
    enc_len [abortLoopBound, abortPrepare, encAbortLoopState_apply, encAbortLoopStateFields,
      encBits_apply, id_eq, AbortCheckInput.numLength, zero_add]
  have hK : (encProd encNat encNat (abortKeep v)).length ≤ 20 * (v.numLength + 1) := by
    enc_len [abortKeep, AbortCheckInput.numLength]
  have hI : (encAbortCheckInput v).length ≤ 20 * (v.bits.length + v.numLength + 1) := by
    enc_len [encAbortCheckInput_apply, encAbortCheckInputFields, encBits_apply, id_eq,
      AbortCheckInput.numLength]
  refine (Nat.mul_le_mul_left c ?_).trans_eq (Nat.mul_assoc _ _ _).symm
  rw [show (abortPrepare v).remaining = v.samples from rfl]
  linarith [Nat.mul_le_mul_left (v.samples + 1) hL,
    Nat.le_mul_of_pos_left (v.bits.length + v.numLength + 1) (by omega : 0 < v.samples + 1),
    Nat.le_mul_of_pos_right (v.samples + 1) (by omega : 0 < v.bits.length + v.numLength + 1),
    Nat.zero_le ((v.numLength + 1) ^ 3)]

/-! ### The honest proposer's count in one round -/

/-- The input of the honest proposer's count in one round: the bits written so far and the number
of samples `R`. -/
structure ProposerCountInput where
  /-- The prefix after which the step is sampled. -/
  bits : List Bool
  /-- The number of samples `R`. -/
  samples : ℕ

/-- The proposer's count's input as the framed pair of the prefix and `R` in binary. -/
enc_structure encProposerCountInput : ProposerCountInput where
  bits : encBits,
  samples : encNat

/-- The loop's initial state for the proposer's count: the prefix, the increment `1`, an empty sum
and `R` samples. -/
private def proposerPrepare (v : ProposerCountInput) : AbortLoopState :=
  ⟨v.bits, 1, 0, v.samples⟩

/-- **The honest proposer's count in one round.** From the prefix `bits`, `R` rounds of
`countdownStep` (query the step after `bits`, keep the first bit of the reply, add `1` when it is
`true`), then the count. It is the abort check's loop with increment `1`. -/
def proposerCount (v : ProposerCountInput) : FunctionOracleComp Unit ℕ :=
  (fun s => s.acc) <$>
    OracleComp.iterate (proposerPrepare v).remaining
      (countdownStep () AbortLoopState.bits (fun _ => 1) abortUpdate) (proposerPrepare v)

/-- **The proposer's count against a stateless function oracle:** the number of replies among `R`
whose first bit is `true`, an empty reply counting as `false`. -/
theorem evalWith_proposerCount (O : Unit × List Bool → PMF (List Bool)) (v : ProposerCountInput) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle O) (proposerCount v) =
      (OracleComp.evalWith (sumHandler ProbComp.unifOracle fun bits =>
          (O ((), bits)).map (·.headD false))
        (countTrue v.bits v.samples)).map Fin.val := by
  change _ = PMF.map _ (OracleComp.evalWith (sumHandler ProbComp.unifOracle (firstBitLaw O)) _)
  simp only [proposerCount, proposerPrepare, OracleComp.evalWith_map,
    evalWith_iterate_abortStep, PMF.map_comp, zero_add, one_mul]
  rfl

/-- **The proposer's count has the law of the honest proposer's claim.** Read through
`stepCodec`, under the step law, the proposer's count on the bits of the history and `R = N` has
the law of the claim of `honestProposer P` after `history`, as a number. -/
theorem evalWith_adapt_proposerCount (law : List Bool → PMF Bool) (P : Params)
    (history : History P.grid) (state : (honestProposer P).State) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (stepCodec.adapt (proposerCount ⟨history.bits, P.grid⟩)) =
      (OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (((honestProposer P).claim history).run state)).map fun p => (p.1 : ℕ) := by
  rw [OracleComp.evalWith_eq_interpret, stepCodec.interpret_adapt,
    ← OracleComp.evalWith_eq_interpret, stepCodec_functionOracle, evalWith_proposerCount]
  have hlaw : (fun bits => ((law bits).map fun b => [b]).map (·.headD false)) = law := by
    funext bits
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp only [hlaw]
  simp [honestProposer, StateT.run, StateT.lift, PMF.map_comp, Function.comp_def]

/-- **The honest proposer's count in one round, its running time as a step.** A step toward the
prover time of [BrownCohenIrvingPiliouras2024, Theorem 6.2], not that bound; the gap is tracked in
cslib-frontier issue #7579, where a whole run and the coins of the players' copies also stay open.
One machine computes the proposer's count within a constant times `(R + 1) (|bits| + ℓ + 1)` steps,
where `ℓ` is the bit length of `R`, and makes at most `R` queries. In the current prefix model each
of the `R` samples writes the whole prefix as its query, which is the summand `(R + 1) |bits|`. -/
theorem exists_computesOracleInTimeAndQueriesOn_proposerCount : ∃ c,
    ComputesOracleInTimeAndQueriesOn encProposerCountInput encNat
      (fun v => c * ((v.samples + 1) * (v.bits.length + (encNat v.samples).length + 1)))
      (fun v => v.samples) proposerCount := by
  have hprepare : Turing.MultiTapeTM.ComputableInO proposerPrepare encProposerCountInput
      encAbortLoopState (fun v => (encProposerCountInput v).length)
      (fun v => (encProposerCountInput v).length) := by
    have h := encAbortLoopState_mk_inO encProposerCountInput_bits_inO
      (Turing.MultiTapeTM.ComputableInO.const (encIn := encProposerCountInput) (encMid := encNat) 1)
      (Turing.MultiTapeTM.ComputableInO.const (encIn := encProposerCountInput) (encMid := encNat) 0)
      encProposerCountInput_samples_inO
    exact h.mono 4 (fun v => by omega) (fun v => by omega)
  obtain ⟨c, h⟩ := exists_computesOracleInTimeAndQueriesOn_abortLoop hprepare
    (Turing.MultiTapeTM.ComputableInO.delimit'
      (Turing.MultiTapeTM.ComputableInO.const (encIn := encProposerCountInput) (encMid := encBits)
        (Turing.MultiTapeTM.encUnit ())))
    (encAbortLoopState_acc_inO.comp
      (Turing.MultiTapeTM.ComputableInO.snd Turing.MultiTapeTM.encUnit encAbortLoopState))
    (keep := fun _ => ()) (post := fun p => p.2.acc)
    (finish := fun v => 4 * (Turing.MultiTapeTM.encUnit ()).length + 4 +
      3 * abortLoopBound (proposerPrepare v))
    (fun v x hx => by
      simp only [encProd_apply, List.length_append, length_delimit]
      omega)
  refine ⟨c * 300, h.mono (fun v => ?_) (fun v => le_rfl)⟩
  have h1 : (encNat 1).length = 1 := rfl
  have h0 : (encNat 0).length = 0 := rfl
  have hu : (Turing.MultiTapeTM.encUnit ()).length ≤ 1 := by decide
  have hL : abortLoopBound (proposerPrepare v) ≤
      20 * (v.bits.length + (encNat v.samples).length + 1) := by
    enc_len [abortLoopBound, proposerPrepare, encAbortLoopState_apply, encAbortLoopStateFields,
      encBits_apply, id_eq, zero_add, one_mul]
  have hI : (encProposerCountInput v).length ≤
      20 * (v.bits.length + (encNat v.samples).length + 1) := by
    enc_len [encProposerCountInput_apply, encProposerCountInputFields, encBits_apply, id_eq]
  refine (Nat.mul_le_mul_left c ?_).trans_eq (Nat.mul_assoc _ _ _).symm
  rw [show (proposerPrepare v).remaining = v.samples from rfl]
  nlinarith [Nat.mul_le_mul_left (v.samples + 1) hL,
    Nat.le_mul_of_pos_left (v.bits.length + (encNat v.samples).length + 1)
      (by omega : 0 < v.samples + 1)]

end Cslib.Interactive.Debate
