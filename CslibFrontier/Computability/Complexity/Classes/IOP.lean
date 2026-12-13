/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.RealizePPT

/-!
# Interactive oracle proofs

A challenge is delivered in full to the prover, which commits the next proof word.
The verifier sees only an empty acknowledgment. A bit query addresses a round
and a position using a framed pair of binary numbers. It reads the corresponding word
without advancing the prover's state. Earlier commitments remain available in all
later rounds.

The shape fixes the number of rounds and the lengths of the verifier challenges
and the prover words. Only the challenge lengths use unary in the shape encoding.
Binary proof lengths let the verifier specify exponentially long messages with a
polynomial-time generator. Padding or truncation interprets both verifier challenges
and prover responses as words of their prescribed lengths. A query outside the
committed region returns false. A run that ends before or after the specified number
of rounds rejects.

The strict polynomial clock is on the verifier, with each bit lookup supplied as
an external oracle operation. The prover remains unrestricted. This follows
[BenSassonChiesaSpooner2016, full version, §§4.1–4.2]. The NEXP characterization
in Appendix A is a separate theorem.

As a first validation of the commitment-and-bit-query protocol, `PromiseNP ⊆ PromiseIOP`
(`Cslib.Complexity.PromiseNP_subset_PromiseIOP`) and `NP ⊆ IOP`
(`Cslib.Complexity.NP_subset_IOP`) embed an `NP` certificate verifier into a one-round IOP:
the verifier sends an empty challenge to commit one proof word of the polynomial witness length,
reads every bit of that committed word with `.read` queries, and evaluates the `NP` verifier on
the reconstructed witness, giving completeness `1` and soundness error `0`.

## Main definitions

* `Cslib.Complexity.InteractiveOracleProof.RoundShape` and
  `Cslib.Complexity.InteractiveOracleProof.Shape`: per-round challenge and proof lengths and full
  protocol shapes.
* `Cslib.Complexity.InteractiveOracleProof.Address`: round and bit-position address for read
  queries.
* `Cslib.Complexity.InteractiveOracleProof.proverOracle`: a prover with persistent commitments.
* `Cslib.Complexity.InteractiveOracleProof.acceptProb`: the probability of a valid accepting run.
* `Cslib.Complexity.PromiseIOP` and `Cslib.Complexity.IOP`: the promise and language classes.

## Main results

* `Cslib.Complexity.PromiseNP_subset_PromiseIOP`, `Cslib.Complexity.NP_subset_IOP`:
  one-round IOPs decide every problem in `PromiseNP` and `NP`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

namespace InteractiveOracleProof

/-- A challenge commits a new word. A read only observes one bit of a committed word. -/
inductive Request
  /-- Send a challenge word and commit the next proof. -/
  | challenge
  /-- Read one bit at an encoded address. -/
  | read
  deriving DecidableEq

instance : Fintype Request :=
  ⟨{.challenge, .read}, fun request => by cases request <;> simp⟩

/-- The challenge and proof lengths prescribed for one round of an interactive oracle proof. -/
structure RoundShape where
  /-- Length of the verifier's challenge word for this round. -/
  challengeLength : ℕ
  /-- Prescribed length of the prover's committed proof word for this round. -/
  proofLength : ℕ
  deriving DecidableEq, Repr

/-- Framed pair of a round's unary challenge length followed by its binary proof length. -/
enc_structure encRoundShape : RoundShape where
  challengeLength : encUnary,
  proofLength : encNat

/-- The challenge and proof lengths for each round. -/
abbrev Shape := List RoundShape

/-- Framed list encoding of a protocol shape: each round is encoded by `encRoundShape` (unary
challenge length framed before the binary proof length). -/
abbrev encShape : Shape ↪ List Bool :=
  encList encRoundShape

/-- The round and bit position addressed by a read query. -/
structure Address where
  /-- Zero-based round index of the committed proof word. -/
  round : ℕ
  /-- Zero-based bit position within that round's proof word. -/
  pos : ℕ
  deriving DecidableEq, Repr

/-- Framed binary round index followed by the binary bit position. -/
enc_structure encAddress : Address where
  round : encNat,
  pos : encNat

/-- Decode the address supplied to a read operation. -/
@[expose] def decodeAddress (address : List Bool) : Address :=
  ⟨ofBits (undelimit address), ofBits (dropDelimited address)⟩

/-- The standard address encoding recovers both the round and the bit position. -/
theorem decodeAddress_encAddress (q : Address) : decodeAddress (encAddress q) = q := by
  obtain ⟨r, i⟩ := q
  simp only [decodeAddress, encAddress_apply, encAddressFields, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, ofBits_encNat]

/-- Read a committed bit within its prescribed proof length. Missing bits are zero. -/
@[expose] def proofBit (shape : Shape) (words : List (List Bool)) (addr : Address) : Bool :=
  if addr.pos < (shape[addr.round]?.getD { challengeLength := 0, proofLength := 0 }).proofLength
  then ((words[addr.round]?).getD [])[addr.pos]?.getD false
  else false

/-- Deliver each challenge to the prover and retain its reply as the next oracle word.
Read operations leave the prover and all commitments unchanged. -/
noncomputable abbrev proverOracle (shape : Shape) (P : Prover Unit) : Prover Request where
  State := P.State × List (List Bool)
  init := (P.init, [])
  respond
    | (.challenge, word), (state, words) =>
      let len :=
        (shape[words.length]?.getD { challengeLength := 0, proofLength := 0 }).challengeLength
      ((P.respond ((), List.ofFn (BitString.ofList len word))).run state).map fun (reply, next) =>
        ([], next, words ++ [reply])
    | (.read, address), (state, words) =>
      PMF.pure ([proofBit shape words (decodeAddress address)], state, words)

/-- The probability of acceptance with the prescribed number of rounds. -/
@[expose] noncomputable def acceptProb (shape : Shape) (V : FunctionOracleComp Request Bool)
    (P : Prover Unit) : ℝ≥0∞ :=
  let O := proverOracle shape P
  ((O.run V O.init).map fun (verdict, _, words) =>
    verdict && decide (words.length = shape.length)) true

/-! ### `PromiseNP ⊆ PromiseIOP` and `NP ⊆ IOP` -/

/-- Read bit `w.length` of round `0`'s committed proof word and append it to `w`. -/
private def readProofBit (w : List Bool) : FunctionOracleComp Request (List Bool) :=
  (fun reply => w ++ [reply.headD false]) <$>
    (List.take 1 <$> ProbOracleComp.query (.read, encAddress { round := 0, pos := w.length }))

/-- One-round IOP verifier for an `NP` verifier `(p, V)`: send an empty challenge to commit one
proof word, read its `p (enc a).length` bits via `.read`, and evaluate `V`. -/
private def npVerifier {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) : FunctionOracleComp Request Bool := do
  let _ ← List.take 0 <$> ProbOracleComp.query (.challenge, [])
  let w ← OracleComp.iterate (p.eval (enc a).length) readProofBit []
  pure (V (a, w))

private theorem isOraclePPTOn_readProofBit :
    IsOraclePPTOn encBits encBits readProofBit := by
  realize_ppt [readProofBit]

private theorem isOraclePPTOn_npVerifier {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    IsOraclePPTOn enc encBool (npVerifier enc p V) := by
  have hloop : IsOraclePPTOn enc encBits
      (fun a => OracleComp.iterate (p.eval (enc a).length) readProofBit []) :=
    IsOraclePPTOn.iterate_of_bounded_growth
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc))
      (ComputableInPolyTime.const []) isOraclePPTOn_readProofBit (growth := 1) fun w next hnext =>
        by
          simp only [readProofBit, OracleComp.support, OracleComp.mem_supportWith_map_iff] at hnext
          rcases hnext with ⟨reply, -, rfl⟩
          simp
  realize_ppt [npVerifier]

private theorem run_iterate_readProofBit (m : ℕ) (P : Prover Unit) (state : P.State)
    (reply : List Bool) : ∀ k ≤ m,
    (proverOracle [{ challengeLength := 0, proofLength := m }] P).run
        (OracleComp.iterate k readProofBit []) (state, [reply]) =
      PMF.pure (List.ofFn (fun i : Fin k => reply.getD i false), (state, [reply]))
  | 0, _ => by simp
  | k + 1, hk => by
    simp only [OracleComp.iterate_succ, Prover.run_bind,
      run_iterate_readProofBit m P state reply k (Nat.le_of_succ_le hk), PMF.pure_bind]
    have hlt : k < m := hk
    simp only [readProofBit, Prover.run_map, Prover.run_query, proverOracle, StateT.run,
      decodeAddress_encAddress, proofBit, List.length_ofFn, List.getElem?_cons_zero,
      Option.getD_some, hlt, ↓reduceIte, PMF.pure_map, Prod.map_apply, id_eq, List.take_succ_cons,
      List.take_zero, List.headD_cons, List.getD_eq_getElem?_getD, List.ofFn_succ',
      List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

private theorem acceptProb_npVerifier {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (P : Prover Unit) :
    acceptProb [{ challengeLength := 0, proofLength := p.eval (enc a).length }]
        (npVerifier enc p V a) P =
      (((P.respond ((), [])).run P.init).map fun x =>
        V (a, List.ofFn fun i : Fin (p.eval (enc a).length) => x.1.getD i false)) true := by
  dsimp only [acceptProb, npVerifier]
  set m := p.eval (enc a).length
  have hchal :
      (proverOracle [{ challengeLength := 0, proofLength := m }] P).run
        (List.take 0 <$> ProbOracleComp.query (.challenge, [])) (P.init, []) =
      ((P.respond ((), [])).run P.init).map fun x => ([], x.2, [x.1]) := by
    simp only [Prover.run_map, Prover.run_query, proverOracle, StateT.run, List.length_nil,
      List.getElem?_cons_zero, Option.getD_some, List.ofFn_zero, List.nil_append, PMF.map_comp,
      Function.comp_def, Prod.map_apply, List.take_zero, id_eq]
  simp only [Prover.run_bind, hchal, PMF.bind_map, PMF.map_bind, Function.comp_def,
    fun s r => run_iterate_readProofBit m P s r m le_rfl, PMF.pure_bind, Prover.run_pure,
    PMF.pure_map, List.length_singleton, decide_true, Bool.and_true]
  rfl

end InteractiveOracleProof

/-- Polynomial-time interactive oracle proofs with perfect completeness and soundness 1/3. -/
@[expose] def PromiseIOP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ (shape : α → InteractiveOracleProof.Shape)
      (V : α → FunctionOracleComp InteractiveOracleProof.Request Bool),
    ComputableInPolyTime shape enc InteractiveOracleProof.encShape ∧
    IsOraclePPTOn enc encBool V ∧
    (∀ a ∈ X.yes, ∃ P, InteractiveOracleProof.acceptProb (shape a) (V a) P = 1) ∧
    (∀ a ∈ X.no, ∀ P, InteractiveOracleProof.acceptProb (shape a) (V a) P ≤ 1 / 3)}

/-- Interactive oracle proof systems for languages. -/
@[expose] def IOP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseIOP enc}

/-- **`PromiseNP ⊆ PromiseIOP`**: a one-round IOP commits the polynomial-length witness on an
empty challenge, reads each bit of the committed word with `.read`, and evaluates the `NP`
verifier, achieving completeness `1` and soundness error `0`. -/
theorem PromiseNP_subset_PromiseIOP {α : Type} {enc : α ↪ List Bool} :
    PromiseNP enc ⊆ PromiseIOP enc := by
  intro X hX
  obtain ⟨p, V, hV, hyes, hno⟩ := mem_PromiseNP_iff.mp hX
  let round : α → InteractiveOracleProof.RoundShape :=
    fun a => { challengeLength := 0, proofLength := p.eval (enc a).length }
  have hround : ComputableInPolyTime round enc InteractiveOracleProof.encRoundShape :=
    InteractiveOracleProof.encRoundShape_mk_polyTime (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.unary_eval p).comp
          (ComputableInPolyTime.encoding_length enc)))
  have hshape : ComputableInPolyTime (fun a => [round a]) enc
      InteractiveOracleProof.encShape :=
    (ComputableInPolyTime.cons InteractiveOracleProof.encRoundShape).comp
      (hround.prod (ComputableInPolyTime.const []))
  refine ⟨fun a => [round a], InteractiveOracleProof.npVerifier enc p V,
    hshape, InteractiveOracleProof.isOraclePPTOn_npVerifier hV, fun a ha => ?_, fun a ha P => ?_⟩
  · obtain ⟨w, hw, hVw⟩ := hyes a ha
    refine ⟨Prover.const w, ?_⟩
    rw [InteractiveOracleProof.acceptProb_npVerifier]
    simp only [Prover.const, Prover.stateless, StateT.run, PMF.pure_map,
      List.ofFn_getD_eq_of_length false hw, hVw]
    exact PMF.pure_apply_self true
  · rw [InteractiveOracleProof.acceptProb_npVerifier]
    have hfalse : (fun x : List Bool × P.State =>
        V (a, List.ofFn fun i : Fin (p.eval (enc a).length) => x.1.getD i false)) =
        Function.const _ false :=
      funext fun _ => hno a ha _ List.length_ofFn
    rw [hfalse, PMF.map_const, PMF.pure_apply_of_ne _ _ (by decide)]
    exact bot_le

/-- **`NP ⊆ IOP`**: every problem in `NP` has a one-round interactive oracle proof. -/
theorem NP_subset_IOP {α : Type} {enc : α ↪ List Bool} : NP enc ⊆ IOP enc :=
  fun _ hA => PromiseNP_subset_PromiseIOP (ofSet_mem_PromiseNP.mpr hA)

end Cslib.Complexity
