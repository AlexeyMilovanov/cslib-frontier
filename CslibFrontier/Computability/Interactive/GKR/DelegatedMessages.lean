/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Multiplexing delegated line queries with ordinary GKR messages

Every delegated request carries the equation and a request for its stateless honest prover.
The initial delimiter encodes a noncanonical binary natural, and the final bit is false.
This makes these requests distinguishable from both kinds of GKR challenge and from a
request for the next prover polynomial.

## Main definitions

* `LineEquation.requestWord`: framed delegated request word distinguishing delegated queries from
  core GKR messages.
* `LineEquation.decodeRequestWord`: computable total parser inverting `requestWord` and returning
  `none` on `encNat`, `encNatList`, and all non-image words.
* `LineEquation.combinedRespond`: prover response dispatcher routing delegated requests and core
  GKR messages.

## Main results

* `LineEquation.decodeRequestWord_requestWord`, `LineEquation.decodeRequestWord_eq_some_iff`:
  exact inversion characterization of `decodeRequestWord`.
* `LineEquation.computableInPolyTime_decodeRequestWord`: polynomial-time computability of
  `decodeRequestWord` for any polynomial-time decoder of the index type `I`.
* `LineEquation.combinedRespond_eq_decodeRequestWord`: equivalence between the classical
  `combinedRespond` dispatch and the computable `decodeRequestWord` parser.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

variable {I : Type} (encI : I ↪ List Bool)

namespace LineEquation

/-- Framed `LineEquation I` paired with an optional raw bit-word subprotocol message
(empty word for `none`, `true :: msg` for `some msg`). -/
abbrev encRequestPayload (I : Type) (encI : I ↪ List Bool) :
    LineEquation I × Option (List Bool) ↪ List Bool :=
  encProd (encLineEquation I encI) (encSilentOption encBits)

/-- Optional delegated request payload: empty word for `none`, `true :: payload` for `some`. -/
abbrev encDecodedRequest (I : Type) (encI : I ↪ List Bool) :
    Option (LineEquation I × Option (List Bool)) ↪ List Bool :=
  encSilentOption (encRequestPayload I encI)

/-- A delegated request. The absence of a payload asks the prover whether it endorses the
equation. A present payload is one of the subprotocol's ordinary word requests. -/
def requestWord (q : LineEquation I) (msg : Option (List Bool)) : List Bool :=
  delimit [false] ++ encRequestPayload I encI (q, msg) ++ [false]

theorem requestWord_injective : Function.Injective
    (fun x : LineEquation I × Option (List Bool) => requestWord encI x.1 x.2) := by
  intro a b h
  simpa only [requestWord, List.append_cancel_right_eq, List.append_cancel_left_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.eta] using h

theorem length_encLineEquation_le_requestWord (q : LineEquation I) (msg : Option (List Bool)) :
    (encLineEquation I encI q).length ≤ (requestWord encI q msg).length := by
  simp only [requestWord, encRequestPayload, List.length_append, length_encProd,
    List.length_singleton]
  omega

private theorem last_bits_ne_false (n : ℕ) : n.bits.getLast? ≠ some false := by
  have h := List.rdropWhile_eq_self_iff.mp
    ((bits_ofBits n.bits).symm.trans (congrArg Nat.bits (Nat.foldr_bit_bits n)))
  by_cases hn : n.bits = []
  · simp [hn]
  · simpa [List.getLast?_eq_some_getLast hn] using h hn

theorem requestWord_ne_encNat (q : LineEquation I) (msg : Option (List Bool)) (n : ℕ) :
    requestWord encI q msg ≠ encNat n := by
  intro h
  apply last_bits_ne_false n
  simpa only [requestWord, encNat_apply, List.getLast?_concat] using
    (congrArg List.getLast? h).symm

theorem requestWord_ne_encNatList (q : LineEquation I) (msg : Option (List Bool)) (ns : List ℕ) :
    requestWord encI q msg ≠ encNatList ns := by
  intro h
  cases ns with
  | nil => simp [requestWord] at h
  | cons n ns =>
    change (delimit [false] ++ _) ++ [false] = delimit n.bits ++ encNatList ns at h
    rw [List.append_assoc] at h
    have heq := (delimit_append_inj h).1
    exact last_bits_ne_false n (by rw [← heq]; rfl)

/-- Total polynomial-time decoder for `encLineEquation I encI`, given a decoder for `encI`. -/
def lineEquationDecoder {I : Type} {encI : I ↪ List Bool} (D : Decoder encI) :
    Decoder (encLineEquation I encI) :=
  let dL := Decoder.list Decoder.nat
  (D.pair (Decoder.nat.pair (Decoder.nat.pair (dL.pair (dL.pair (dL.pair
    (Decoder.nat.pair (Decoder.nat.pair Decoder.nat)))))))).map
    (fun ⟨idx, layer, modulus, pt, l, r, claim, a0, a1⟩ =>
      ⟨idx, layer, modulus, pt, l, r, claim, a0, a1⟩)
    (fun q => (q.index, q.layer, q.modulus, q.point, q.left, q.right, q.claim, q.atZero, q.atOne))
    (fun _ => rfl)
    (fun _ => by simp [encLineEquation_apply, encLineEquationFields])

/-- Computable exact inverter for `requestWord encI`. Strips the leading `delimit [false]` prefix
and trailing `false` bit, decodes the payload with `D`, and checks exact round-trip equality with
`requestWord encI` so every word outside its range returns `none`. -/
def decodeRequestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (word : List Bool) : Option (LineEquation I × Option (List Bool)) :=
  let body := (word.drop 3).take ((word.drop 3).length - 1)
  let cand := (Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).decode body
  if decide (requestWord encI cand.1 cand.2 = word) then some cand else none

theorem decodeRequestWord_requestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (q : LineEquation I) (msg : Option (List Bool)) :
    decodeRequestWord D (requestWord encI q msg) = some (q, msg) := by
  have hdrop : (requestWord encI q msg).drop 3 = encRequestPayload I encI (q, msg) ++ [false] := by
    simp [requestWord, delimit, List.append_assoc]
  have hbody : ((requestWord encI q msg).drop 3).take
      (((requestWord encI q msg).drop 3).length - 1) = encRequestPayload I encI (q, msg) := by
    rw [hdrop, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left]
  simp only [decodeRequestWord, hbody]
  rw [(Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).decode_enc (q, msg)]
  simp

theorem decodeRequestWord_eq_some_iff {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (word : List Bool) (p : LineEquation I × Option (List Bool)) :
    decodeRequestWord D word = some p ↔ requestWord encI p.1 p.2 = word := by
  constructor
  · intro h
    dsimp only [decodeRequestWord] at h
    split_ifs at h with heq
    · obtain rfl := Option.some.inj h
      exact of_decide_eq_true heq
  · rintro rfl
    exact decodeRequestWord_requestWord D p.1 p.2

theorem decodeRequestWord_encNat {I : Type} {encI : I ↪ List Bool} (D : Decoder encI) (n : ℕ) :
    decodeRequestWord D (encNat n) = none := by
  cases h : decodeRequestWord D (encNat n) with
  | none => rfl
  | some p =>
    exact absurd ((decodeRequestWord_eq_some_iff D _ p).mp h)
      (requestWord_ne_encNat encI p.1 p.2 n)

theorem decodeRequestWord_encNatList {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (ns : List ℕ) :
    decodeRequestWord D (encNatList ns) = none := by
  cases h : decodeRequestWord D (encNatList ns) with
  | none => rfl
  | some p =>
    exact absurd ((decodeRequestWord_eq_some_iff D _ p).mp h)
      (requestWord_ne_encNatList encI p.1 p.2 ns)

/-- Exact inversion of `requestWord encI` is computable in polynomial time. -/
theorem computableInPolyTime_decodeRequestWord {I : Type} {encI : I ↪ List Bool}
    (D : Decoder encI) :
    ComputableInPolyTime (decodeRequestWord D) encBits (encDecodedRequest I encI) := by
  let dec (w : List Bool) :=
    (Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).decode
      ((w.drop 3).take ((w.drop 3).length - 1))
  have hdec :=
    (Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).computableInPolyTime
  have hbody : ComputableInPolyTime
      (fun w : List Bool => (w.drop 3).take ((w.drop 3).length - 1)) encBits encBits := by polytime
  have hcand : ComputableInPolyTime dec encBits (encRequestPayload I encI) := hdec.comp hbody
  have hreq : ComputableInPolyTime
      (fun p : LineEquation I × Option (List Bool) => requestWord encI p.1 p.2)
      (encRequestPayload I encI) encBits := by
    have hpay : ComputableInPolyTime (fun p : LineEquation I × Option (List Bool) =>
        encRequestPayload I encI p) (encRequestPayload I encI) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    unfold requestWord
    polytime
  unfold decodeRequestWord
  polytime

/-- Forward a verifier request to the line prover and read its bounded reply. -/
private noncomputable def queryMsg (q : LineEquation I) (lim : ℕ) (msg : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take lim <$> ProbOracleComp.query ((), requestWord encI q (some msg.2))

/-- Ask for an endorsement bit, then run the amplified verifier with each request identified by
the equation. An honest prover can decline a false claim before the subprotocol starts. -/
noncomputable def withMessages (V : LineEquation I → FunctionOracleComp Unit Bool)
    (limit : LineEquation I → ℕ) (q : LineEquation I) : FunctionOracleComp Unit Bool := do
  let endorsement ← List.take 1 <$> ProbOracleComp.query ((), requestWord encI q none)
  if endorsement = [true] then
    ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)
  else
    pure false

theorem isOraclePPTOn_withMessages {V : LineEquation I → FunctionOracleComp Unit Bool}
    {limit : LineEquation I → ℕ} (hV : IsOraclePPTOn (encLineEquation I encI) encBool V)
    (hl : ComputableInPolyTime limit (encLineEquation I encI) encUnary) :
    IsOraclePPTOn (encLineEquation I encI) encBool (withMessages encI V limit) := by
  let eqEnc := encLineEquation I encI
  have hsend : IsOraclePPTOn (encProd eqEnc (encProd (encFinEnum Unit) encBits)) encBits
      (fun p : LineEquation I × (Unit × List Bool) => queryMsg encI p.1 (limit p.1) p.2) := by
    realize_ppt [queryMsg, requestWord, eqEnc]
  have hbody : IsOraclePPTOn eqEnc encBool
      (fun q => ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)) :=
    hV.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit) (prepare := id) .id' hsend
  realize_ppt [withMessages, requestWord]

/-- Framing preserves soundness, including for a prover which changes its state when asked
whether it endorses the equation. -/
theorem withMessages_sound {V : LineEquation I → FunctionOracleComp Unit Bool}
    (limit : LineEquation I → ℕ) (q : LineEquation I) (δ : ℝ≥0∞)
    (hs : ∀ P, acceptProb (V q) P ≤ δ) (P : Complexity.Prover Unit) :
    acceptProb (withMessages encI V limit q) P ≤ δ := by
  rw [acceptProb, withMessages, Prover.run_bind, PMF.map_bind, PMF.bind_apply]
  apply Probability.PMF.tsum_mul_le_of_forall_le
  intro a
  by_cases ha : a.1 = [true]
  · simp only [ha, ↓reduceIte]
    let child : Complexity.Prover Unit := { P with
      init := a.2
      respond := fun r => ProbOracleComp.runWith P.respond (queryMsg encI q (limit q) r) }
    simpa only [acceptProb, child, Prover.run_eq_runWith, ProbOracleComp.runWith_simulate] using
      hs child
  · simp [ha]

open Classical in
/-- The message handler used by the combined prover. -/
noncomputable def combinedRespond (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Unit × List Bool → StateT P.State PMF (List Bool) := fun (op, word) s =>
  Function.extend (fun a : LineEquation I × Option (List Bool) => requestWord encI a.1 a.2)
    (fun a => PMF.pure (a.2.elim [decide (a.1.Correct C)] (answer a.1), s))
    (fun w => P.respond (op, w) s) word

/-- Use the original prover for GKR exchanges. Answer each framed request using its own
equation, leaving the outer prover state unchanged. -/
noncomputable abbrev combinedProver (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Complexity.Prover Unit :=
  { P with respond := combinedRespond encI C answer P }

open Classical in
theorem combinedProver_request (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit)
    (q : LineEquation I) (msg : Option (List Bool)) (s : P.State) :
    combinedRespond encI C answer P ((), requestWord encI q msg) s =
      PMF.pure (msg.elim [decide (q.Correct C)] (answer q), s) := by
  unfold combinedRespond
  exact (requestWord_injective encI).extend_apply _ _ (q, msg)

theorem combinedProver_ordinary (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) (w : List Bool)
    (hw : (∃ n, encNat n = w) ∨ ∃ ns, encNatList ns = w) (s : P.State) :
    combinedRespond encI C answer P ((), w) s = P.respond ((), w) s := by
  unfold combinedRespond
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨a, ha⟩
  obtain ⟨n, rfl⟩ | ⟨ns, rfl⟩ := hw
  · exact requestWord_ne_encNat encI _ _ _ ha
  · exact requestWord_ne_encNatList encI _ _ _ ha

/-- A delegated line check run against any prover oracle that endorses `q` and answers framed
subprotocol requests with `answer q` returns `true` with certainty, preserving the outer state. -/
theorem runWith_withMessages_of_respond
    (V : LineEquation I → FunctionOracleComp Unit Bool)
    (answer : LineEquation I → List Bool → List Bool)
    (limit : LineEquation I → ℕ)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool))
    (q : LineEquation I) (s : State) (hb : ∀ m, (answer q m).length ≤ limit q)
    (hc : acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1)
    (hnone : respond ((), requestWord encI q none) s = PMF.pure ([true], s))
    (hsome : ∀ m s, respond ((), requestWord encI q (some m)) s = PMF.pure (answer q m, s)) :
    ProbOracleComp.runWith respond (withMessages encI V limit q) s = PMF.pure (true, s) := by
  rw [withMessages, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, hnone]
  simp only [PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, List.take_succ_cons, List.take_zero,
    ↓reduceIte, ProbOracleComp.runWith_simulate]
  have hresp : (fun r => ProbOracleComp.runWith respond (queryMsg encI q (limit q) r)) =
      fun (r : Unit × List Bool) (s' : State) => PMF.pure (answer q r.2, s') := by
    funext r s'
    simp only [queryMsg, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hsome,
      PMF.pure_map, Prod.map, id_eq, List.take_of_length_le (hb r.2)]
  rw [hresp, ProbOracleComp.runWith_pure_state]
  let μ := OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
    (fun r : Unit × List Bool => PMF.pure (answer q r.2))) (V q)
  have hwin : μ true = 1 := by
    have hh := hc
    simp only [acceptProb, Prover.stateless, Prover.run_eq_runWith,
      ProbOracleComp.runWith_pure_state, PMF.map_comp, Function.comp_def] at hh
    change (μ.map id) true = 1 at hh
    simpa only [PMF.map_id] using hh
  have hsupp := (PMF.apply_eq_one_iff μ true).1 hwin
  apply Probability.PMF.map_eq_pure_iff.mpr
  intro b hmem
  have : b = true := (show b ∈ ({true} : Set Bool) from hsupp ▸ hmem)
  simp [this]

open Classical in
/-- A line check run against the combined prover returns the truth value of the equation with
certainty, while leaving the outer state untouched. -/
theorem combinedProver_withMessages (C : I → LayeredCircuit)
    (V : LineEquation I → FunctionOracleComp Unit Bool)
    (answer : LineEquation I → List Bool → List Bool)
    (limit : LineEquation I → ℕ) (hb : ∀ q m, (answer q m).length ≤ limit q)
    (hc : ∀ q, q.Correct C → acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1)
    (P : Complexity.Prover Unit) (q : LineEquation I) (s : P.State) :
    (combinedProver encI C answer P).run (withMessages encI V limit q) s =
      PMF.pure (decide (q.Correct C), s) := by
  by_cases h : q.Correct C
  · simp only [h, decide_true, Prover.run_eq_runWith]
    exact runWith_withMessages_of_respond (encI := encI) V answer limit
      (combinedProver encI C answer P).respond q s (hb q) (hc q h)
      (by simp [combinedProver, combinedProver_request, h])
      (fun m s' => by simp [combinedProver, combinedProver_request])
  · simp [withMessages, combinedProver, Prover.run_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, combinedProver_request, h]

open Classical in
/-- Dispatching via `decodeRequestWord D` and any decider `check` for `LineEquation.Correct C`
agrees with `combinedRespond` on every word. -/
theorem combinedRespond_eq_decodeRequestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (C : I → LayeredCircuit) (check : LineEquation I → Bool)
    (hcheck : ∀ q, check q = true ↔ q.Correct C)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit)
    (word : List Bool) (s : P.State) :
    combinedRespond encI C answer P ((), word) s =
      match decodeRequestWord D word with
      | some (q, msg) => PMF.pure (msg.elim [check q] (answer q), s)
      | none => P.respond ((), word) s := by
  cases h : decodeRequestWord D word with
  | some p =>
    rcases p with ⟨q, msg⟩
    have hword : requestWord encI q msg = word :=
      (decodeRequestWord_eq_some_iff D word (q, msg)).mp h
    rw [← hword, combinedProver_request]
    have hdec : decide (q.Correct C) = check q := Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_iff, hcheck])
    rw [hdec]
  | none =>
    unfold combinedRespond
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨a, ha⟩
    have hsome := (decodeRequestWord_eq_some_iff D word a).mpr ha
    rw [h] at hsome
    cases hsome

end LineEquation
end Cslib.Interactive.GKR
