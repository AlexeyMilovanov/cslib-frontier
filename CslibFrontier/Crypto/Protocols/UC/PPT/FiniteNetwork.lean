/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.PolyTime

/-! # Strict-PPT certificates for finite-state network handlers

The initial state and transition table are independent of the security parameter. The
transition program may use the adversarial network. A word-level certificate for each
lowered transition therefore suffices by finite dispatch on the coalition, request and
decoded state. This construction is used by the coin-tossing and receiver-output AND simulators.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Lift certificates for individual finite-state transitions to the actual encoded network
machine, including decoding arbitrary words, the imported-reply prefix bound and state growth. -/
@[expose] def PPTCertificate.ofFiniteNetwork {n : ℕ} {State AQ AR NQ NR : Type}
    [Finite State] [Finite AQ]
    (initial : State) (step : Finset (Fin n) → AQ → State →
      ProbOracleComp (netSpec NQ NR) (AR × State))
    (ideal : WordPort NQ NR) (real : WordPort AQ AR)
    (enc : State ↪ List Bool) (decoder : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply enc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (step C q s))) :
    PPTCertificate (n := n) (fun _ C => { State := State, init := pure initial, handle := step C })
      (WordInterface.net ideal) (WordInterface.net real) where
  codec _ _ := ⟨enc, decoder.decode, decoder.decode_enc⟩
  init := (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (enc initial)).isPPTOn
  normalize := by
    have _ := decoder.computableInPolyTime
    polytime
  handle := by
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    have _ := real.queryDecoder.computableInPolyTime
    have _ := decoder.computableInPolyTime
    let tag : Call → Finset (Fin n) × AQ × State :=
      fun x => (x.1.corrupted, real.queryDecoder.decode x.2.1.2, decoder.decode x.2.2)
    let branch : Finset (Fin n) × AQ × State → Call → FunctionOracleComp Unit
        (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x => (fun r : AR × State => (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) x.1.replyBound (step C q s)
    have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases
        (tagEncoding := encProd (encFinite (Finset (Fin n))) (encProd real.query enc))
        (tag := tag) (branch := branch) (by polytime [encCall, encHandlerCall, tag])
        (fun ⟨C, q, s⟩ =>
          ((lower C q s).map (f := fun r : AR × State => (real.reply r.1, enc r.2))
            (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
              fun _ => rfl)).preprocess
            (input := encCall) (prepare := fun x => x.1.replyBound)
            (by polytime [encCall, encHandlerCall]))
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

/-- Any `ProbOracleComp (netSpec Q R) α` that only samples fair bits (`unifFin 1`) and queries a
finite-reply `WordPort Q R` lowers to a uniform strict-oracle-PPT computation on
`WordInterface.net port`. -/
theorem WordPort.isOraclePPTOn_lowerWith_of_fairCoins {Q R α : Type}
    (port : WordPort Q R) [Finite R] {out : α ↪ List Bool}
    (p : ProbOracleComp (netSpec Q R) α)
    (hp : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net port) limit p) := by
  have hunif : IsPPTOn encUnary (encFinite (Fin 2)) (fun _ => ProbComp.unifFin 1) :=
    ((isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite
      (fun b : Bool => if b then (1 : Fin 2) else 0))).congr fun _ => by
      ext i
      fin_cases i <;>
        simp [ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype]
  induction p with
  | pure a =>
    exact (port.lowerWith_pure (lim := id) (ComputableInPolyTime.const a)).congr
      fun _ _ _ _ => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl n =>
      obtain rfl : n = 1 := hq
      have hk : IsOraclePPTOn (Operation := Unit) (encProd encUnary (encFinite (Fin 2))) out
          fun z : ℕ × Fin 2 => ProbOracleComp.lowerWith (WordInterface.net port) z.1 (cont z.2) :=
        IsOraclePPTOn.finite_cases (tag := Prod.snd) (ComputableInPolyTime.snd encUnary _)
          fun b => (ih b (hcont b)).preprocess (ComputableInPolyTime.fst encUnary _)
      exact (port.lowerWith_sampleBind (lim := id) (k := fun _ => cont) hunif hk).congr
        fun _ _ _ _ => rfl
    | inr req =>
      exact (port.lowerWith_queryBind (lim := id) ComputableInPolyTime.id'
        (ComputableInPolyTime.const req) fun r => ih r (hcont r)).congr
        fun _ _ _ _ => rfl

end Cslib.Crypto.Protocols.UC
