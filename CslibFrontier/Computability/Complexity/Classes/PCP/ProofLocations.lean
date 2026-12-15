/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PCP.NP
public import CslibFrontier.Computability.Complexity.Classes.PCP.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.BinaryQueryCover
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# The effective length of PCP proofs

A PCP verifier of query complexity `q` and randomness complexity `r` examines, on a fixed input,
at most `(2 ^ q - 1) * 2 ^ r ≤ 2 ^ (q + r)` locations of its proof oracle over all its coin
sequences and all answers it may receive; a non-adaptive verifier examines at most `2 ^ r · q`
[Goldreich, Exercise 9.15][Goldreich2007DraftR5].

## Statement-to-source mapping

Goldreich's adaptive verifier is a probabilistic oracle machine that may choose each query from
its private coins and the answers to earlier queries. In this library's adaptive proof-oracle
model (`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`), a verifier on encoded
instances `enc : α ↪ List Bool` is a family `V : α → FunctionOracleComp Unit Bool` interacting with
a bit-valued proof `π : List Bool → Bool` through `Prover.ofProof π`. When `V a` draws at most
`r (enc a).length` fair coins (`unifSpec 1`) and makes at most `q (enc a).length` external queries
(in any adaptively interleaved order), `Cslib.Complexity.exists_proofLocations_adaptive` produces
a finite set `S : Finset (List Bool)` of proof addresses of size at most
`(2 ^ q (enc a).length - 1) * 2 ^ r (enc a).length` (hence `≤ 2 ^ (q n + r n)`)
such that:

* against every proof `π : List Bool → Bool`, every address queried on every supported execution
  belongs to `S`; and
* any two proofs `π₁, π₂` agreeing on `S` yield the same acceptance probability
  `acceptProb (V a) (Prover.ofProof π₁) = acceptProb (V a) (Prover.ofProof π₂)`.

The library's `Cslib.Complexity.PCPVerifier` is non-adaptive: the list of queried locations is a
function of the input and the random string. For them the bound
(`Cslib.Complexity.IsPCPVerifier.card_toFinset_queryTable_le`) counts the distinct locations in
`PCPVerifier.queryTable`, which lists the locations queried on all random strings of the right
length (`PCPVerifier.mem_queryTable`). The randomness and query bounds of `IsPCPVerifier` are the
functions `r` and `q` of the encoded length `n` of the instance.

## Main results

* `Cslib.Complexity.exists_proofLocations_adaptive`: an adaptive proof-oracle verifier using at
  most `r(n)` fair coins and `q(n)` queries on instances of encoded length `n` examines at most
  `(2 ^ q(n) - 1) * 2 ^ r(n) ≤ 2 ^ (q(n) + r(n))` distinct proof locations across all coins and
  all bit-valued proofs, and its acceptance probability depends only on the proof on that set.
* `Cslib.Complexity.IsPCPVerifier.card_toFinset_queryTable_le`: a non-adaptive verifier examines at
  most `2 ^ r(n) · q(n)` locations on an instance of encoded length `n`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of April 2007,
  Exercise 9.15][Goldreich2007DraftR5]
-/

public section

namespace Cslib

namespace Complexity

open Cslib.Probability

variable {α : Type*} {enc : α ↪ List Bool} {r q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}

/-- **The effective length of adaptive PCP proofs**
[Goldreich, Exercise 9.15][Goldreich2007DraftR5]: an adaptive proof-oracle verifier
`V : α → FunctionOracleComp Unit Bool` using at most `r n` fair coins (`unifSpec 1`) and `q n`
queries on an instance `a` of encoded length `n = (enc a).length` examines, over all its coin
sequences and all bit-valued proof oracles `Prover.ofProof π`, at most
`(2 ^ q(n) - 1) * 2 ^ r(n)` distinct locations (and in particular at most `2 ^ (q(n) + r(n))`),
and its acceptance probability depends only on the proof's values on that finite set. -/
theorem exists_proofLocations_adaptive (V : α → FunctionOracleComp Unit Bool) (a : α)
    (hcoins : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (V a) (r (enc a).length))
    (hbinary : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (V a))
    (hqueries : (V a).IsQueryBounded (q (enc a).length)) :
    ∃ S : Finset (List Bool),
      S.card ≤ (2 ^ q (enc a).length - 1) * 2 ^ r (enc a).length ∧
      (∀ (π : List Bool → Bool) (res : Bool)
          (log : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)),
        (res, (), log) ∈ (ProbOracleComp.runWith
          (OracleComp.withTranscript (Prover.ofProof π).respond) (V a) ((), [])).support →
        ∀ addr reply, ⟨((), addr), reply⟩ ∈ log → addr ∈ S) ∧
      (∀ π₁ π₂ : List Bool → Bool, (∀ addr ∈ S, π₁ addr = π₂ addr) →
        acceptProb (V a) (Prover.ofProof π₁) = acceptProb (V a) (Prover.ofProof π₂)) := by
  classical
  let handler : Unit × List Bool → ProbOracleComp (fun _ : Unit × List Bool => Bool) (List Bool) :=
    fun p => ([·] : Bool → List Bool) <$> ProbOracleComp.query p
  let prog := ProbOracleComp.simulate handler (V a)
  have hprog_eq : prog = OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) handler)
      (V a) := OracleComp.substitute_eq_interpret _ _
  have hcoins' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      prog (r (enc a).length) :=
    ProbOracleComp.isCostBounded_simulate (fun _ =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ 0⟩) hcoins
  have hbinary' : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) prog :=
    have hstep : ∀ x : ℕ ⊕ Unit × List Bool,
        (if Sum.elim (· = 1) (fun _ => True) x then 0 else 1) =
          Sum.elim (fun k => if k = 1 then 0 else 1) (fun _ => 0) x :=
      fun | .inl k => by by_cases hk : k = 1 <;> simp [hk] | .inr _ => by simp
    (ProbOracleComp.isCostBounded_simulate (coinCost := fun k => if k = 1 then 0 else 1)
      (cost := fun _ => 0) (cost' := fun _ => 0)
      (fun _ => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ 0⟩)
      (hbinary.of_le fun x => (hstep x).ge)).of_le fun x => (hstep x).le
  have hqueries' : prog.IsQueryBounded (q (enc a).length) :=
    hqueries.simulate fun _ =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ 0⟩
  obtain ⟨cover, hcard, hsat⟩ :=
    ProbOracleComp.exists_finset_query_cover_of_binary hcoins' hbinary' hqueries'
  let bitO (π : List Bool → Bool) : Unit × List Bool → StateT Unit PMF Bool :=
    fun p _ => PMF.pure (π p.2, ())
  refine ⟨cover.image Prod.snd, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro π res log hmem
    let mapEntry : ((_ : Unit × List Bool) × Bool) → ((_ : Unit × List Bool) × List Bool) :=
      fun e => ⟨e.1, [e.2]⟩
    have htr := ProbOracleComp.runWith_map_response_state (fun _ b => [b])
      (OracleComp.withTranscript (bitO π)) (OracleComp.withTranscript (Prover.ofProof π).respond)
      (fun st => (st.1, st.2.map mapEntry))
      (fun p ⟨⟨⟩, tr⟩ => by simp [bitO, Prover.ofProof, OracleComp.withTranscript, mapEntry])
      (V a) ((), [])
    rw [← hprog_eq, List.map_nil] at htr
    rw [← htr, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨_, _, log'⟩, hlog', hEq⟩ := hmem
    obtain ⟨_, _, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hEq
    intro addr reply hentry
    obtain ⟨⟨⟨⟨⟩, addr'⟩, b'⟩, he', hmap⟩ := List.mem_map.mp hentry
    simp only [mapEntry, Sigma.mk.injEq, Prod.mk.injEq, true_and] at hmap
    exact hmap.1 ▸ Finset.mem_image_of_mem Prod.snd
      (hsat.forall_mem_transcript (bitO π) hlog' ⟨((), addr'), b'⟩ he')
  · intro π₁ π₂ hagree
    have hrun (π : List Bool → Bool) :
        ProbOracleComp.runWith (Prover.ofProof π).respond (V a) () =
          ProbOracleComp.runWith (bitO π) prog () := by
      have h := ProbOracleComp.runWith_map_response_state (fun _ b => [b]) (bitO π)
        (Prover.ofProof π).respond id (fun p ⟨⟩ => by simp [bitO, Prover.ofProof]) (V a) ()
      rw [← hprog_eq] at h
      simpa only [show (fun x : Bool × Unit => (x.1, id x.2)) = id from funext fun _ => rfl,
        PMF.map_id] using h.symm
    have hbit : ProbOracleComp.runWith (bitO π₁) prog () =
        ProbOracleComp.runWith (bitO π₂) prog () := by
      rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
      exact congrArg (fun m => StateT.run m ()) (OracleComp.QueriesSatisfy.interpret_congr hsat
        (handler := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (bitO π₁))
        (handler' := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (bitO π₂))
        (fun req hreq => match req with
          | .inl _ => rfl
          | .inr p => funext fun _ => by
              simp [OracleComp.sumHandler, bitO,
                hagree p.2 (Finset.mem_image_of_mem Prod.snd hreq)]))
    simp only [acceptProb, Prover.run, Prover.ofProof, hrun, hbit]

/-- **The effective length of non-adaptive PCP proofs**
[Goldreich, Exercise 9.15][Goldreich2007DraftR5]: a non-adaptive verifier using at most `r n`
random bits and `q n` queries on instances of encoded length `n` examines, over all its random
strings, at most `2 ^ r(n) · q(n)` distinct locations of the proof. -/
theorem IsPCPVerifier.card_toFinset_queryTable_le (h : IsPCPVerifier enc r q V A) (a : α) :
    (V.queryTable a).toFinset.card ≤ 2 ^ r (enc a).length * q (enc a).length := by
  have hsum : (V.queryTable a).length ≤ 2 ^ V.coins a * q (enc a).length := by
    rw [PCPVerifier.queryTable, List.length_flatMap]
    -- every random string of the enumeration contributes at most `q n` queries
    refine (List.sum_le_length_nsmul (n := q (enc a).length) _ fun m hm => ?_).trans_eq
      (by simp)
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hm
    exact h.length_queries_le a word (BitString.mem_enumList.mp hword)
  exact (List.toFinset_card_le _).trans (hsum.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (h.coins_le a))))

end Complexity

end Cslib
