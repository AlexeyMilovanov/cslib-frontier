/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Concrete Query-Bounded Security for UC Symmetric Authenticated Encryption

Original library infrastructure (no cited theorem) proving `1:1` concrete query-budget transfers
for `aeProtocol E` realizing `faeFixedLen` in this library's static-corruption, single-session,
pull-based word-port UC model (`#11047`, `#6043`, `#4088`), built additively on `UCSymmetricAE` and
`UCSymmetricAE.Reduction`:

* `isQueryBounded_ucToAEAdversary`: every UC activation handled by `aeReductionHandler` makes at
  most `1` primitive AE oracle query, so any absorbed UC environment making at most `q` queries
  lowers to `ucToAEAdversary` making at most `q` AE queries.
* `uc_ae_indistinguishableWithin_of_queryWithin`: concrete `1:1` (`q ↦ q`) query-bounded
  `Game.IndistinguishableWithin` transfer (`εQ κ q` for `C = ∅`, and unconditional `0` for
  `C.Nonempty`).

Because `Game.WithinQueries` counts external oracle queries only and leaves finite control and local
runtime unbounded (like `CslibFrontier/Crypto/Computational/MAC/Concrete.lean`), fixed-key
computational ciphers can be broken by unbounded-time key search under `Game.WithinQueries`; the
non-trivial regime for `Game.WithinQueries` is information-theoretic bounded-query AE (e.g.,
`0`-query bounds and query-preservation accounting ahead of `#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEUCQueryWithin`: `q`-query UC tester admissibility predicate for
  query-bounded concrete UC AE security.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucToAEAdversary`: `1:1` query upper bound from the
  absorbed UC environment to `ucToAEAdversary`.
* `Cslib.Crypto.Protocols.UC.uc_ae_indistinguishableWithin_of_queryWithin`: `1:1` query-bounded
  `Game.IndistinguishableWithin` UC security (`0` when `C.Nonempty`, `εQ κ q` when `C = ∅`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation context.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1,
  Definition 5.4 and Theorem 5.5 (Real/Ideal Authenticated Encryption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11, and 9.4 (concrete reduction accounting).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Concrete AE `1:1` query preservation -/

/-- Each UC activation processed by `aeReductionHandler` issues at most one external query to the
primitive AE oracle. -/
private theorem aeReductionHandler_isQueryBounded_one (n ctB : ℕ)
    (req : aeExecWire.Channel × List Bool) (st : AERedState) :
    ((aeReductionHandler n ctB req).run st).IsQueryBounded 1 := by
  rcases req with ⟨c | c, w⟩
  · rcases c with ⟨⟩
    dsimp only [aeReductionHandler, StateT.run]
    split_ifs
    · split
      · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
    · split
      · split
        · exact OracleComp.IsCostBounded.pure _ 1
        · split
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact ProbOracleComp.isCostBounded_query_map_bind
              (cost := fun _ : Bool × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
  · rcases c with ⟨⟩
    dsimp only [aeReductionHandler, StateT.run]
    cases aeRealNetPort.queryDecoder.decode w with
    | inl _ => exact OracleComp.IsCostBounded.pure _ 1
    | inr netq =>
      cases netq with
      | deliverSend =>
        cases st.pending0 with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some m =>
          dsimp only
          split_ifs
          · exact ProbOracleComp.isCostBounded_query_map_bind
              (cost := fun _ : Bool × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
          · exact OracleComp.IsCostBounded.pure _ 1
      | deliverRecv _ | getKey =>
        exact OracleComp.IsCostBounded.pure _ 1

/-- `1:1` query upper bound: if `absorbAdversary ∅ A Z κ z` makes at most `q` UC queries
for every `z ∈ (draw κ).eval.support`, then `ucToAEAdversary ctBound A Z draw κ aux` makes at
most `q` primitive AE queries. -/
theorem isQueryBounded_ucToAEAdversary {Q R : Type} (ctBound : ℕ → ℕ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler)
    (κ q : ℕ) (aux : List Bool)
    (hZ : ∀ z ∈ (draw κ).eval.support, (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    (ucToAEAdversary ctBound A Z draw κ aux).IsQueryBounded q := by
  dsimp only [ucToAEAdversary]
  rw [← Nat.zero_add q]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind_on_support fun z hz => ?_
  rw [ProbOracleComp.support_sample] at hz
  exact (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
    (aeReductionHandler_isQueryBounded_one κ (ctBound κ))
    (aeExecWire.isQueryBounded_lowerWith (aeReplyCap ctBound κ) (hZ z hz)) {}).bind_pure

/-! ### Query-bounded concrete UC realizations -/

/-- Query-budget admissibility predicate on `(Z, draw)` testers for `AEUC` security. -/
@[expose] def AEUCQueryWithin {Q R : Type}
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (κ q : ℕ)
    (tester : Environment 2 AEInput AEOutput Q R × Computational.Sampler) : Prop :=
  C = ∅ → ∀ z ∈ (tester.2 κ).eval.support, (absorbAdversary ∅ A tester.1 κ z).IsQueryBounded q

/-- **`Game.IndistinguishableWithin` transfer for UC Symmetric AE (`1:1` query map `q ↦ q`):**
from query-bounded real/ideal AE security (`Game.WithinQueries`), any `(A, Z, draw)` whose
absorbed execution `absorbAdversary ∅ A Z κ z` makes at most `q` UC queries for every
`z ∈ (draw κ).eval.support` has UC distinguishing advantage at most `εQ κ q` when `C = ∅` and
`0` when `C.Nonempty`. -/
theorem uc_ae_indistinguishableWithin_of_queryWithin {Q R : Type} {E : SymmetricCipher}
    {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (aeProtocol E) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1)
          tester.2 κ)
      (AEUCQueryWithin A C) (fun κ q => if C = ∅ then εQ κ q else 0) := by
  intro κ q tester hZ
  dsimp only
  by_cases hC : C.Nonempty
  · have heq : Computational.sampled (exec (aeProtocol E) A C tester.1) tester.2 κ =
        Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1)
          tester.2 κ :=
      congrArg ((tester.2 κ).eval.bind ·) (funext fun z =>
        eval_exec_aeProtocol_of_nonempty E A hC tester.1 κ z)
    simp only [Finset.ne_empty_iff_nonempty.mpr hC, ↓reduceIte, heq, Game.advantage_self, le_rfl]
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCe
    simp only [↓reduceIte]
    obtain ⟨ctBound, -, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
    rw [advantage_uc_ae_eq_realIdealAE E ctBound hct A tester.1 tester.2 κ]
    exact hAE κ q (ucToAEAdversary ctBound A tester.1 tester.2)
      (isQueryBounded_ucToAEAdversary ctBound A tester.1 tester.2 κ q [] (hZ rfl))

end Cslib.Crypto.Protocols.UC
