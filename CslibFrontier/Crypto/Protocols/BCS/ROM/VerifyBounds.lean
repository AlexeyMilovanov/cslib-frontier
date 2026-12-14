/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.State
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.SuppCases

/-!
# Verifier query-cost bounds, support invariants, and ROM security games for BCS

Proves per-channel query-cost bounds (`IsCostBounded`) for `bcsChallengesProg` and `bcsVerifyROM`,
support invariants connecting accepting `bcsVerifyROM` runs under `bcsMemoize` on a collision-free
Merkle trace to valid Fiat–Shamir chains and extracted IOP transcripts accepted by `iopVerify`, and
defines the shared two-channel BCS ROM soundness and straight-line knowledge-soundness programs and
experiments (`bcsSoundnessProg`, `bcsSoundnessGame`, `bcsExecROM`, `bcsKnowledgeSoundnessGame`)
together with their query-cost bounds ([BenSassonChiesaSpooner2016]; compare [ChiesaYogev2024],
Lemma 18.5.7, Construction 25.1.1, and Construction 26.1.3).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.bcsOpeningsMerkleQueries`: total Merkle hash query budget required to
  verify a list of `MerkleOpening`s.
* `Cslib.Crypto.Protocols.BCS.bcsSoundnessProg`, `Cslib.Crypto.Protocols.BCS.bcsSoundnessGame`:
  two-channel `OracleComp` soundness program and lazy random-oracle soundness experiment.
* `Cslib.Crypto.Protocols.BCS.bcsExecROM`: combined prover-and-verifier execution in the
  two-channel BCS random-oracle model.
* `Cslib.Crypto.Protocols.BCS.bcsKnowledgeSoundnessGame`: straight-line ROM knowledge-soundness
  experiment extracting `bcsExtractWitness` from the prover's Merkle trace `tr_P` before running
  `bcsVerifyROM`.

## Main results

* `Cslib.Crypto.Protocols.BCS.isQueryBounded_bcsChallengesProg`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsFSCost_bcsVerifyROM`: Fiat–Shamir query-count bounds
  for `bcsChallengesProg` and `bcsVerifyROM`.
* `Cslib.Crypto.Protocols.BCS.isQueryBounded_bcsVerifyOpeningsProg`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le`: Merkle hash
  query-count bounds for `bcsVerifyOpeningsProg` and `bcsVerifyROM` (both unconditional depth-based
  bounds independent of adversarial proof shape and path-length-based bounds).
* `Cslib.Crypto.Protocols.BCS.validFSChain_of_mem_support_bcsChallengesProg`,
  `Cslib.Crypto.Protocols.BCS.exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM`:
  support invariants linking `bcsChallengesProg` and accepting `bcsVerifyROM` executions to
  recorded Fiat–Shamir chains and accepting `iopVerify` transcripts.
* `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsSoundnessProg`,
  `Cslib.Crypto.Protocols.BCS.bcsSoundnessGame_eq_run_bcsMemoize`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsFSCost_bcsExecROM`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsExecROM`: query-cost bounds for
  `bcsSoundnessProg` and `bcsExecROM`, and equivalence between `bcsSoundnessGame` and `bcsMemoize`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 18 (Lemma 18.5.7), Chapter 25 (Construction 25.1.1), and Chapter 26
  (Construction 26.1.3).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp

section CostBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- `bcsChallengesProg x roots` makes at most `r` Fiat–Shamir queries. -/
theorem isQueryBounded_bcsChallengesProg (x : Stmt) (roots : Fin r → List Bool) :
    IsQueryBounded (bcsChallengesProg (Chal := Chal) x roots) r := by
  induction r with
  | zero =>
    rw [bcsChallengesProg_zero]
    exact .pure Fin.elim0 0
  | succ r ih =>
    rw [bcsChallengesProg_succ]
    exact (ih (Fin.init roots)).bind fun prev =>
      (IsCostBounded.query (cost := fun _ => 1)
        (x, List.ofFn roots, List.ofFn prev)).bind_pure

/-- `bcsVerifyROM iop encSym x prf` makes at most `r` Fiat–Shamir queries for every statement `x`
and proof `prf`. -/
theorem isCostBounded_bcsFSCost_bcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsFSCost (bcsVerifyROM iop encSym x prf) r :=
  ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl).bind_zero_right
    fun chals => IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
      (bcsVerifyOpeningsProg iop encSym x prf chals)

/-- Total number of Merkle hash queries needed to verify every opening in `openings` (one leaf hash
plus `path.length` internal-node hashes per opening). -/
@[expose] def bcsOpeningsMerkleQueries {Sym : Type} (openings : List (MerkleOpening Sym)) : ℕ :=
  (openings.map fun o => o.path.length + 1).sum

private theorem isQueryBounded_zip_mapM_merkleVerifyProg (encSym : Sym → List Bool)
    (roots : Fin r → List Bool) (qs : List (Fin r × Fin (2 ^ d)))
    (ops : List (MerkleOpening Sym)) :
    IsQueryBounded
      ((qs.zip ops).mapM fun ((j, idx), ⟨val, path⟩) =>
        merkleVerifyProg d (roots j) idx.val (encSym val) path)
      (((qs.zip ops).map fun (_, o) => o.path.length + 1).sum) := by
  induction qs generalizing ops with
  | nil => exact .pure [] 0
  | cons q qs' ih =>
    cases ops with
    | nil => exact .pure [] 0
    | cons op ops' =>
      simpa only [List.zip_cons_cons, List.mapM_cons, List.map_cons, List.sum_cons] using
        (isQueryBounded_merkleVerifyProg_path_length d (roots q.1) q.2.val (encSym op.leaf)
          op.path).bind fun _ => (ih ops').bind_pure

/-- Unconditional Merkle query bound for `bcsVerifyOpeningsProg`: at most
`(iop.queries x chals).length * (d + 1)` Merkle hash queries for every proof `prf`, regardless of
the opening count or authentication path lengths. -/
theorem isQueryBounded_bcsVerifyOpeningsProg
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) (chals : Fin r → Chal) :
    IsQueryBounded (bcsVerifyOpeningsProg iop encSym x prf chals)
      ((iop.queries x chals).length * (d + 1)) := by
  unfold bcsVerifyOpeningsProg
  dsimp only
  split_ifs with hlen
  · refine ((IsCostBounded.mapM fun ((j, idx), ⟨val, path⟩) _ =>
      isQueryBounded_merkleVerifyProg d (prf.roots j) idx.val (encSym val) path).mono ?_).bind_pure
    rw [List.length_zip, hlen, min_self]
  · exact .pure false _

/-- Unconditional Merkle query bound for `bcsVerifyROM`: if `iop.queries x chals` makes at most
`q_iop` queries for every `chals`, then `bcsVerifyROM iop encSym x prf` makes at most
`q_iop * (d + 1)` Merkle hash queries for every proof `prf`, with no side condition on
`prf.openings` or opening path lengths. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) {q_iop : ℕ}
    (hqs : ∀ chals, (iop.queries x chals).length ≤ q_iop) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) (q_iop * (d + 1)) :=
  (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
    (bcsChallengesProg x prf.roots)).bind_zero_left fun chals =>
    IsCostBounded.liftLeft (cost₁ := fun _ => 1)
      (program := bcsVerifyOpeningsProg iop encSym x prf chals)
      ((isQueryBounded_bcsVerifyOpeningsProg iop encSym x prf chals).mono
        (Nat.mul_le_mul_right _ (hqs chals)))
      fun _ => le_rfl

private theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_le
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) {B : ℕ}
    (hB : ∀ chals,
      (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1).sum ≤ B) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) B :=
  (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
    (bcsChallengesProg x prf.roots)).bind_zero_left fun chals =>
    IsCostBounded.liftLeft (cost₁ := fun _ => 1)
      (program := bcsVerifyOpeningsProg iop encSym x prf chals)
      (by
        unfold bcsVerifyOpeningsProg
        dsimp only
        split_ifs
        · exact ((isQueryBounded_zip_mapM_merkleVerifyProg encSym prf.roots (iop.queries x chals)
            prf.openings).mono (hB chals)).bind_pure
        · exact .pure false B)
      fun _ => le_rfl

/-- `bcsVerifyROM iop encSym x prf` makes at most `bcsOpeningsMerkleQueries prf.openings` Merkle
hash queries, independently of the random Fiat–Shamir challenges. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf)
      (bcsOpeningsMerkleQueries prf.openings) := by
  refine isCostBounded_bcsMTCost_bcsVerifyROM_of_le iop encSym x prf fun chals => ?_
  suffices ∀ (qs : List (Fin r × Fin (2 ^ d))) (ops : List (MerkleOpening Sym)),
      ((qs.zip ops).map fun (_, o) => o.path.length + 1).sum ≤ bcsOpeningsMerkleQueries ops from
    this _ _
  intro qs
  induction qs with
  | nil => exact fun _ => Nat.zero_le _
  | cons _ _ ih => exact fun | [] => le_rfl | _ :: _ => Nat.add_le_add_left (ih _) _

/-- If `iop.queries x chals` makes at most `q_iop` oracle queries for every `chals` and every
authentication path in `prf.openings` has length at most `L_path`, then
`bcsVerifyROM iop encSym x prf` makes at most `q_iop * (L_path + 1)` Merkle hash queries. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) {q_iop L_path : ℕ}
    (hqs : ∀ chals, (iop.queries x chals).length ≤ q_iop)
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) (q_iop * (L_path + 1)) := by
  refine isCostBounded_bcsMTCost_bcsVerifyROM_of_le iop encSym x prf fun chals => ?_
  calc (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1).sum
      ≤ ((iop.queries x chals).zip prf.openings).length * (L_path + 1) := by
        simpa [List.length_map] using List.sum_le_length_nsmul
          (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1)
          (L_path + 1) fun _ hx => by
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            exact Nat.add_le_add_right (hops p.2 (List.of_mem_zip hp).2) 1
    _ ≤ q_iop * (L_path + 1) := by
        rw [List.length_zip]
        exact Nat.mul_le_mul_right _ ((Nat.min_le_left _ _).trans (hqs _))

end CostBounds

/-! #### Support invariants of `bcsMemoize`, `bcsChallengesProg`, and `bcsVerifyROM` -/

section SupportInvariants

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Any outcome `(chals, tr_FS')` in the support of `bcsChallengesProg x roots` under memoized
uniform challenges records a valid Fiat–Shamir chain for `x`, `List.ofFn roots`, and
`List.ofFn chals` in `tr_FS'`. -/
theorem validFSChain_of_mem_support_bcsChallengesProg
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (x : Stmt) (roots : Fin r → List Bool)
    {tr_FS tr_FS' : List (BCSFSQuery Stmt Chal × Chal)} {chals : Fin r → Chal}
    (hmem : (chals, tr_FS') ∈
      ((OracleComp.interpret (memoize (fun _ : BCSFSQuery Stmt Chal => PMF.uniformOfFintype Chal))
        (bcsChallengesProg x roots)).run tr_FS).support) :
    ValidFSChain tr_FS' x (List.ofFn roots) (List.ofFn chals) := by
  induction r generalizing tr_FS tr_FS' with
  | zero =>
    supp_cases hmem [bcsChallengesProg_zero, run_interpret_pure]
    exact ⟨by simp, fun _ hi => by simp at hi⟩
  | succ r ih =>
    supp_cases hmem [bcsChallengesProg_succ, run_interpret_bind, run_interpret_query,
      run_interpret_pure] with ⟨⟨prev, tr_FS₁⟩, hprev, ⟨c, tr_FS₂⟩, hc, rfl, rfl⟩
    obtain ⟨_, hsteps_prev⟩ := ih (Fin.init roots) hprev
    obtain ⟨hc_lk, -, hsub₂⟩ := RandomOracle.mem_support_memoize_lookup _ _ hc
    have hc_mem := List.mem_of_lookup_eq_some hc_lk
    have hroots : List.ofFn roots = List.ofFn (Fin.init roots) ++ [roots (Fin.last r)] :=
      List.ofFn_succ_last
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_ofFn] at hi
    by_cases hir : i < r
    · simpa only [hroots, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
        List.take_append_of_le_length (by simp [Nat.succ_le_of_lt hir] :
          i + 1 ≤ (List.ofFn (Fin.init roots)).length),
        List.take_append_of_le_length (by simp [hir.le] : i ≤ (List.ofFn prev).length),
        List.getElem_append_left (by simpa using hir : i < (List.ofFn prev).length)] using
          hsub₂ _ (hsteps_prev i (by simpa using hir))
    · obtain rfl : i = r := by omega
      rw [List.take_of_length_le (by simp)]
      simpa only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
        List.take_left' (by simp : (List.ofFn prev).length = i),
        List.getElem_append_right (by simp : (List.ofFn prev).length ≤ i),
        List.length_ofFn, Nat.sub_self, List.getElem_singleton] using hc_mem

/-- Core trace soundness/consistency lemma for `bcsVerifyROM`: when `bcsVerifyROM iop encSym x prf`
runs from any trace state `(tr_MT₁, tr_FS₁)` and returns `(true, (tr_MT₃, tr_FS₂))`, if
`TraceCollisionFree tr_MT₃` holds, then there exists a challenge vector `chals : Fin r → Chal` such
that `ValidFSChain tr_FS₂ x (List.ofFn prf.roots) (List.ofFn chals)` holds and `iopVerify` accepts
`bcsExtractOracles decSym defaultSym tr_MT₃ d prf.roots` at `chals`. -/
theorem exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (x : Stmt) (prf : BCSProof r Sym)
    {tr_MT₁ tr_MT₃ : List (List Bool × List Bool)}
    {tr_FS₁ tr_FS₂ : List (BCSFSQuery Stmt Chal × Chal)}
    (hmem : (true, (tr_MT₃, tr_FS₂)) ∈
      ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run
        (tr_MT₁, tr_FS₁)).support)
    (hfree : TraceCollisionFree tr_MT₃) :
    ∃ chals : Fin r → Chal,
      ValidFSChain tr_FS₂ x (List.ofFn prf.roots) (List.ofFn chals) ∧
      iopVerify iop x chals (bcsExtractOracles decSym defaultSym tr_MT₃ d prf.roots) = true := by
  supp_cases hmem [bcsVerifyROM, run_interpret_bind,
    RandomOracle.run_interpret_memoizeSum_liftRight] with
    ⟨_, ⟨⟨chals', tr_FS₂'⟩, hch_mem, rfl⟩, hMT_call⟩
  supp_cases hMT_call [RandomOracle.run_interpret_memoizeSum_liftLeft] with
    ⟨⟨_, tr_MT₃'⟩, hmt_mem, rfl, rfl, rfl⟩
  refine ⟨chals', validFSChain_of_mem_support_bcsChallengesProg x prf.roots hch_mem, ?_⟩
  let dChal : Chal := Classical.choice ‹Nonempty Chal›
  let hFS : Stmt → List (List Bool) → Chal :=
    fun _ rts => if h : rts.length - 1 < r then chals' ⟨rts.length - 1, h⟩ else dChal
  have hchals_eq : chals' = bcsChallenge hFS x prf.roots :=
    funext fun j => by simp [bcsChallenge, hFS, rootPrefix, j.isLt]
  let h : List Bool → List Bool := fun q => (tr_MT₃'.lookup q).getD []
  have hh : ∀ k v, tr_MT₃'.lookup k = some v → h k = v := fun k v hv => by simp [h, hv]
  have heval_MT := (RandomOracle.mem_support_run_memoize_lookup _ _ hmt_mem).2.2.1 h hh
  by_cases hlen : prf.openings.length = (iop.queries x chals').length
  · simp only [bcsVerifyOpeningsProg, hlen, ↓reduceIte] at hmt_mem
    supp_cases hmt_mem [run_interpret_bind, run_interpret_pure] with
      ⟨⟨checks, _⟩, hchecks, hok, rfl⟩
    have hchecks_all : checks.all id = true := (Bool.and_eq_true_iff.mp hok.symm).1
    have hpaths := pathQueriedInTrace_of_mem_support_mapM_merkleVerifyProg hchecks hchecks_all d
      (fun p => prf.roots p.1.1) (fun p => p.1.2.val) (fun p => encSym p.2.leaf) (fun p => p.2.path)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl) hh
    rw [hchals_eq]
    exact iopVerify_bcsExtractOracles_of_bcsVerify (H := fun _ => h) (k := []) hdec defaultSym hfree
      (fun j idx val path hq => hpaths ((j, idx), ⟨val, path⟩) (hchals_eq ▸ hq))
      (by simpa only [bcsVerify, evalPure_bcsVerifyOpeningsProg, hchals_eq] using heval_MT.symm)
  · simp only [bcsVerifyOpeningsProg, hlen, ↓reduceIte] at hmt_mem
    supp_cases hmt_mem [run_interpret_pure]

end SupportInvariants

/-! #### Two-channel ROM soundness and knowledge-soundness experiments -/

section ROMGames

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

open Classical in
/-- The BCS ROM soundness execution as an `OracleComp (BCSROMSpec Stmt Chal)` program: run the
cheating prover `P` to obtain `(x, prf)`, run `bcsVerifyROM iop encSym x prf`, and return `true`
when `x ∉ lang` and the verifier accepts. -/
@[expose] noncomputable def bcsSoundnessProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let (x, prf) ← P
  let ok ← bcsVerifyROM iop encSym x prf
  return decide (x ∉ lang) && ok

/-- If `P` makes at most `t_MT` Merkle hash queries and `bcsVerifyROM iop encSym x prf` makes at
most `q_V` Merkle hash queries for every `(x, prf) ∈ P.support`, then `bcsSoundnessProg` makes at
most `t_MT + q_V` Merkle hash queries. -/
theorem isCostBounded_bcsMTCost_bcsSoundnessProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) (t_MT + q_V) := by
  open Classical in
  exact hMT.bind_on_support fun (x, prf) hmem => (hV x prf hmem).bind fun ok => .pure _ 0

/-- The BCS ROM soundness experiment with `σ`-bit Merkle digests: runs `bcsSoundnessProg` against
the shared lazy random oracle `RandomOracle.answer (bcsOracleDist Stmt Chal σ)` from an empty cache.
-/
@[expose] noncomputable def bcsSoundnessGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (bcsSoundnessProg iop encSym lang P) (fun _ => none)).map Prod.fst

theorem bcsSoundnessGame_eq_run_bcsMemoize [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) :
    bcsSoundnessGame iop encSym lang P σ =
      ((OracleComp.interpret (bcsMemoize σ) (bcsSoundnessProg iop encSym lang P)).run ([], [])).map
        Prod.fst := by
  rw [bcsSoundnessGame, show bcsOracleDist Stmt Chal σ =
      sumHandler (spec₁ := MerkleHashSpec) (spec₂ := BCSFSSpec Stmt Chal)
        (fun _ => BitString.uniformList σ) (fun _ => PMF.uniformOfFintype Chal) from
    funext fun | .inl _ => rfl | .inr _ => rfl]
  exact (RandomOracle.map_fst_run_interpret_memoizeSum_nil _ _ _).symm

/-- Combined prover-and-verifier execution in the two-channel BCS random-oracle model: runs `P` to
obtain `(x, prf)` and then runs `bcsVerifyROM iop encSym x prf`, returning `((x, prf), ok)`. -/
@[expose] def bcsExecROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) ((Stmt × BCSProof r Sym) × Bool) := do
  let (x, prf) ← P
  let ok ← bcsVerifyROM iop encSym x prf
  return ((x, prf), ok)

theorem isCostBounded_bcsFSCost_bcsExecROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    IsCostBounded bcsFSCost (bcsExecROM iop encSym P) (t_FS + r) := by
  unfold bcsExecROM
  exact hFS.bind fun (x, prf) =>
    (isCostBounded_bcsFSCost_bcsVerifyROM iop encSym x prf).bind fun ok =>
      IsCostBounded.pure ((x, prf), ok) 0

theorem isCostBounded_bcsMTCost_bcsExecROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    IsCostBounded bcsMTCost (bcsExecROM iop encSym P) (t_MT + q_V) := by
  unfold bcsExecROM
  exact hMT.bind_on_support fun (x, prf) hmem =>
    (hV x prf hmem).bind fun ok =>
      IsCostBounded.pure ((x, prf), ok) 0

open Classical in
/-- **Straight-line BCS ROM knowledge soundness experiment** (`bcsKnowledgeSoundnessGame`), run
once in the memoized two-channel ROM `bcsMemoize σ` from the empty traces `([], [])`:
1. the cheating prover `P` outputs `(x, prf)`;
2. the Merkle trace `tr_P` recorded so far (the prover's own queries) gives the candidate witness
   `w := bcsExtractWitness iopExtract decSym defaultSym tr_P x prf.roots`, straight-line from
   `tr_P` alone, before the verifier runs and with zero rewinding;
3. `bcsVerifyROM iop encSym x prf` continues in the same oracle to obtain `ok`;
4. the game outputs `true` iff `ok = true` and `¬ rel x w`. -/
@[expose] noncomputable def bcsKnowledgeSoundnessGame [BEq Stmt] [BEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (rel : Stmt → Wit → Prop) (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  StateT.run' (s := (([], []) : BCSTraceState Stmt Chal)) do
    let (x, prf) ← OracleComp.interpret (bcsMemoize σ) P
    let (tr_P, _) ← get
    let w := bcsExtractWitness iopExtract decSym defaultSym tr_P x prf.roots
    let ok ← OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)
    return ok && decide (¬ rel x w)

end ROMGames

end Cslib.Crypto.Protocols.BCS
