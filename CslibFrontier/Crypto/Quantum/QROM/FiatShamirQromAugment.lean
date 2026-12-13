/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.SeqAugment

/-!
# Message-Carrying Public-Coin IPs and Coherent Fiat–Shamir Verifier Augmentation

This module defines message-carrying `r`-round public-coin interactive proofs (`PublicCoinIP`),
round-by-round soundness (`IPRoundByRoundSoundness`, following [CanettiCHLRRW2019]),
transcript-chained Fiat–Shamir verification (`ipFSVerify`), and the coherent `r`-query verifier
augmentation `ipFsAugment` for a single-channel quantum random-oracle algorithm
(`QuantumOracleAlg ι_FS Chal W`), instantiating the generic `seqQueryAugment` construction from
`CslibFrontier.Crypto.Quantum.QROM.SeqAugment` ([CMS2019]).

**Model scope:** `ipFsAugment` acts on sequential unitary single-query oracle algorithms
(`QuantumOracleAlg`: fixed query count, table-independent linear isometries, single final
measurement, no intermediate measurements, parallel queries, or quantum advice).

## Main definitions

* `Cslib.Crypto.QROM.PublicCoinIP`: `r`-round message-carrying public-coin interactive proof.
* `Cslib.Crypto.QROM.IPRoundByRoundSoundness`: round-by-round soundness over `List (Msg × Chal)`.
* `Cslib.Crypto.QROM.IPFSQuery`, `Cslib.Crypto.QROM.msgPrefix`, `Cslib.Crypto.QROM.prevChals`,
  `Cslib.Crypto.QROM.ipFSChallenges`, `Cslib.Crypto.QROM.ipFSChallenge`,
  `Cslib.Crypto.QROM.ipFSVerify`: transcript-chained Fiat–Shamir challenge derivation and verifier.
* `Cslib.Crypto.QROM.ipFsQuerySlot`, `Cslib.Crypto.QROM.ipFsAugment`: coherent `r`-query verifier
  augmentation specializing `SeqAugment`.

## Main results

* `Cslib.Crypto.QROM.ipFSChallenge_eq`: one-round recurrence for chained Fiat–Shamir challenges.
* `Cslib.Crypto.QROM.norm_ipFsAugment_init`: `ipFsAugment` preserves `‖A.init‖`.
* `Cslib.Crypto.QROM.measureProb_ipFsAugment_run_eq`: Born-probability equivalence between `A.run`
  and `(ipFsAugment ... A).runAt` at `A.queries + r`.
* `Cslib.Crypto.QROM.ipFsAugment_run_support`: every non-zero output branch of `ipFsAugment`
  records the `r` true chained Fiat–Shamir oracle challenges.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: From Practice to Theory*][CanettiCHLRRW2019], STOC 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum

/-! ### Message-carrying public-coin IP, RBR soundness, and chained Fiat–Shamir -/

/-- An `r`-round message-carrying public-coin interactive proof with statement type `Stmt`,
per-round prover message type `Msg`, and verifier challenge type `Chal`. -/
structure PublicCoinIP (r : ℕ) (Stmt Msg Chal : Type*) where
  /-- Verifier decision on the statement, `r` prover messages, and `r` public-coin challenges. -/
  decide : Stmt → (Fin r → Msg) → (Fin r → Chal) → Bool

/-- Round-by-round soundness for a message-carrying `PublicCoinIP` with respect to language `lang`,
doomed-prefix predicate `doomed`, and per-round non-escape predicate `goodStep`. -/
structure IPRoundByRoundSoundness {r : ℕ} {Stmt Msg Chal : Type*}
    (ip : PublicCoinIP r Stmt Msg Chal) (lang : Set Stmt)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) : Prop where
  /-- Every false statement starts with a doomed empty transcript prefix. -/
  init_doomed : ∀ x, x ∉ lang → doomed x []
  /-- A good challenge preserves doomedness when extending any proper transcript prefix. -/
  step_doomed : ∀ x pref m c, pref.length < r → doomed x pref → goodStep x pref m c →
    doomed x (pref ++ [(m, c)])
  /-- The verifier rejects every full `r`-round transcript that remains doomed. -/
  reject_of_doomed : ∀ x (msgs : Fin r → Msg) (chals : Fin r → Chal),
    doomed x (List.ofFn fun j => (msgs j, chals j)) → ip.decide x msgs chals = false

/-- Transcript-chained Fiat–Shamir query `(statement, messages so far, prior challenges)`. -/
abbrev IPFSQuery (Stmt Msg Chal : Type*) := Stmt × List Msg × List Chal

section ChainedFS

variable {r : ℕ} {Stmt Msg Chal : Type*}

/-- Prover message prefix `[msgs 0, ..., msgs j]` through round `j` (inclusive). -/
@[expose] def msgPrefix (msgs : Fin r → Msg) (j : Fin r) : List Msg :=
  (List.ofFn msgs).take (j.val + 1)

/-- Prior challenge prefix `[chals 0, ..., chals (j - 1)]` strictly before round `j`. -/
@[expose] def prevChals (chals : Fin r → Chal) (j : Fin r) : List Chal :=
  (List.ofFn chals).take j.val

/-- Sequentially derive the transcript-chained Fiat–Shamir challenge list `[c₀, ..., c_{k-1}]`
for a message list `ms = [m₀, ..., m_{k-1}]` under oracle function `f`. -/
@[expose] def ipFSChallenges (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt) (ms : List Msg) :
    List Chal :=
  (ms.foldl (fun (accMs, accCs) m =>
    let ms' := accMs ++ [m]
    (ms', accCs ++ [f (x, ms', accCs)])) ([], [])).2

/-- Round-`j` transcript-chained Fiat–Shamir challenge, querying `f` on
`(x, [msgs 0, ..., msgs j], [c₀, ..., c_{j-1}])`. -/
@[expose] def ipFSChallenge (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) (j : Fin r) : Chal :=
  f (x, msgPrefix msgs j, ipFSChallenges f x (msgPrefix msgs j).dropLast)

/-- Non-interactive Fiat–Shamir verifier for `ip` under oracle function `f`. -/
@[expose] def ipFSVerify (ip : PublicCoinIP r Stmt Msg Chal) (f : IPFSQuery Stmt Msg Chal → Chal)
    (x : Stmt) (msgs : Fin r → Msg) : Bool :=
  ip.decide x msgs (ipFSChallenge f x msgs)

private theorem fst_foldl_ipFSChallenges (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (ms initMs : List Msg) (initCs : List Chal) :
    (ms.foldl (fun (accMs, accCs) m =>
      let ms' := accMs ++ [m]
      (ms', accCs ++ [f (x, ms', accCs)])) (initMs, initCs)).1 = initMs ++ ms := by
  induction ms generalizing initMs initCs with
  | nil => simp only [List.foldl_nil, List.append_nil]
  | cons m rest ih => simp only [List.foldl_cons, ih, List.append_assoc, List.singleton_append]

/-- `ipFSChallenges` maps the empty message list to the empty challenge list. -/
@[simp] theorem ipFSChallenges_nil (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt) :
    ipFSChallenges f x [] = [] := rfl

/-- Appending one prover message appends the next chained Fiat–Shamir challenge. -/
theorem ipFSChallenges_concat (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (ms : List Msg) (m : Msg) :
    ipFSChallenges f x (ms ++ [m]) =
      ipFSChallenges f x ms ++ [f (x, ms ++ [m], ipFSChallenges f x ms)] := by
  unfold ipFSChallenges
  rw [List.foldl_concat]
  have h1 := fst_foldl_ipFSChallenges f x ms [] []
  rw [List.nil_append] at h1
  exact congrArg (fun a => _ ++ [f (x, a ++ [m], _)]) h1

/-- `msgPrefix msgs j` decomposes as `(List.ofFn msgs).take j.val ++ [msgs j]`. -/
theorem msgPrefix_eq_take_append (msgs : Fin r → Msg) (j : Fin r) :
    msgPrefix msgs j = (List.ofFn msgs).take j.val ++ [msgs j] := by
  have hlt : j.val < (List.ofFn msgs).length := by simpa only [List.length_ofFn] using j.isLt
  simpa only [msgPrefix, List.getElem_ofFn] using List.take_succ_eq_append_getElem hlt

/-- `msgPrefix msgs j` has length `j.val + 1`. -/
@[simp] theorem length_msgPrefix (msgs : Fin r → Msg) (j : Fin r) :
    (msgPrefix msgs j).length = j.val + 1 := by
  simp only [msgPrefix, List.length_take, List.length_ofFn, Nat.min_eq_left j.isLt]

/-- Dropping the last message of `msgPrefix msgs j` yields `(List.ofFn msgs).take j.val`. -/
theorem dropLast_msgPrefix (msgs : Fin r → Msg) (j : Fin r) :
    (msgPrefix msgs j).dropLast = (List.ofFn msgs).take j.val := by
  rw [msgPrefix_eq_take_append, List.dropLast_concat]

/-- `prevChals chals j` has length `j.val`. -/
@[simp] theorem length_prevChals (chals : Fin r → Chal) (j : Fin r) :
    (prevChals chals j).length = j.val := by
  simp only [prevChals, List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt j.isLt)]

private theorem prevChals_congr {c₁ c₂ : Fin r → Chal} (j : Fin r)
    (heq : ∀ i : Fin r, i.val < j.val → c₁ i = c₂ i) : prevChals c₁ j = prevChals c₂ j := by
  refine List.ext_getElem (by simp only [length_prevChals]) fun k hk _ => ?_
  have hkj : k < j.val := by rwa [length_prevChals] at hk
  simp only [prevChals, List.getElem_take, List.getElem_ofFn]
  exact heq ⟨k, Nat.lt_trans hkj j.isLt⟩ hkj

private theorem ipFSChallenges_take_eq (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) : ∀ k ≤ r,
    ipFSChallenges f x ((List.ofFn msgs).take k) = (List.ofFn (ipFSChallenge f x msgs)).take k := by
  intro k hk
  induction k with
  | zero => simp only [List.take_zero, ipFSChallenges_nil]
  | succ k ih =>
    have hltM : k < (List.ofFn msgs).length := List.length_ofFn ▸ hk
    have hltC : k < (List.ofFn (ipFSChallenge f x msgs)).length := List.length_ofFn ▸ hk
    rw [List.take_succ_eq_append_getElem hltM, List.take_succ_eq_append_getElem hltC,
      ipFSChallenges_concat, List.getElem_ofFn, List.getElem_ofFn]
    have hch : ipFSChallenge f x msgs ⟨k, hk⟩ =
        f (x, (List.ofFn msgs).take k ++ [msgs ⟨k, hk⟩],
          ipFSChallenges f x ((List.ofFn msgs).take k)) := by
      rw [ipFSChallenge, dropLast_msgPrefix, msgPrefix_eq_take_append]
    rw [hch, ih (Nat.le_of_lt hk)]

/-- One-round recurrence for `ipFSChallenge`: round `j` queries `f` on
`(x, msgPrefix msgs j, prevChals (ipFSChallenge f x msgs) j)`. -/
theorem ipFSChallenge_eq (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) (j : Fin r) :
    ipFSChallenge f x msgs j =
      f (x, msgPrefix msgs j, prevChals (ipFSChallenge f x msgs) j) := by
  rw [ipFSChallenge, dropLast_msgPrefix,
    ipFSChallenges_take_eq f x msgs j.val (Nat.le_of_lt j.isLt), prevChals]

end ChainedFS

/-! ### Single-channel coherent `r`-query Fiat–Shamir verifier augmentation -/

section Augment

variable {r : ℕ} {Stmt Msg Chal ι_FS W : Type*}

/-- Round-`j` Fiat–Shamir oracle slot derived from adversary output `a` and challenges `chals`. -/
@[expose] def ipFsQuerySlot (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (a : ι_FS × Chal × W) (chals : Fin r → Chal)
    (j : Fin r) : ι_FS :=
  fsEnc (stmt a, msgPrefix (msgs a) j, prevChals chals j)

private theorem seqTrueAccAux_ipFsQuerySlot [Zero Chal] (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (H : ι_FS → Chal) (a : ι_FS × Chal × W) :
    seqTrueAccAux (ipFsQuerySlot stmt msgs fsEnc) H a r =
      ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a) :=
  seqTrueAccAux_eq_of_rec (ipFsQuerySlot stmt msgs fsEnc) H a
    (ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a))
    (fun j _ _ h => by
      unfold ipFsQuerySlot
      rw [prevChals_congr j h])
    (fun j => ipFSChallenge_eq (H ∘ fsEnc) (stmt a) (msgs a) j)

variable [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [Fintype W]
  (x₀ : ι_FS) (w₀ : W) (stmt : ι_FS × Chal × W → Stmt)
  (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)

/-- Coherent `r`-query Fiat–Shamir verifier augmentation of a single-channel quantum adversary
`A`: runs `A`, saves its output register, and sequentially queries the `r` chained Fiat–Shamir
challenges into a fresh `Fin r → Chal` accumulator (`A.queries + r` total queries). -/
noncomputable def ipFsAugment [Zero Chal] (A : QuantumOracleAlg ι_FS Chal W) :
    QuantumOracleAlg ι_FS Chal (SeqAugWork r ι_FS Chal W) :=
  seqQueryAugment x₀ w₀ (ipFsQuerySlot stmt msgs fsEnc) A A.queries

/-- `ipFsAugment` makes `A.queries + r` oracle queries. -/
@[simp] theorem ipFsAugment_queries [Zero Chal] (A : QuantumOracleAlg ι_FS Chal W) :
    (ipFsAugment x₀ w₀ stmt msgs fsEnc A).queries = A.queries + r :=
  seqQueryAugment_queries x₀ w₀ (ipFsQuerySlot stmt msgs fsEnc) A A.queries

/-- `ipFsAugment` preserves the norm of `A.init`. -/
theorem norm_ipFsAugment_init [Zero Chal] (A : QuantumOracleAlg ι_FS Chal W) :
    ‖(ipFsAugment x₀ w₀ stmt msgs fsEnc A).init‖ = ‖A.init‖ :=
  norm_seqQueryAugment_init x₀ w₀ (ipFsQuerySlot stmt msgs fsEnc) A A.queries

/-- Born probability of a predicate on `(seqAugOrig, seqAugAcc)` after running `ipFsAugment`
for `A.queries + r` queries equals the corresponding Born probability on `A.run` with the true
chained Fiat–Shamir challenges. -/
theorem measureProb_ipFsAugment_run_eq [AddGroup Chal] (A : QuantumOracleAlg ι_FS Chal W)
    (H : ι_FS → Chal) (P : (ι_FS × Chal × W) → (Fin r → Chal) → Prop)
    [DecidablePred fun e : SeqAugReg r ι_FS Chal W => P (seqAugOrig e) (seqAugAcc e)]
    [DecidablePred fun a : ι_FS × Chal × W => P a (ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a))] :
    measureProb ((ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + r))
        (univ.filter fun e => P (seqAugOrig e) (seqAugAcc e)) =
      measureProb (A.run addStep H)
        (univ.filter fun a => P a (ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a))) := by
  classical
  refine (measureProb_seqQueryAugment_runAt_eq x₀ w₀ (ipFsQuerySlot stmt msgs fsEnc)
    A A.queries H P).trans (congrArg (measureProb _) ?_)
  ext a
  simp only [mem_filter, mem_univ, true_and, seqTrueAccAux_ipFsQuerySlot]

/-- Every non-zero output branch of `ipFsAugment` records the `r` true chained Fiat–Shamir oracle
answers on its `ipFsQuerySlot` slots. -/
theorem ipFsAugment_run_support [AddGroup Chal] (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal)
    {e : SeqAugReg r ι_FS Chal W}
    (hnz : ((ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + r)).ofLp e ≠ 0)
    (j : Fin r) :
    H (ipFsQuerySlot stmt msgs fsEnc (seqAugOrig e) (seqAugAcc e) j) = seqAugAcc e j := by
  have hacc : seqAugAcc e = ipFSChallenge (H ∘ fsEnc) (stmt (seqAugOrig e))
      (msgs (seqAugOrig e)) :=
    (seqQueryAugment_runAt_support x₀ w₀ (ipFsQuerySlot stmt msgs fsEnc) A A.queries H hnz).trans
      (seqTrueAccAux_ipFsQuerySlot stmt msgs fsEnc H (seqAugOrig e))
  rw [hacc]
  exact (ipFSChallenge_eq (H ∘ fsEnc) (stmt (seqAugOrig e)) (msgs (seqAugOrig e)) j).symm

end Augment

end Cslib.Crypto.QROM
