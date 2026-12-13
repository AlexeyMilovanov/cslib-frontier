/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked clients for the word-level FROST threshold Schnorr scheme

Private test client exercising `CslibFrontier.Crypto.Computational.FROST.Scheme` over the
order-`11` Schnorr subgroup modulo `23` (`(23, 11, 2)`):

* Wire decoder polynomial-time composition (`decFROSTSignReq`, `decFROSTCommitWord`).
* Executable `decide` and `ZMod 11` checks on Lagrange reconstruction
  (`Polynomial.evalCoeffListMod`, `frostLagrangeWeight`, `shamirNodes_nodup_zmod`), quorum checks
  (`frostQuorumValid`), commitment map lookup (`frostLookupCommit`), and corrupted round-1
  group-membership validation (`frostCorruptCommitsValid`), including rejection of non-subgroup
  elements.
* Negative invalid-share rejection (`frostVerifyShareWord`, `frostCommitPair`).
* Cross-module oracle-PPT instantiation (`isOraclePPTOn_frostSignSession`) and `@[fun_prop]`
  composition checks (`frostBindPayload`, `frostSessionCommitsB`, `frostSessionReplies`,
  `frostCorruptCommitsValid`) on `schnorrDecodableGroups`, plus a concrete non-vacuous
  `frost_honest_completeness` theorem on `(23, 11, 2)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FROSTScheme

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.FROST Turing.MultiTapeTM Probability

/-! ### Wire codecs -/

example :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
        (decFROSTSignReq.decode p.1, decFROSTCommitWord.decode p.2))
      (encProd encBits encBits) (encProd encFROSTSignReq encFROSTCommitWord) := by
  have h1 := decFROSTSignReq.computableInPolyTime
  have h2 := decFROSTCommitWord.computableInPolyTime
  polytime

/-! ### Executable checks on Shamir evaluation, quorum validation, and `SchnorrGroup.isElem` -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

example :
    ((frostLagrangeWeight 11 [0, 2] 0 * Polynomial.evalCoeffListMod 11 1 [5, 3] +
      frostLagrangeWeight 11 [0, 2] 2 * Polynomial.evalCoeffListMod 11 3 [5, 3] : ℕ) :
        ZMod 11) = 5 := by
  have hnodes : (([0, 2].map (· + 1)).map (Nat.cast : ℕ → ZMod 11)).Nodup :=
    shamirNodes_nodup_zmod (q := 11) (by decide)
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  have hdeg : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).degree <
      ([0, 2].map (· + 1)).length := by
    have hnat : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_ofCoeffList_le ([5, 3].map (Nat.cast : ℕ → ZMod 11))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by simpa using hnat))
  have : Fact (11 : ℕ).Prime := ⟨by norm_num⟩
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := 11) hnodes hdeg 0
  simp only [Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    frostLagrangeWeight, Nat.cast_add, Nat.cast_mul, Nat.reduceAdd] at heval ⊢
  rw [Polynomial.natCast_evalCoeffListMod, Polynomial.natCast_evalCoeffListMod]
  simp only [List.map_cons, List.map_nil]
  rw [← heval, Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
  simp

example : frostQuorumValid 3 2 [0, 2] = true := by decide
example : frostQuorumValid 3 2 [0, 1, 2] = true := by decide
example : frostQuorumValid 3 2 [1, 1] = false := by decide
example : frostQuorumValid 3 2 [0, 3] = false := by decide
example : frostQuorumValid 3 2 [0] = false := by decide
example : frostQuorumValid 3 2 [] = false := by decide

example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 1 = ⟨[true], [false]⟩ := by decide
example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 0 = ⟨[], []⟩ := by decide

-- Order-11 subgroup mod 23: `2` and `4` lie in the subgroup; `5` (unit order 22) and `[]` fail.
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (4 : ℕ).bits⟩)] = true := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (5 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨[], (2 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1] [] = false := by
  decide

/-! ### Word-algebraic bridges and negative share rejection -/

private theorem wrong_partial_rejected (F : PrimeOrderGroupFamily) (d : F.Desc)
    (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (F.order d)) • F.generator d
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1
    F.frostVerifyShareWord d (F.frostCommitPair d dN eN) rho lam c
      (F.encode d vk) badZ.val.bits = false := by
  intro vk badZ
  rw [frostCommitPair_encode, Bool.eq_false_iff]
  intro h
  have hvs := (F.frostVerifyShareWord_encode_iff d
    (commitNonces (F.generator d) (⟨dN, eN⟩ : NoncePair (F.order d))) rho lam c vk badZ).mp h
  have hhon := verifyShare_partialSign (F.generator d)
    (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c
  have heq : badZ • F.generator d =
      partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d :=
    hvs.trans hhon.symm
  have hbad : badZ = partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1 := rfl
  rw [hbad, add_smul, one_smul] at heq
  set lhs := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d
  have hzero : F.generator d = 0 := calc
    F.generator d = -lhs + (lhs + F.generator d) := (neg_add_cancel_left _ _).symm
    _ = -lhs + lhs := by rw [heq]
    _ = 0 := neg_add_cancel _
  exact (F.generator_ne_zero d) hzero

example (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (schnorrGroups.order d23)) rho lam share c + 1
    schnorrGroups.frostVerifyShareWord d23
      (schnorrGroups.frostCommitPair d23 dN eN) rho lam c
      (schnorrGroups.encode d23 vk) badZ.val.bits = false :=
  wrong_partial_rejected schnorrGroups d23 dN eN rho lam share c

/-! ### Efficiency certificates (`@[fun_prop]`, `IsOraclePPTOn`) and completeness -/

example {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → schnorrGroups.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      schnorrGroups.frostSignSession schnorrDecodableGroups.isElem (n a) (d a)
        (parties a) (threshold a) (width a) (pk a) (corrupt a) (shares a) (reqWord a)) :=
  schnorrGroups.isOraclePPTOn_frostSignSession
    schnorrDecodableGroups.computableInPolyTime_isElem schnorrDecodableGroups.isElem_eq_true_iff
    hn hd hp ht hw hpk hcorr hsh hreq

example {α : Type} {enc : α ↪ List Bool}
    {d : α → schnorrGroups.Desc} {parties threshold : α → ℕ}
    {quorum corrupt shares : α → List ℕ}
    {pk msg : α → List Bool} {cc : α → List (ℕ × FROSTCommitWord)}
    {hn : α → List (ℕ × ℕ × ℕ)} {rhoNats : α → List ℕ} {cNat dN eN : α → ℕ}
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits)
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool ∧
    ComputableInPolyTime (fun a => frostLagrangeWeight (schnorrGroups.order (d a)) (quorum a) 0)
      enc encNat ∧
    ComputableInPolyTime (fun a => schnorrGroups.frostCommitPair (d a) (dN a) (eN a))
      enc encFROSTCommitWord ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostBindPayload (d a) (pk a) 0 (msg a) (cc a)) enc encBits ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostSessionReplies (d a) (quorum a) (corrupt a) (shares a)
          (schnorrGroups.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
          (hn a) (rhoNats a) (cNat a)) enc (encList encFROSTShareReply) ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostCorruptCommitsValid schnorrDecodableGroups.isElem (d a) (corrupt a)
          (quorum a) (cc a)) enc encBool := by
  have helem := schnorrDecodableGroups.computableInPolyTime_isElem
  refine ⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime⟩

private theorem d23_honest_completeness_nonvacuous (n width : ℕ) (msg : List Bool)
    (store : List (List Bool × BitString width)) :
    ∃ (pk : List Bool) (vks : List (List Bool)) (shares : List ℕ)
      (replies : List FROSTShareReply) (rhoBits : List (BitString width))
      (R : schnorrGroups.Carrier d23) (c : BitString width)
      (store' : List (List Bool × BitString width)),
      (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support ∧
      replies.map FROSTShareReply.party = [0, 2] ∧
      rhoBits.length = replies.length ∧
      (∀ p ∈ replies.zip rhoBits,
        store'.lookup
            (schnorrGroups.frostBindPayload d23 pk p.1.party msg
              (replies.map fun r => (r.party, r.commit))) = some p.2 ∧
          schnorrGroups.frostVerifyShareWord d23 p.1.commit (ofBits (List.ofFn p.2))
            (frostLagrangeWeight (schnorrGroups.order d23) [0, 2] p.1.party)
            (ofBits (List.ofFn c)) (vks.getD p.1.party []) p.1.response = true) ∧
      schnorrGroups.encode d23 R = schnorrGroups.frostGroupCommitWord
        schnorrDecodableGroups.isElem d23
        ((replies.zip rhoBits).map fun p => (p.1.commit, ofBits (List.ofFn p.2))) ∧
      store'.lookup (schnorrGroups.frostSigPayload d23 (schnorrGroups.encode d23 R) pk msg) =
        some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨⟨pk, vks, shares⟩, hkey⟩ :=
    (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support_nonempty
  obtain ⟨⟨repliesWord, store'⟩, hsig⟩ :=
    (ProbOracleComp.runWith (frostLazyROM width)
      (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
        pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support_nonempty
  obtain ⟨replies, rhoBits, R, c, -, hparties, hrhoLen, hbindVer, hRword, hlook, hver⟩ :=
    schnorrGroups.frost_honest_completeness schnorrDecodableGroups.isElem_eq_true_iff
      n d23 3 2 width (by decide : 3 < schnorrGroups.order d23)
      hkey (by decide : frostQuorumValid 3 2 [0, 2] = true) msg hsig
  exact ⟨pk, vks, shares, replies, rhoBits, R, c, store', hkey, hparties, hrhoLen, hbindVer,
    hRword, hlook, hver⟩

end CslibFrontierTests.Crypto.FROSTScheme
