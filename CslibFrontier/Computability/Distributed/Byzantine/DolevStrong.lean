/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Model
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Invariants
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dolev–Strong authenticated synchronous broadcast

In the unauthenticated synchronous model (`Cslib.Distributed.Byzantine.Protocol`), Byzantine
agreement requires `n > 3t` processes (`NodeBound`). With unforgeable digital signatures, the
`(t + 1)`-round protocol of [Dolev and Strong][DolevStrong1983] (§4, Theorem 3, pp. 662–663) solves
single-sender Byzantine broadcast against up to `t` Byzantine faults for **every** finite process
set `P` and **every** `t`—even when `t ≥ n - 1`—while each correct process sends at most two signed
chains along each outgoing edge across the entire execution.

This umbrella module re-exports
`CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Model` and
`CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Invariants`, and proves validity,
agreement (`dolevStrong_solvesAuthenticatedBroadcast`), and the quadratic chain-transmission bounds
(`dolevStrong_sum_toRelay_length_eq`, `dolevStrong_sum_send_length_le_two`,
`dolevStrong_correctMessagesSent_le`).

### Correctness and communication complexity

* **Validity (`dealer ∉ F`):** every accepted chain has `getLast? = some dealer`, so unforgeability
  rules out any `w ≠ input`, while `⟨input, [dealer]⟩` reaches every `i ≠ dealer` in round `1`; all
  correct processes end with `extracted = [input]` and decide `input`.
* **Agreement (`F.card ≤ t`):** if a correct process `p` queues a chain `c` in round `r ≤ t`, every
  correct `q` either already lies in `c.signers` (hence already extracted `c.value` by provenance)
  or lies outside `c.signers` and receives `c` directly from `p`, forcing `q` either to extract
  `c.value` or to fill `extracted` to length `2`. If `p` extracts `v` in the final round `t + 1`,
  the accepted chain has `t + 1 > F.card` distinct signers, so some correct signer `k ∉ F` already
  queued a chain for `v` at a round `≤ t`, again forcing `q` to hold `v` or have
  `extracted.length = 2`. Thus `decideExtracted` agrees across all correct processes.
* **Polynomial communication (`dolevStrong_sum_send_length_le_two`,
  `dolevStrong_correctMessagesSent_le`):** each process queues at most `2` chains across the entire
  execution (`dolevStrong_sum_toRelay_length_eq`), never sends to itself, and sends at most `2`
  chains to each other process, giving at most `2 * (n - F.card) * (n - 1)` point-to-point chains in
  total.

## Main definitions

* `Cslib.Distributed.Byzantine.SignedChain`: value paired with a signer list.
* `Cslib.Distributed.Byzantine.AuthProtocol`: synchronous signed-message broadcast protocol.
* `Cslib.Distributed.Byzantine.AuthProtocol.selectMsg`,
  `Cslib.Distributed.Byzantine.AuthProtocol.WellSigned`,
  `Cslib.Distributed.Byzantine.AuthProtocol.Unforgeable`: delivery selector and signature
  discipline.
* `Cslib.Distributed.Byzantine.AuthProtocol.SolvesAuthenticatedBroadcast`: validity, agreement, and
  well-signedness against at most `t` faults after `R` rounds.
* `Cslib.Distributed.Byzantine.AuthProtocol.correctMessagesSent`: total point-to-point signed chains
  emitted by correct processes over `R` rounds.
* `Cslib.Distributed.Byzantine.DolevStrongState`, `Cslib.Distributed.Byzantine.decideExtracted`,
  `Cslib.Distributed.Byzantine.dolevStrongEligible`,
  `Cslib.Distributed.Byzantine.dolevStrongStepOnce`, `Cslib.Distributed.Byzantine.dolevStrongRound`,
  `Cslib.Distributed.Byzantine.dolevStrong`: the `(t + 1)`-round Dolev–Strong broadcast protocol.

## Main results

* `Cslib.Distributed.Byzantine.AuthProtocol.Unforgeable.exists_send_of_mem_signers`: any received
  chain carrying a correct process's signature traces back to an authentic emission by that process.
* `Cslib.Distributed.Byzantine.dolevStrong_send_chain_props`: every chain emitted by `dolevStrong`
  at step `r` is rooted at `dealer`, has `Nodup` signers excluding the recipient, and has exact
  length `r + 1 ≤ t + 1`.
* `Cslib.Distributed.Byzantine.dolevStrong_solvesAuthenticatedBroadcast`: `dolevStrong` solves
  authenticated broadcast against `t` faults in any `R ≥ t + 1` rounds for arbitrary `P`.
* `Cslib.Distributed.Byzantine.dolevStrong_sum_toRelay_length_eq`: across `t + 1` rounds, each
  process queues `((state t i).extracted).length` chains in total.
* `Cslib.Distributed.Byzantine.dolevStrong_sum_send_length_le_two`: every process emits at most `2`
  signed chains per recipient across any number of rounds.
* `Cslib.Distributed.Byzantine.dolevStrong_correctMessagesSent_le`: correct processes emit at most
  `2 * (Fintype.card P - F.card) * (Fintype.card P - 1)` point-to-point signed chains in total.

## References

* [D. Dolev, H. R. Strong, *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

section DolevStrongProofs

variable {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
  (dealer : P) (v₀ : V) (t : ℕ)

/-- Relay lemma: whenever a correct process `j ∉ F` queues a chain `c` in `toRelay` at step
`r ≤ t`, every correct process `q ∉ F` ends round `t + 1` either having extracted `c.value` or with
`extracted` at its cap of length `2`. -/
private theorem toRelay_reaches_all {F : Finset P} {adv : ℕ → P → P → List (SignedChain P V)}
    {input : V} (hunf : (dolevStrong P V dealer v₀ t).Unforgeable F input adv)
    {r : ℕ} (hr : r ≤ t) {j : P} (hj : j ∉ F) {c : SignedChain P V}
    (hc : c ∈ ((dolevStrong P V dealer v₀ t).state F adv input r j).toRelay)
    {q : P} (hq : q ∉ F) :
    c.value ∈ ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) q).extracted ∨
      ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) q).extracted.length = 2 := by
  obtain ⟨hd, -, hnd, hlen, hv_j, hprev⟩ := dolevStrong_toRelay_props dealer v₀ t F adv input hc
  by_cases hqc : q ∈ c.signers
  · by_cases hqj : q = j
    · subst hqj
      exact Or.inl (dolevStrong_extracted_mono dealer v₀ t F adv input q (by omega) hv_j)
    · obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hq₀⟩ := hprev q hqc hqj
      obtain ⟨r', -, dst', c', hc', hval', -⟩ :=
        hunf.exists_send_of_mem_signers (dolevStrong_wellSigned dealer v₀ t) r₁ src j c₀ hc₀
          q hq₀ hq
      obtain ⟨hr't, hc'_rel, -⟩ := (dolevStrong_mem_toRelay_of_send dealer v₀ t).mp hc'
      obtain ⟨-, -, -, -, hv', -⟩ := dolevStrong_toRelay_props dealer v₀ t F adv input hc'_rel
      rw [← hval₀, ← hval']
      exact Or.inl (dolevStrong_extracted_mono dealer v₀ t F adv input q (by omega) hv')
  · have hcq : c ∈ (dolevStrong P V dealer v₀ t).receivedAt F adv input r j q := by
      simp only [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hj, ↓reduceIte, dolevStrong, hr,
        List.mem_filter]
      exact ⟨hc, decide_eq_true hqc⟩
    obtain ⟨hlen_r, -⟩ := dolevStrong_state_extracted_props dealer v₀ t F adv input r q
    have hstep := dolevStrongRound_accept_or_full dealer t
      (m := fun src => (dolevStrong P V dealer v₀ t).receivedAt F adv input r src q)
      hlen_r (src := j) hcq hd hqc hnd hlen
    rw [← dolevStrong_state_succ_of_le dealer v₀ t F adv input hr q] at hstep
    rcases hstep with hv | hfull
    · exact Or.inl (dolevStrong_extracted_mono dealer v₀ t F adv input q (by omega) hv)
    · refine Or.inr (le_antisymm
        (dolevStrong_state_extracted_props dealer v₀ t F adv input (t + 1) q).1 ?_)
      have hle := (dolevStrong_state_extracted_props dealer v₀ t F adv input (r + 1) q).2.1
        |>.length_le_of_subset
        (fun x hx => dolevStrong_extracted_mono dealer v₀ t F adv input q
          (r₁ := r + 1) (r₂ := t + 1) (by omega) hx)
      omega

private theorem exists_first_extraction {F : Finset P}
    {adv : ℕ → P → P → List (SignedChain P V)} {input : V} {p : P} (hpd : p ≠ dealer)
    {v : V} (hv : v ∈ ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) p).extracted) :
    ∃ r ≤ t, ∃ src : P, ∃ c₀ ∈ (dolevStrong P V dealer v₀ t).receivedAt F adv input r src p,
      c₀.value = v ∧ c₀.signers.getLast? = some dealer ∧ c₀.signers.Nodup ∧
      c₀.signers.length = r + 1 ∧
      (r < t → ⟨c₀.value, p :: c₀.signers⟩ ∈
        ((dolevStrong P V dealer v₀ t).state F adv input (r + 1) p).toRelay) := by
  obtain ⟨r, -, hrt1, hnot_r, hin_r1⟩ := Nat.exists_not_and_succ
    (P := fun k => v ∈ ((dolevStrong P V dealer v₀ t).state F adv input k p).extracted)
    (Nat.zero_le _) (by simp [dolevStrong, AuthProtocol.state, hpd]) hv
  have hr : r ≤ t := Nat.lt_succ_iff.mp hrt1
  rw [dolevStrong_state_succ_of_le dealer v₀ t F adv input hr] at hin_r1
  obtain ⟨src, c₀, hc₀, rfl, hd, -, hnd, hlen, hrel⟩ :=
    dolevStrongRound_mem_extracted dealer t hin_r1 hnot_r
  refine ⟨r, hr, src, c₀, hc₀, rfl, hd, hnd, hlen, fun hlt => ?_⟩
  simpa only [dolevStrong_state_succ_of_le dealer v₀ t F adv input hr] using hrel hlt

/-- Mutual propagation: when `F.card ≤ t` and `p ≠ dealer` is correct, any value extracted by `p`
after round `t + 1` either is also extracted by every correct `q` or `q` has `extracted` of length
`2`. -/
private theorem extracted_propagates {F : Finset P} (hF : F.card ≤ t)
    {adv : ℕ → P → P → List (SignedChain P V)} {input : V}
    (hunf : (dolevStrong P V dealer v₀ t).Unforgeable F input adv)
    {p : P} (hpF : p ∉ F) (hpd : p ≠ dealer) {v : V}
    (hv : v ∈ ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) p).extracted)
    {q : P} (hqF : q ∉ F) :
    v ∈ ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) q).extracted ∨
      ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) q).extracted.length = 2 := by
  obtain ⟨r, hr, src, c₀, hc₀, rfl, -, hnd, hlen, hrel⟩ :=
    exists_first_extraction dealer v₀ t hpd hv
  by_cases hlt : r < t
  · -- Extracted before the final round: `p` itself cosigns and queues `c₀.value` at `r + 1`.
    exact toRelay_reaches_all dealer v₀ t hunf (Nat.succ_le_of_lt hlt) hpF
      (c := ⟨c₀.value, p :: c₀.signers⟩) (hrel hlt) hqF
  · -- Extracted in the final round `r = t`: `c₀` has `t + 1 > F.card` distinct signers.
    have hrt_eq : r = t := by omega
    subst r
    obtain ⟨k, hk_mem, hkF⟩ : ∃ k ∈ c₀.signers.toFinset, k ∉ F := by
      finset_card [List.toFinset_card_of_nodup hnd]
    obtain ⟨r', -, dst', c', hc', hval, -⟩ :=
      hunf.exists_send_of_mem_signers (dolevStrong_wellSigned dealer v₀ t) t src p c₀ hc₀ k
        (List.mem_toFinset.1 hk_mem) hkF
    obtain ⟨hr't, hc'_rel, -⟩ := (dolevStrong_mem_toRelay_of_send dealer v₀ t).mp hc'
    rw [← hval]
    exact toRelay_reaches_all dealer v₀ t hunf hr't hkF hc'_rel hqF

omit [Fintype P] [LinearOrder P] [DecidableEq V] in
private theorem not_two_mem_singleton {v a b : V} {rest : List V}
    (hlen : (a :: b :: rest).length ≤ 2) (hnd : (a :: b :: rest).Nodup)
    (h : ∀ x ∈ a :: b :: rest, x ∈ [v] ∨ [v].length = 2) : False := by
  cases rest with
  | cons =>
    simp only [List.length_cons] at hlen
    omega
  | nil =>
    obtain rfl : a = v := by simpa using h a List.mem_cons_self
    obtain rfl : b = a := by simpa using h b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (List.nodup_cons.1 hnd).1 List.mem_cons_self

omit [Fintype P] [LinearOrder P] [DecidableEq V] in
/-- **Two-value decision agreement.** If two `Nodup` lists of length at most `2` satisfy mutual
propagation (`x ∈ l₁ → x ∈ l₂ ∨ l₂.length = 2` and symmetrically), then `decideExtracted` yields
the same output on both lists—even if they hold different pairs of values when both have length
`2`. -/
private theorem decideExtracted_eq_of_mutual {l₁ l₂ : List V}
    (hlen₁ : l₁.length ≤ 2) (hlen₂ : l₂.length ≤ 2) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (h₁₂ : ∀ x ∈ l₁, x ∈ l₂ ∨ l₂.length = 2) (h₂₁ : ∀ x ∈ l₂, x ∈ l₁ ∨ l₁.length = 2) :
    decideExtracted l₁ v₀ = decideExtracted l₂ v₀ := by
  match l₁, l₂ with
  | [], [] | [], _ :: _ :: _ | _ :: _ :: _, [] | _ :: _ :: _, _ :: _ :: _ => rfl
  | [], [w] => exact False.elim (by simpa using h₂₁ w List.mem_cons_self)
  | [v], [] => exact False.elim (by simpa using h₁₂ v List.mem_cons_self)
  | [v], [w] =>
    exact congrArg (fun x => decideExtracted [x] v₀) (by simpa using h₁₂ v List.mem_cons_self)
  | [v], _ :: _ :: _ => exact False.elim (not_two_mem_singleton hlen₂ hnd₂ h₂₁)
  | _ :: _ :: _, [w] => exact False.elim (not_two_mem_singleton hlen₁ hnd₁ h₁₂)

private theorem validity_dolevStrong_at_succ {F : Finset P} (hd : dealer ∉ F)
    {adv : ℕ → P → P → List (SignedChain P V)} {input : V}
    (hunf : (dolevStrong P V dealer v₀ t).Unforgeable F input adv) {i : P} (hi : i ∉ F) :
    (dolevStrong P V dealer v₀ t).decision F adv input (t + 1) i = input := by
  -- Every value extracted by `i` equals `input`, because every accepted chain is rooted at
  -- `dealer`.
  have hall_input :
      ∀ v ∈ ((dolevStrong P V dealer v₀ t).state F adv input (t + 1) i).extracted,
        v = input := by
    intro v hv
    by_cases hid : i = dealer
    · subst i
      rwa [dolevStrong_state_dealer_extracted dealer v₀ t F adv input (t + 1), List.mem_singleton]
        at hv
    obtain ⟨r, _, src, c₀, hc₀, rfl, hd_last, -, -, -⟩ :=
      exists_first_extraction dealer v₀ t hid hv
    obtain ⟨r', -, dst', c', hc', hval, -⟩ :=
      hunf.exists_send_of_mem_signers (dolevStrong_wellSigned dealer v₀ t) r src i c₀ hc₀
        dealer (List.mem_of_getLast? hd_last) hd
    obtain ⟨-, hc'_rel, -⟩ := (dolevStrong_mem_toRelay_of_send dealer v₀ t).mp hc'
    obtain ⟨-, -, -, -, hv', -⟩ := dolevStrong_toRelay_props dealer v₀ t F adv input hc'_rel
    rw [dolevStrong_state_dealer_extracted dealer v₀ t F adv input r', List.mem_singleton] at hv'
    exact hval.symm.trans hv'
  -- And `dealer` queues `⟨input, [dealer]⟩` in round `1` (`r = 0`), so `i` extracts `input`.
  have hreach := toRelay_reaches_all dealer v₀ t hunf (Nat.zero_le t) hd
    (c := ⟨input, [dealer]⟩) (by simp [dolevStrong, AuthProtocol.state]) hi
  obtain ⟨hlen, hnd, -⟩ := dolevStrong_state_extracted_props dealer v₀ t F adv input (t + 1) i
  exact decideExtracted_eq_of_mutual (l₂ := [input]) v₀ hlen (by simp) hnd
    (List.nodup_singleton _) (fun v hv => Or.inl (List.mem_singleton.2 (hall_input v hv)))
    (by simpa using hreach)

/-- **Dolev–Strong authenticated synchronous broadcast** ([Dolev and Strong][DolevStrong1983],
§4, Theorem 3, pp. 662–663): `dolevStrong P V dealer v₀ t` solves synchronous authenticated
broadcast against up to `t` Byzantine faults in any `R ≥ t + 1` rounds, for arbitrary finite `P`
without any `n > 3t` bound. -/
theorem dolevStrong_solvesAuthenticatedBroadcast {R : ℕ} (hR : t + 1 ≤ R) :
    (dolevStrong P V dealer v₀ t).SolvesAuthenticatedBroadcast t R where
  wellSigned := dolevStrong_wellSigned dealer v₀ t
  agreement F hF adv input hunf i hi j hj := by
    have hdec : ∀ q, (dolevStrong P V dealer v₀ t).decision F adv input R q =
        (dolevStrong P V dealer v₀ t).decision F adv input (t + 1) q := fun q => by
      simp only [AuthProtocol.decision,
        dolevStrong_state_freeze_after_succ dealer v₀ t F adv input q hR]
    rw [hdec i, hdec j]
    by_cases hd : dealer ∈ F
    · have hid : i ≠ dealer := fun heq => hi (heq ▸ hd)
      have hjd : j ≠ dealer := fun heq => hj (heq ▸ hd)
      obtain ⟨hlen_i, hnd_i, -⟩ :=
        dolevStrong_state_extracted_props dealer v₀ t F adv input (t + 1) i
      obtain ⟨hlen_j, hnd_j, -⟩ :=
        dolevStrong_state_extracted_props dealer v₀ t F adv input (t + 1) j
      exact decideExtracted_eq_of_mutual v₀ hlen_i hlen_j hnd_i hnd_j
        (fun v hv => extracted_propagates dealer v₀ t hF hunf hi hid hv hj)
        (fun v hv => extracted_propagates dealer v₀ t hF hunf hj hjd hv hi)
    · rw [validity_dolevStrong_at_succ dealer v₀ t hd hunf hi,
        validity_dolevStrong_at_succ dealer v₀ t hd hunf hj]
  validity F _ hd adv input hunf i hi := by
    simp only [AuthProtocol.decision,
      dolevStrong_state_freeze_after_succ dealer v₀ t F adv input i hR]
    exact validity_dolevStrong_at_succ dealer v₀ t hd hunf hi

/-! ### Polynomial communication complexity -/

private theorem sum_toRelay_length_prefix (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (i : P) :
    ∀ m ≤ t,
      ∑ r ∈ Finset.range (m + 1),
        ((dolevStrong P V dealer v₀ t).state F adv input r i).toRelay.length =
        ((dolevStrong P V dealer v₀ t).state F adv input m i).extracted.length
  | 0, _ => by
    rw [Finset.sum_range_one]
    dsimp [dolevStrong, AuthProtocol.state]
    split_ifs <;> rfl
  | m + 1, hm1 => by
    rw [Finset.sum_range_succ, sum_toRelay_length_prefix F adv input i m (by omega)]
    obtain ⟨hlen_m, hnd_m, -⟩ := dolevStrong_state_extracted_props dealer v₀ t F adv input m i
    have htele := (dolevStrongRound_extracted_props dealer t i m
      ((dolevStrong P V dealer v₀ t).state F adv input m i)
      (fun src => (dolevStrong P V dealer v₀ t).receivedAt F adv input m src i)
      hlen_m hnd_m).2.2.2 (by omega)
    rw [dolevStrong_state_succ_of_le dealer v₀ t F adv input (by omega) i]
    omega

/-- **Exact relay-queue identity:** across all `t + 1` protocol rounds, each process `i` queues
exactly `((state t i).extracted).length` signed chains in `toRelay`. -/
theorem dolevStrong_sum_toRelay_length_eq (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (i : P) :
    ∑ r ∈ Finset.range (t + 1),
      ((dolevStrong P V dealer v₀ t).state F adv input r i).toRelay.length =
      ((dolevStrong P V dealer v₀ t).state F adv input t i).extracted.length :=
  sum_toRelay_length_prefix dealer v₀ t F adv input i t le_rfl

private theorem send_self_eq_nil (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V))
    (input : V) (r : ℕ) (i : P) :
    (dolevStrong P V dealer v₀ t).send r i
      ((dolevStrong P V dealer v₀ t).state F adv input r i) i = [] := by
  dsimp only [dolevStrong]
  split_ifs with hr
  · exact List.filter_eq_nil_iff.2 fun c hc => by
      simp [(dolevStrong_toRelay_props dealer v₀ t F adv input hc).2.1]
  · rfl

/-- **Per-edge relay bound** ([Dolev and Strong][DolevStrong1983], §4, Theorem 3, p. 663): across
any number of rounds `R`, each process `i` sends at most `2` signed chains to each recipient
`dst`. -/
theorem dolevStrong_sum_send_length_le_two (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) (i dst : P) :
    ∑ r ∈ Finset.range R,
      ((dolevStrong P V dealer v₀ t).send r i
        ((dolevStrong P V dealer v₀ t).state F adv input r i) dst).length ≤ 2 := by
  -- Rounds after `t` send nothing; earlier ones send a filter of `toRelay`.
  calc _ ≤ ∑ r ∈ Finset.range (t + 1),
        ((dolevStrong P V dealer v₀ t).send r i
          ((dolevStrong P V dealer v₀ t).state F adv input r i) dst).length :=
        Finset.sum_le_sum_of_ne_zero fun r _ hne => Finset.mem_range.2 <| by
          by_contra h
          simp [dolevStrong, show ¬r ≤ t by omega] at hne
    _ ≤ ∑ r ∈ Finset.range (t + 1),
        ((dolevStrong P V dealer v₀ t).state F adv input r i).toRelay.length :=
        Finset.sum_le_sum fun r hr => by
          simp only [dolevStrong, Nat.lt_succ_iff.1 (Finset.mem_range.1 hr), ↓reduceIte]
          exact List.length_filter_le _ _
    _ ≤ 2 := (dolevStrong_sum_toRelay_length_eq dealer v₀ t F adv input i).trans_le
        (dolevStrong_state_extracted_props dealer v₀ t F adv input t i).1

/-- **Polynomial communication complexity** ([Dolev and Strong][DolevStrong1983], §4, Theorem 3,
pp. 662–663): across any `R` rounds, all correct processes together emit at most
`2 * (Fintype.card P - F.card) * (Fintype.card P - 1)` point-to-point signed chains—at most two per
directed edge leaving a correct process. -/
theorem dolevStrong_correctMessagesSent_le (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    (dolevStrong P V dealer v₀ t).correctMessagesSent F adv input R ≤
      2 * (Fintype.card P - F.card) * (Fintype.card P - 1) := by
  unfold AuthProtocol.correctMessagesSent
  rw [Finset.sum_comm]
  -- Each correct `j` sends nothing to itself and at most `2` chains to each other process.
  refine (Finset.sum_le_card_nsmul _ _ (2 * (Fintype.card P - 1)) fun j _ => ?_).trans_eq ?_
  · rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [send_self_eq_nil, List.length_nil, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ =>
      dolevStrong_sum_send_length_le_two dealer v₀ t F adv input R j i).trans_eq ?_
    rw [Nat.nsmul_eq_mul, mul_comm]
    finset_card
  · rw [Nat.nsmul_eq_mul, show (Finset.univ \ F).card = Fintype.card P - F.card by finset_card,
      ← Nat.mul_assoc, Nat.mul_comm _ 2]

end DolevStrongProofs

end Cslib.Distributed.Byzantine
