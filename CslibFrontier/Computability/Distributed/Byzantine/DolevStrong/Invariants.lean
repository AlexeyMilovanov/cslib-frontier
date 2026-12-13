/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Model

/-!
# Step and Relay Invariants for the Dolev–Strong Protocol

This module establishes the step-level and execution-wide state invariants for `dolevStrong`
([Dolev and Strong][DolevStrong1983], §4, Theorem 3, pp. 662–663), building on
`CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Model`: preservation of the
two-value `Nodup` extraction cap, dealer-rootedness and exact phase length of relayed and emitted
chains (`dolevStrong_send_chain_props`), and honest signature discipline (`dolevStrong_wellSigned`).

## Main results

* `Cslib.Distributed.Byzantine.dolevStrong_send_chain_props`: every chain emitted by `dolevStrong`
  at step `r` is rooted at `dealer`, has `Nodup` signers excluding the recipient, and has exact
  length `r + 1 ≤ t + 1`.
* `Cslib.Distributed.Byzantine.dolevStrong_wellSigned`: `dolevStrong` satisfies
  `AuthProtocol.WellSigned`.

## References

* [D. Dolev, H. R. Strong, *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

section DolevStrongProofs

variable {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
  (dealer : P) (v₀ : V) (t : ℕ)

/-! ### Step invariants for `dolevStrongStepOnce` and `dolevStrongRound` -/

/-- Characterization of a single extraction pass: either nothing changes (and no sender had an
eligible chain), or one eligible chain `c` from some sender `j₀` is accepted. -/
private theorem stepOnce_spec (i : P) (r : ℕ) (m : P → List (SignedChain P V))
    (s : DolevStrongState P V) :
    (dolevStrongStepOnce dealer i r m s = s ∧
      ∀ j : P, ∀ c ∈ m j, ¬ dolevStrongEligible dealer i r s c) ∨
    ∃ (j₀ : P) (c : SignedChain P V), c ∈ m j₀ ∧
      dolevStrongEligible dealer i r s c ∧
      dolevStrongStepOnce dealer i r m s =
        ⟨c.value :: s.extracted, ⟨c.value, i :: c.signers⟩ :: s.toRelay⟩ := by
  unfold dolevStrongStepOnce
  dsimp only
  set elig : SignedChain P V → Bool := fun c => decide (dolevStrongEligible dealer i r s c)
  split_ifs with h
  · have hj₀_any := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
    obtain ⟨c_wit, hc_wit, helig_wit⟩ := List.any_eq_true.1 hj₀_any
    obtain ⟨c, hc_eq⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c_wit, hc_wit, helig_wit⟩)
    refine Or.inr ⟨_, c, List.mem_of_find?_eq_some hc_eq,
      of_decide_eq_true (List.find?_some hc_eq : elig c = true), ?_⟩
    rw [hc_eq]
  · exact Or.inl ⟨rfl, fun j c hcm hcond => h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j,
      List.any_eq_true.2 ⟨c, hcm, decide_eq_true hcond⟩⟩⟩⟩

/-- Each extraction pass preserves existing extracted values, the two-value length cap, `Nodup`,
and exact `+1` conservation between newly queued relays and newly extracted values. -/
private theorem dolevStrongStepOnce_preserve (i : P) (r : ℕ) (m : P → List (SignedChain P V))
    (s : DolevStrongState P V) (hlen : s.extracted.length ≤ 2) (hnodup : s.extracted.Nodup) :
    (∀ v ∈ s.extracted, v ∈ (dolevStrongStepOnce dealer i r m s).extracted) ∧
      (dolevStrongStepOnce dealer i r m s).extracted.length ≤ 2 ∧
      (dolevStrongStepOnce dealer i r m s).extracted.Nodup ∧
      (dolevStrongStepOnce dealer i r m s).toRelay.length + s.extracted.length =
        s.toRelay.length + (dolevStrongStepOnce dealer i r m s).extracted.length := by
  rcases stepOnce_spec dealer i r m s with ⟨heq, -⟩ | ⟨_, c, _, helig, heq⟩
  · rw [heq]
    exact ⟨fun _ hv => hv, hlen, hnodup, rfl⟩
  · obtain ⟨-, -, -, -, hnotmem, hlt2⟩ := helig
    rw [heq]
    refine ⟨fun v hv => List.mem_cons_of_mem _ hv, ?_, List.nodup_cons.2 ⟨hnotmem, hnodup⟩, ?_⟩ <;>
      · simp only [List.length_cons]
        omega

/-- Round-level invariants for `dolevStrongRound`: existing `extracted` values are preserved, the
two-value `Nodup` cap is maintained, and for `r < t` the number of newly queued `toRelay` chains
equals the growth of `extracted`. -/
theorem dolevStrongRound_extracted_props (i : P) (r : ℕ) (s : DolevStrongState P V)
    (m : P → List (SignedChain P V))
    (hlen : s.extracted.length ≤ 2) (hnodup : s.extracted.Nodup) :
    (∀ v ∈ s.extracted, v ∈ (dolevStrongRound dealer t i r s m).extracted) ∧
      (dolevStrongRound dealer t i r s m).extracted.length ≤ 2 ∧
      (dolevStrongRound dealer t i r s m).extracted.Nodup ∧
      (r < t → (dolevStrongRound dealer t i r s m).toRelay.length + s.extracted.length =
        (dolevStrongRound dealer t i r s m).extracted.length) := by
  obtain ⟨hsub1, hlen1, hnd1, he1⟩ :=
    dolevStrongStepOnce_preserve dealer i r m ⟨s.extracted, []⟩ hlen hnodup
  obtain ⟨hsub2, hlen2, hnd2, he2⟩ :=
    dolevStrongStepOnce_preserve dealer i r m
      (dolevStrongStepOnce dealer i r m ⟨s.extracted, []⟩) hlen1 hnd1
  dsimp only [dolevStrongRound]
  refine ⟨fun v hv => hsub2 v (hsub1 v hv), hlen2, hnd2, fun hrt => ?_⟩
  simp only [hrt, ↓reduceIte, List.length_nil, zero_add] at he1 ⊢
  omega

private theorem mem_stepOnce_toRelay {i : P} {r : ℕ} {m : P → List (SignedChain P V)}
    {s : DolevStrongState P V} {c' : SignedChain P V}
    (hc' : c' ∈ (dolevStrongStepOnce dealer i r m s).toRelay) :
    c' ∈ s.toRelay ∨ (c'.value ∈ (dolevStrongStepOnce dealer i r m s).extracted ∧
      ∃ (src : P) (c₀ : SignedChain P V), c₀ ∈ m src ∧
        c₀.signers.getLast? = some dealer ∧ i ∉ c₀.signers ∧ c₀.signers.Nodup ∧
        c₀.signers.length = r + 1 ∧ c' = ⟨c₀.value, i :: c₀.signers⟩) := by
  rcases stepOnce_spec dealer i r m s with ⟨heq, -⟩ | ⟨src, c₀, hcm, helig, heq⟩
  · exact Or.inl (heq ▸ hc')
  · rw [heq] at hc' ⊢
    rcases List.mem_cons.1 hc' with rfl | hrel
    · obtain ⟨hd, hi, hnd, hlen, -, -⟩ := helig
      exact Or.inr ⟨List.mem_cons_self, src, c₀, hcm, hd, hi, hnd, hlen, rfl⟩
    · exact Or.inl hrel

private theorem mem_stepOnce_extracted {i : P} {r : ℕ} {m : P → List (SignedChain P V)}
    {s : DolevStrongState P V} {v : V}
    (hv : v ∈ (dolevStrongStepOnce dealer i r m s).extracted) :
    v ∈ s.extracted ∨ ∃ (src : P) (c₀ : SignedChain P V), c₀ ∈ m src ∧ c₀.value = v ∧
      c₀.signers.getLast? = some dealer ∧ i ∉ c₀.signers ∧ c₀.signers.Nodup ∧
      c₀.signers.length = r + 1 ∧
      ⟨v, i :: c₀.signers⟩ ∈ (dolevStrongStepOnce dealer i r m s).toRelay := by
  rcases stepOnce_spec dealer i r m s with ⟨heq, -⟩ | ⟨src, c₀, hcm, helig, heq⟩
  · exact Or.inl (heq ▸ hv)
  · rw [heq] at hv ⊢
    rcases List.mem_cons.1 hv with rfl | hext
    · obtain ⟨hd, hi, hnd, hlen, -, -⟩ := helig
      exact Or.inr ⟨src, c₀, hcm, rfl, hd, hi, hnd, hlen, List.mem_cons_self⟩
    · exact Or.inl hext

/-- Every chain queued in `toRelay` by `dolevStrongRound` comes from cosigning an incoming eligible
chain, and its value lies in the updated `extracted` list. -/
private theorem mem_round_toRelay {i : P} {r : ℕ} {s : DolevStrongState P V}
    {m : P → List (SignedChain P V)} {c' : SignedChain P V}
    (hc' : c' ∈ (dolevStrongRound dealer t i r s m).toRelay) :
    r < t ∧ c'.value ∈ (dolevStrongRound dealer t i r s m).extracted ∧
      ∃ (src : P) (c₀ : SignedChain P V), c₀ ∈ m src ∧
        c₀.signers.getLast? = some dealer ∧ i ∉ c₀.signers ∧ c₀.signers.Nodup ∧
        c₀.signers.length = r + 1 ∧ c' = ⟨c₀.value, i :: c₀.signers⟩ := by
  dsimp only [dolevStrongRound] at hc' ⊢
  split_ifs at hc' with hrt
  · refine ⟨hrt, ?_⟩
    set s1 := dolevStrongStepOnce dealer i r m ⟨s.extracted, []⟩
    rcases mem_stepOnce_toRelay dealer hc' with hc1 | h2
    · rcases mem_stepOnce_toRelay dealer hc1 with hc0 | ⟨hv1, h1⟩
      · cases hc0
      · refine ⟨?_, h1⟩
        rcases stepOnce_spec dealer i r m s1 with ⟨heq, -⟩ | ⟨_, _, _, _, heq⟩ <;>
          simp [heq, s1, hv1]
    · exact h2
  · cases hc'

/-- Every newly extracted value in `dolevStrongRound` comes from an incoming eligible chain `c₀`,
and when `r < t` a corresponding cosigned chain is queued in `toRelay`. -/
theorem dolevStrongRound_mem_extracted {i : P} {r : ℕ} {s : DolevStrongState P V}
    {m : P → List (SignedChain P V)} {v : V}
    (hv : v ∈ (dolevStrongRound dealer t i r s m).extracted) (hnew : v ∉ s.extracted) :
    ∃ (src : P) (c₀ : SignedChain P V), c₀ ∈ m src ∧ c₀.value = v ∧
      c₀.signers.getLast? = some dealer ∧ i ∉ c₀.signers ∧ c₀.signers.Nodup ∧
      c₀.signers.length = r + 1 ∧
      (r < t → ⟨v, i :: c₀.signers⟩ ∈ (dolevStrongRound dealer t i r s m).toRelay) := by
  dsimp only [dolevStrongRound] at hv ⊢
  set s1 := dolevStrongStepOnce dealer i r m ⟨s.extracted, []⟩
  rcases mem_stepOnce_extracted dealer hv with hv1 | ⟨src, c₀, hcm, rfl, hd, hi, hnd, hlen, hrel2⟩
  · rcases mem_stepOnce_extracted dealer hv1 with hv0 |
      ⟨src, c₀, hcm, rfl, hd, hi, hnd, hlen, hrel1⟩
    · exact absurd hv0 hnew
    · refine ⟨src, c₀, hcm, rfl, hd, hi, hnd, hlen, fun hrt => ?_⟩
      rcases stepOnce_spec dealer i r m s1 with ⟨heq, -⟩ | ⟨_, _, _, _, heq⟩ <;>
        simp [hrt, heq, s1, hrel1]
  · exact ⟨src, c₀, hcm, rfl, hd, hi, hnd, hlen, fun hrt => by simp [hrt, hrel2]⟩

/-- Reception progress: if some sender `src` delivers a chain `c` with
`c.signers.getLast? = some dealer`, `i ∉ c.signers`, `c.signers.Nodup`, and
`c.signers.length = r + 1`, then after `dolevStrongRound` either `c.value` is in `extracted` or
`extracted` has reached its cap of `2` values. -/
theorem dolevStrongRound_accept_or_full {i : P} {r : ℕ} {s : DolevStrongState P V}
    {m : P → List (SignedChain P V)} (hlen : s.extracted.length ≤ 2)
    {src : P} {c : SignedChain P V} (hc : c ∈ m src) (hd : c.signers.getLast? = some dealer)
    (hi : i ∉ c.signers) (hnd : c.signers.Nodup) (hcard : c.signers.length = r + 1) :
    c.value ∈ (dolevStrongRound dealer t i r s m).extracted ∨
      (dolevStrongRound dealer t i r s m).extracted.length = 2 := by
  have step_len_le : ∀ st : DolevStrongState P V, st.extracted.length ≤ 2 →
      (dolevStrongStepOnce dealer i r m st).extracted.length ≤ 2 := by
    intro st hst
    rcases stepOnce_spec dealer i r m st with ⟨heq, -⟩ | ⟨_, _, _, ⟨-, -, -, -, -, hlt⟩, heq⟩
    · simpa [heq] using hst
    · simp only [heq, List.length_cons]
      omega
  have hle : (dolevStrongRound dealer t i r s m).extracted.length ≤ 2 :=
    step_len_le _ (step_len_le ⟨s.extracted, []⟩ hlen)
  -- A pass that ends below the cap without `c.value` found `c` eligible, so it grew by one.
  have grow : ∀ st, c.value ∉ (dolevStrongStepOnce dealer i r m st).extracted →
      (dolevStrongStepOnce dealer i r m st).extracted.length < 2 → c.value ∉ st.extracted ∧
        (dolevStrongStepOnce dealer i r m st).extracted.length = st.extracted.length + 1 := by
    intro st hnot hlt
    rcases stepOnce_spec dealer i r m st with ⟨heq, hnone⟩ | ⟨_, _, _, _, heq⟩
    · rw [heq] at hnot hlt
      exact absurd ⟨hd, hi, hnd, hcard, hnot, hlt⟩ (hnone src c hc)
    · rw [heq] at hnot ⊢
      exact ⟨fun h => hnot (List.mem_cons_of_mem _ h), rfl⟩
  dsimp only [dolevStrongRound] at hle ⊢
  by_contra hcontra
  rcases not_or.1 hcontra with ⟨hnot2, hne2⟩
  obtain ⟨hnot1, h2⟩ := grow _ hnot2 (by omega)
  obtain ⟨-, h1⟩ := grow _ hnot1 (by omega)
  dsimp only at h1
  omega

/-! ### Global state invariants of `dolevStrong` -/

private theorem dolevStrong_state_zero (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (i : P) :
    (dolevStrong P V dealer v₀ t).state F adv input 0 i =
      if i = dealer then ⟨[input], [⟨input, [dealer]⟩]⟩ else ⟨[], []⟩ :=
  rfl

private theorem dolevStrong_state_succ (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (r : ℕ) (i : P) :
    (dolevStrong P V dealer v₀ t).state F adv input (r + 1) i =
      if r ≤ t then
        dolevStrongRound dealer t i r
          ((dolevStrong P V dealer v₀ t).state F adv input r i)
          (fun src => (dolevStrong P V dealer v₀ t).receivedAt F adv input r src i)
      else
        (dolevStrong P V dealer v₀ t).state F adv input r i :=
  rfl

/-- State-transition equation for `dolevStrong` at an active step `r ≤ t`. -/
theorem dolevStrong_state_succ_of_le (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) {r : ℕ} (hr : r ≤ t) (i : P) :
    (dolevStrong P V dealer v₀ t).state F adv input (r + 1) i =
      dolevStrongRound dealer t i r
        ((dolevStrong P V dealer v₀ t).state F adv input r i)
        (fun src => (dolevStrong P V dealer v₀ t).receivedAt F adv input r src i) := by
  simp only [dolevStrong_state_succ, hr, ↓reduceIte]

private theorem dolevStrong_send (r : ℕ) (j : P) (s : DolevStrongState P V) (dst : P) :
    (dolevStrong P V dealer v₀ t).send r j s dst =
      if r ≤ t then s.toRelay.filter (fun c => decide (dst ∉ c.signers)) else [] :=
  rfl

/-- Global `extracted` invariants for `dolevStrong`: at every step `r` and process `i`, `extracted`
has length at most `2`, is `Nodup`, and grows monotonically into step `r + 1`. -/
theorem dolevStrong_state_extracted_props (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) :
    ∀ (r : ℕ) (i : P),
      ((dolevStrong P V dealer v₀ t).state F adv input r i).extracted.length ≤ 2 ∧
        ((dolevStrong P V dealer v₀ t).state F adv input r i).extracted.Nodup ∧
        ∀ v ∈ ((dolevStrong P V dealer v₀ t).state F adv input r i).extracted,
          v ∈ ((dolevStrong P V dealer v₀ t).state F adv input (r + 1) i).extracted
  | 0, i => by
    have hinit :
        ((dolevStrong P V dealer v₀ t).state F adv input 0 i).extracted.length ≤ 2 ∧
          ((dolevStrong P V dealer v₀ t).state F adv input 0 i).extracted.Nodup := by
      rw [dolevStrong_state_zero]
      split_ifs <;> simp
    refine ⟨hinit.1, hinit.2, fun v hv => ?_⟩
    simpa only [dolevStrong_state_succ, Nat.zero_le, ↓reduceIte] using
      (dolevStrongRound_extracted_props dealer t i 0 _ _ hinit.1 hinit.2).1 v hv
  | r + 1, i => by
    obtain ⟨hlen0, hnd0, -⟩ := dolevStrong_state_extracted_props F adv input r i
    obtain ⟨hlen, hnd⟩ :
        ((dolevStrong P V dealer v₀ t).state F adv input (r + 1) i).extracted.length ≤ 2 ∧
          ((dolevStrong P V dealer v₀ t).state F adv input (r + 1) i).extracted.Nodup := by
      rw [dolevStrong_state_succ]
      split_ifs with hr
      · obtain ⟨-, hlen1, hnd1, -⟩ :=
          dolevStrongRound_extracted_props dealer t i r _ _ hlen0 hnd0
        exact ⟨hlen1, hnd1⟩
      · exact ⟨hlen0, hnd0⟩
    refine ⟨hlen, hnd, fun v hv => ?_⟩
    rw [dolevStrong_state_succ]
    split_ifs with hr1
    · exact (dolevStrongRound_extracted_props dealer t i (r + 1) _ _ hlen hnd).1 v hv
    · exact hv

/-- Monotonicity of `extracted` in `dolevStrong` across rounds `r₁ ≤ r₂`. -/
theorem dolevStrong_extracted_mono (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V))
    (input : V) (i : P) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {v : V}
    (hv : v ∈ ((dolevStrong P V dealer v₀ t).state F adv input r₁ i).extracted) :
    v ∈ ((dolevStrong P V dealer v₀ t).state F adv input r₂ i).extracted := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hv
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (dolevStrong_state_extracted_props dealer v₀ t F adv input (r₁ + d) i).2.2 v ih

/-- Every local state of `dolevStrong` freezes after round `t + 1`. -/
theorem dolevStrong_state_freeze_after_succ (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (i : P) {R : ℕ} (hR : t + 1 ≤ R) :
    (dolevStrong P V dealer v₀ t).state F adv input R i =
      (dolevStrong P V dealer v₀ t).state F adv input (t + 1) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
  clear hR
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [← Nat.add_assoc, dolevStrong_state_succ, show ¬(t + 1 + d ≤ t) by omega, ↓reduceIte,
      ih]

/-- In `dolevStrong`, `dealer`'s `extracted` list stays `[input]` in every round. -/
theorem dolevStrong_state_dealer_extracted (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) :
    ∀ r : ℕ, ((dolevStrong P V dealer v₀ t).state F adv input r dealer).extracted = [input]
  | 0 => by simp [dolevStrong_state_zero]
  | r + 1 => by
    have hext := dolevStrong_state_dealer_extracted F adv input r
    rw [dolevStrong_state_succ]
    split_ifs with hr
    · have hno (m : P → List (SignedChain P V)) (st) :
          dolevStrongStepOnce dealer dealer r m st = st := by
        rcases stepOnce_spec dealer dealer r m st with ⟨heq, -⟩ | ⟨_, _, _, ⟨hd, hnotmem, -⟩, _⟩
        · exact heq
        · exact absurd (List.mem_of_getLast? hd) hnotmem
      simp [dolevStrongRound, hno, hext]
    · exact hext

/-- Unified invariant on every chain queued in `toRelay` at step `r`: `c` is rooted at
`dealer`, includes `j`, has `Nodup` signers of exact length `r + 1`, carries a value already in
`j`'s `extracted` list, and every signer `k ≠ j` appeared on a chain received by `j` at `< r`. -/
theorem dolevStrong_toRelay_props (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V))
    (input : V) {r : ℕ} {j : P} {c : SignedChain P V}
    (hc : c ∈ ((dolevStrong P V dealer v₀ t).state F adv input r j).toRelay) :
    c.signers.getLast? = some dealer ∧ j ∈ c.signers ∧ c.signers.Nodup ∧
      c.signers.length = r + 1 ∧
      c.value ∈ ((dolevStrong P V dealer v₀ t).state F adv input r j).extracted ∧
      ∀ k ∈ c.signers, k ≠ j →
        ∃ r' < r, ∃ src : P,
          ∃ c₀ ∈ (dolevStrong P V dealer v₀ t).receivedAt F adv input r' src j,
            c₀.value = c.value ∧ k ∈ c₀.signers := by
  cases r with
  | zero =>
    rw [dolevStrong_state_zero] at hc ⊢
    rcases eq_or_ne j dealer with rfl | hjd <;> simp_all
  | succ m =>
    by_cases hm : m ≤ t
    · rw [dolevStrong_state_succ_of_le dealer v₀ t F adv input hm j] at hc ⊢
      obtain ⟨_, hv, src, c₀, hc₀, hd, hj0, hnd, hlen, rfl⟩ := mem_round_toRelay dealer t hc
      have hlast : (j :: c₀.signers).getLast? = some dealer := by
        rcases hcs : c₀.signers with _ | ⟨a, rest⟩
        · simp [hcs] at hd
        · simpa only [hcs, List.getLast?_cons_cons] using hd
      refine ⟨hlast, List.mem_cons_self, List.nodup_cons.2 ⟨hj0, hnd⟩,
        by simp only [List.length_cons, hlen], hv, fun k hk hkne => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk0
      · exact absurd rfl hkne
      · exact ⟨m, Nat.lt_succ_self m, src, c₀, hc₀, rfl, hk0⟩
    · exfalso
      rw [dolevStrong_state_freeze_after_succ dealer v₀ t F adv input j (by omega),
        dolevStrong_state_succ_of_le dealer v₀ t F adv input le_rfl j] at hc
      exact absurd (mem_round_toRelay dealer t hc).1 (Nat.lt_irrefl t)

/-- Every chain emitted by `(dolevStrong P V dealer v₀ t).send` occurs during an active step
`r ≤ t`, lies in `toRelay`, and excludes recipient `dst` from `c.signers`. -/
theorem dolevStrong_mem_toRelay_of_send {s : DolevStrongState P V} {r : ℕ} {j dst : P}
    {c : SignedChain P V} :
    c ∈ (dolevStrong P V dealer v₀ t).send r j s dst ↔
      r ≤ t ∧ c ∈ s.toRelay ∧ dst ∉ c.signers := by
  by_cases hr : r ≤ t <;> simp [dolevStrong_send, hr]

/-- **Emitted chain structure** ([Dolev and Strong][DolevStrong1983], §4, Theorem 3, pp. 662–663):
every chain `c` emitted by `dolevStrong` from `j` to `dst` at step `r` is rooted at `dealer`,
contains `j`, excludes `dst`, has `Nodup` signers, and has exact phase length `r + 1 ≤ t + 1`. -/
theorem dolevStrong_send_chain_props (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V))
    (input : V) {r : ℕ} {j dst : P} {c : SignedChain P V}
    (hc : c ∈ (dolevStrong P V dealer v₀ t).send r j
      ((dolevStrong P V dealer v₀ t).state F adv input r j) dst) :
    c.signers.getLast? = some dealer ∧ j ∈ c.signers ∧ dst ∉ c.signers ∧ c.signers.Nodup ∧
      c.signers.length = r + 1 ∧ c.signers.length ≤ t + 1 := by
  obtain ⟨hr, hc_rel, hdst⟩ := (dolevStrong_mem_toRelay_of_send dealer v₀ t).mp hc
  obtain ⟨hd, hj, hnd, hlen, -, -⟩ := dolevStrong_toRelay_props dealer v₀ t F adv input hc_rel
  exact ⟨hd, hj, hdst, hnd, hlen, by omega⟩

/-- Honest transitions of `dolevStrong` satisfy `AuthProtocol.WellSigned`. -/
theorem dolevStrong_wellSigned : (dolevStrong P V dealer v₀ t).WellSigned := by
  intro F adv input r j dst c hc k hk hk_ne
  obtain ⟨-, hc_rel, -⟩ := (dolevStrong_mem_toRelay_of_send dealer v₀ t).mp hc
  exact (dolevStrong_toRelay_props dealer v₀ t F adv input hc_rel).2.2.2.2.2 k hk hk_ne

end DolevStrongProofs

end Cslib.Distributed.Byzantine
