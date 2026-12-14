/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.Causal.Defs
import Mathlib.Data.Nat.Find

/-!
# Single-Group Vector-Clock Asynchronous Causal Broadcast Safety Proofs

This module establishes the inductive safety invariant (`BSSInv`, kept `private`) and safety
theorems for the Birman–Schiper–Stephenson `CBCAST` protocol (`bssLTS F`): uniform integrity
(`bss_integrity`), duplicate freedom (`bss_no_duplicates`), exact vector-clock characterization of
causal precedence (`bss_causalPrec_iff_ts_lt`), and uniform causal delivery order
(`bss_causal_delivery`), together with state invariants consumed by liveness in
`CausalBroadcast.Causal`.

## Main results

* `Cslib.Distributed.CausalBroadcast.bss_integrity`: every packet delivered at any process (faulty
  or correct) was previously broadcast by `pkt.sender`.
* `Cslib.Distributed.CausalBroadcast.bss_no_duplicates`: duplicate-free delivery (`delivered.Nodup`)
  at every process.
* `Cslib.Distributed.CausalBroadcast.bss_causalPrec_iff_ts_lt`: exact vector-clock characterization
  `CausalPrec xl b₁ b₂ ↔ b₁.ts < b₂.ts` for broadcast packets in `bssLTS F`.
* `Cslib.Distributed.CausalBroadcast.bss_causal_delivery`: uniform causal delivery order at every
  process `q` (crashed or correct).

## References

* [K. Birman, A. Schiper, P. Stephenson, *Lightweight causal and atomic group
  multicast*][BirmanSchiperStephenson1991]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib

section Invariants

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

private theorem bssAppendSingleton_at (xl : List (BSSAction P V)) (act : BSSAction P V)
    {i : ℕ} (hi : i < (xl ++ [act]).length) :
    (∃ hilt : i < xl.length,
      bssStateAt (xl ++ [act]) i = bssStateAt xl i ∧ (xl ++ [act])[i] = xl[i]) ∨
    (i = xl.length ∧
      bssStateAt (xl ++ [act]) i = bssRun (bssInit P V) xl ∧ (xl ++ [act])[i] = act) := by
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < xl.length
  · exact Or.inl ⟨hlt, bssStateAt_append_of_le xl act hlt.le, List.getElem_append_left hlt⟩
  · obtain rfl : i = xl.length := by omega
    exact Or.inr ⟨rfl, (bssStateAt_append_of_le xl act le_rfl).trans (bssStateAt_length xl),
      by simp⟩

private theorem emittedPacket_append_cases {xl : List (BSSAction P V)} {act : BSSAction P V}
    {i : ℕ} (hi : i < (xl ++ [act]).length) {b : Packet P V}
    (hbi : emittedPacket (bssStateAt (xl ++ [act]) i) (xl ++ [act])[i] = some b) :
    (∃ hilt : i < xl.length,
      bssStateAt (xl ++ [act]) i = bssStateAt xl i ∧
        emittedPacket (bssStateAt xl i) xl[i] = some b) ∨
    (i = xl.length ∧
      bssStateAt (xl ++ [act]) i = bssRun (bssInit P V) xl ∧
        emittedPacket (bssRun (bssInit P V) xl) act = some b) := by
  rcases bssAppendSingleton_at xl act hi with ⟨hlt, hst, hget⟩ | ⟨heq, hst, hget⟩
  · exact Or.inl ⟨hlt, hst, by rwa [hst, hget] at hbi⟩
  · exact Or.inr ⟨heq, hst, by rwa [hst, hget] at hbi⟩

private theorem broadcastIn_append (xl : List (BSSAction P V)) (act : BSSAction P V) :
    BroadcastIn (xl ++ [act]) =
      BroadcastIn xl ∪ {b | emittedPacket (bssRun (bssInit P V) xl) act = some b} := by
  ext b
  refine ⟨fun ⟨i, hi, hem⟩ => ?_, ?_⟩
  · rcases emittedPacket_append_cases hi hem with ⟨hlt, _, hbi⟩ | ⟨_, _, hbi⟩
    · exact .inl ⟨i, hlt, hbi⟩
    · exact .inr hbi
  · rintro (⟨i, hi, hem⟩ | hem)
    · refine ⟨i, by simp; omega, ?_⟩
      rwa [emittedPacket_append_of_lt xl act hi]
    · exact ⟨xl.length, by simp, by simpa [bssStateAt_append_of_le, bssStateAt_length] using hem⟩

private theorem broadcastIn_append_none {xl : List (BSSAction P V)} {act : BSSAction P V}
    (hnone : emittedPacket (bssRun (bssInit P V) xl) act = none) :
    BroadcastIn (xl ++ [act]) = BroadcastIn xl := by
  simp [broadcastIn_append, hnone]

private theorem broadcastIn_append_some {xl : List (BSSAction P V)} {act : BSSAction P V}
    {pkt : Packet P V} (hsome : emittedPacket (bssRun (bssInit P V) xl) act = some pkt) :
    BroadcastIn (xl ++ [act]) = insert pkt (BroadcastIn xl) :=
  Set.ext fun _ => by simp [broadcastIn_append, hsome]

/-! ### Inductive protocol invariant -/

/-- Inductive global invariant of the Birman–Schiper–Stephenson `CBCAST` protocol along any valid
trace `xl` reaching `s = bssRun (bssInit P V) xl`. -/
private structure BSSInv (F : Set P) (xl : List (BSSAction P V)) (s : BSSState P V) : Prop where
  /-- Only processes in `F` can halt. -/
  halted_mem : ∀ p, (s.proc p).halted = true → p ∈ F
  /-- Every in-flight packet was broadcast in `xl` by a process distinct from `m.dest`. -/
  inFlight_wf : ∀ m ∈ s.inFlight, m.pkt ∈ BroadcastIn xl ∧ m.pkt.sender ≠ m.dest
  /-- Every buffered packet at `q` was broadcast in `xl` by a process distinct from `q`. -/
  pending_wf : ∀ q pkt, pkt ∈ (s.proc q).pending → pkt ∈ BroadcastIn xl ∧ pkt.sender ≠ q
  /-- Every delivered packet at `q` was broadcast in `xl`. -/
  delivered_mem : ∀ q pkt, pkt ∈ (s.proc q).delivered → pkt ∈ BroadcastIn xl
  /-- Every delivered packet at `q` has timestamp bounded by `(s.proc q).vt`. -/
  ts_le_vt : ∀ q pkt, pkt ∈ (s.proc q).delivered → pkt.ts ≤ (s.proc q).vt
  /-- Each process's `delivered` log is duplicate-free. -/
  delivered_nodup : ∀ q, (s.proc q).delivered.Nodup
  /-- If `(s.proc q).vt r ≥ k ≥ 1`, then `q` has already delivered a packet from `r` with
  sender-coordinate `k`. -/
  exists_delivered_of_le_vt :
    ∀ q r k, 1 ≤ k → k ≤ (s.proc q).vt r →
      ∃ pkt ∈ (s.proc q).delivered, pkt.sender = r ∧ pkt.ts r = k
  /-- Every broadcast packet has positive sender-coordinate bounded by its sender's current `vt`. -/
  bcast_sender_bounds :
    ∀ b ∈ BroadcastIn xl, 1 ≤ b.ts b.sender ∧ b.ts b.sender ≤ (s.proc b.sender).vt b.sender
  /-- Every broadcast packet's non-sender coordinates reflect packets already delivered by its
  sender prior to the broadcast. -/
  bcast_emitted_spec :
    ∀ (i : ℕ) (hi : i < xl.length) (b : Packet P V),
      emittedPacket (bssStateAt xl i) xl[i] = some b →
      b.ts = bssNextTimestamp ((bssStateAt xl i).proc b.sender).vt b.sender
  /-- Two broadcasts by the same sender at steps `i < j` have strictly increasing timestamps and
  sender coordinates. -/
  same_sender_lt :
    ∀ (i j : ℕ) (hi : i < xl.length) (hj : j < xl.length) (b₁ b₂ : Packet P V),
      i < j →
      emittedPacket (bssStateAt xl i) xl[i] = some b₁ →
      emittedPacket (bssStateAt xl j) xl[j] = some b₂ →
      b₁.sender = b₂.sender →
      b₁.ts < b₂.ts ∧ b₁.ts b₁.sender < b₂.ts b₂.sender

private theorem bssInv_nil (F : Set P) : BSSInv F [] (bssInit P V) where
  halted_mem p hp := by simp [bssInit] at hp
  inFlight_wf m hm := by simp [bssInit] at hm
  pending_wf q pkt hp := by simp [bssInit] at hp
  delivered_mem q pkt hd := by simp [bssInit] at hd
  ts_le_vt q pkt hd := by simp [bssInit] at hd
  delivered_nodup q := by simp [bssInit]
  exists_delivered_of_le_vt q r k hk1 hkle := by
    simp [bssInit] at hkle
    omega
  bcast_sender_bounds b hb := by simp [BroadcastIn] at hb
  bcast_emitted_spec i hi := by simp at hi
  same_sender_lt i j hi := by simp at hi

private theorem bssValidTrace_append_iff (F : Set P) (s₀ : BSSState P V)
    (xl : List (BSSAction P V)) (act : BSSAction P V) :
    bssValidTrace F s₀ (xl ++ [act]) ↔
      bssValidTrace F s₀ xl ∧ BSSEnabled F (bssRun s₀ xl) act := by
  induction xl generalizing s₀ with
  | nil => simp [bssValidTrace, bssRun]
  | cons a xl ih =>
    simp only [List.cons_append, bssValidTrace, bssRun, List.foldl_cons]
    exact (and_congr_right fun _ => ih (bssStep s₀ a)).trans and_assoc.symm

private theorem nonBroadcast_emitted_spec {F : Set P} {xl : List (BSSAction P V)}
    {s : BSSState P V} (hinv : BSSInv F xl s) {act : BSSAction P V}
    (hnone : emittedPacket (bssRun (bssInit P V) xl) act = none)
    (i : ℕ) (hi : i < (xl ++ [act]).length) (b : Packet P V)
    (hbi : emittedPacket (bssStateAt (xl ++ [act]) i) (xl ++ [act])[i] = some b) :
    b.ts = bssNextTimestamp ((bssStateAt (xl ++ [act]) i).proc b.sender).vt b.sender := by
  rcases emittedPacket_append_cases hi hbi with ⟨hlt, hst, hbi'⟩ | ⟨_, _, hbi'⟩
  · exact hst ▸ hinv.bcast_emitted_spec i hlt b hbi'
  · simp [hnone] at hbi'

private theorem nonBroadcast_same_sender_lt {F : Set P} {xl : List (BSSAction P V)}
    {s : BSSState P V} (hinv : BSSInv F xl s) {act : BSSAction P V}
    (hnone : emittedPacket (bssRun (bssInit P V) xl) act = none)
    (i j : ℕ) (hi : i < (xl ++ [act]).length) (hj : j < (xl ++ [act]).length)
    (b₁ b₂ : Packet P V) (hij : i < j)
    (hbi : emittedPacket (bssStateAt (xl ++ [act]) i) (xl ++ [act])[i] = some b₁)
    (hbj : emittedPacket (bssStateAt (xl ++ [act]) j) (xl ++ [act])[j] = some b₂)
    (hsend : b₁.sender = b₂.sender) :
    b₁.ts < b₂.ts ∧ b₁.ts b₁.sender < b₂.ts b₂.sender := by
  rcases emittedPacket_append_cases hj hbj with ⟨hjlt, _, hbj'⟩ | ⟨_, _, hbj'⟩
  · have hilt : i < xl.length := Nat.lt_trans hij hjlt
    rw [emittedPacket_append_of_lt xl act hilt] at hbi
    exact hinv.same_sender_lt i j hilt hjlt b₁ b₂ hij hbi hbj' hsend
  · simp [hnone] at hbj'

/-! ### Step-preservation lemmas for `BSSInv` -/

/-- Shared invariant-preservation kernel when process `p` increments `vt pkt.sender` by `1` and
appends `pkt` to `(s.proc p).delivered` (covering both local broadcast and remote delivery). -/
private theorem bssInv_of_append_delivered {F : Set P} {xl : List (BSSAction P V)}
    {s s' : BSSState P V} (hinv : BSSInv F xl s) {act : BSSAction P V}
    {p : P} {pkt : Packet P V} {pend' : Multiset (Packet P V)} {halted' : Bool}
    (hs'_proc : s'.proc = Function.update s.proc p
      ⟨Function.update (s.proc p).vt pkt.sender ((s.proc p).vt pkt.sender + 1),
        pend', (s.proc p).delivered ++ [pkt], halted'⟩)
    (hB_sub : BroadcastIn xl ⊆ BroadcastIn (xl ++ [act]))
    (hpkt_mem : pkt ∈ BroadcastIn (xl ++ [act]))
    (hhalted : halted' = true → p ∈ F)
    (hinFlight : ∀ m ∈ s'.inFlight, m.pkt ∈ BroadcastIn (xl ++ [act]) ∧ m.pkt.sender ≠ m.dest)
    (hpend : ∀ b ∈ pend', b ∈ BroadcastIn (xl ++ [act]) ∧ b.sender ≠ p)
    (hpkt_ts_sender : pkt.ts pkt.sender = (s.proc p).vt pkt.sender + 1)
    (hpkt_ts_le : pkt.ts ≤ Function.update (s.proc p).vt pkt.sender ((s.proc p).vt pkt.sender + 1))
    (hbcast_bounds : ∀ b ∈ BroadcastIn (xl ++ [act]),
      1 ≤ b.ts b.sender ∧ b.ts b.sender ≤ (s'.proc b.sender).vt b.sender)
    (hemitted : ∀ (i : ℕ) (hi : i < (xl ++ [act]).length) (b : Packet P V),
      emittedPacket (bssStateAt (xl ++ [act]) i) (xl ++ [act])[i] = some b →
      b.ts = bssNextTimestamp ((bssStateAt (xl ++ [act]) i).proc b.sender).vt b.sender)
    (hsame : ∀ (i j : ℕ) (hi : i < (xl ++ [act]).length) (hj : j < (xl ++ [act]).length)
      (b₁ b₂ : Packet P V), i < j →
      emittedPacket (bssStateAt (xl ++ [act]) i) (xl ++ [act])[i] = some b₁ →
      emittedPacket (bssStateAt (xl ++ [act]) j) (xl ++ [act])[j] = some b₂ →
      b₁.sender = b₂.sender → b₁.ts < b₂.ts ∧ b₁.ts b₁.sender < b₂.ts b₂.sender) :
    BSSInv F (xl ++ [act]) s' where
  halted_mem q hq := by
    rw [hs'_proc, Function.update_apply] at hq
    split_ifs at hq with hqp
    exacts [hqp ▸ hhalted hq, hinv.halted_mem q hq]
  inFlight_wf := hinFlight
  pending_wf q b hb := by
    rw [hs'_proc, Function.update_apply] at hb
    split_ifs at hb with hqp
    exacts [hqp ▸ hpend b hb, ⟨hB_sub (hinv.pending_wf q b hb).1, (hinv.pending_wf q b hb).2⟩]
  delivered_mem q b hb := by
    rw [hs'_proc, Function.update_apply] at hb
    split_ifs at hb with hqp
    · exact (List.mem_append.mp hb).elim (fun h => hB_sub (hinv.delivered_mem p b h))
        fun h => List.mem_singleton.mp h ▸ hpkt_mem
    · exact hB_sub (hinv.delivered_mem q b hb)
  ts_le_vt q b hb := by
    rw [hs'_proc] at hb ⊢
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.mem_append, List.mem_singleton] at hb ⊢
      exact hb.elim
        (fun h => le_trans (hinv.ts_le_vt q b h) (le_update_self_iff.mpr (Nat.le_succ _)))
        (· ▸ hpkt_ts_le)
    · rw [Function.update_of_ne hqp] at hb ⊢
      exact hinv.ts_le_vt q b hb
  delivered_nodup q := by
    rw [hs'_proc]
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.nodup_append, List.nodup_singleton, true_and]
      refine ⟨hinv.delivered_nodup q, fun b hb b' hb' hbeq => ?_⟩
      rw [hbeq, List.mem_singleton.mp hb'] at hb
      exact absurd (hpkt_ts_sender ▸ hinv.ts_le_vt q pkt hb pkt.sender) (Nat.not_succ_le_self _)
    · rw [Function.update_of_ne hqp]
      exact hinv.delivered_nodup q
  exists_delivered_of_le_vt q r k hk1 hkle := by
    rw [hs'_proc] at hkle ⊢
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.mem_append, List.mem_singleton] at hkle ⊢
      by_cases h : r = pkt.sender ∧ k = (s.proc q).vt pkt.sender + 1
      · exact ⟨pkt, Or.inr rfl, h.1.symm, h.1 ▸ hpkt_ts_sender.trans h.2.symm⟩
      · have hle : k ≤ (s.proc q).vt r := by
          rcases eq_or_ne r pkt.sender with rfl | hrs
          · simp only [Function.update_self, true_and] at hkle h
            omega
          · rwa [Function.update_of_ne hrs] at hkle
        exact (hinv.exists_delivered_of_le_vt q r k hk1 hle).imp fun _ ⟨hb, hs, hk⟩ =>
          ⟨Or.inl hb, hs, hk⟩
    · rw [Function.update_of_ne hqp] at hkle ⊢
      exact hinv.exists_delivered_of_le_vt q r k hk1 hkle
  bcast_sender_bounds := hbcast_bounds
  bcast_emitted_spec := hemitted
  same_sender_lt := hsame

private theorem bssInv_step_broadcast {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hinv : BSSInv F xl s) (hs : s = bssRun (bssInit P V) xl)
    {p : P} {dests : Finset P} {payload : V} {newHalted : Bool}
    (hdests : dests ⊆ Finset.univ.erase p)
    (hhalted : newHalted = true → p ∈ F) :
    let pkt := bssBroadcastPacket s p payload
    let out : Multiset (NetMsg P V) := dests.val.map (fun q => ⟨q, pkt⟩)
    let s' : BSSState P V :=
      { inFlight := s.inFlight + out
        proc := Function.update s.proc p
          ⟨pkt.ts, (s.proc p).pending, (s.proc p).delivered ++ [pkt], newHalted⟩ }
    ∀ act, emittedPacket s act = some pkt → BSSInv F (xl ++ [act]) s' := by
  intro pkt out s' act hem
  have hsome : emittedPacket (bssRun (bssInit P V) xl) act = some pkt := hs ▸ hem
  have hbcast_eq : BroadcastIn (xl ++ [act]) = insert pkt (BroadcastIn xl) :=
    broadcastIn_append_some hsome
  have hpkt_ts_p : pkt.ts p = (s.proc p).vt p + 1 := by
    simp [pkt, bssBroadcastPacket, bssNextTimestamp]
  have hvt_lt_pkt : (s.proc p).vt < pkt.ts := lt_update_self_iff.mpr (Nat.lt_succ_self _)
  refine bssInv_of_append_delivered hinv rfl
    (hbcast_eq ▸ Set.subset_insert pkt _) (hbcast_eq ▸ Set.mem_insert pkt _) hhalted
    (fun m hm => ?_)
    (fun b hb => ⟨hbcast_eq ▸ Set.mem_insert_of_mem pkt (hinv.pending_wf p b hb).1,
      (hinv.pending_wf p b hb).2⟩)
    hpkt_ts_p le_rfl (fun b hb => ?_) (fun i hi b hbi => ?_)
    (fun i j hi hj b₁ b₂ hij hbi hbj hsend => ?_)
  · rw [hbcast_eq]
    rcases Multiset.mem_add.mp hm with hm | hm
    · exact ⟨Set.mem_insert_of_mem pkt (hinv.inFlight_wf m hm).1, (hinv.inFlight_wf m hm).2⟩
    · obtain ⟨q, hq_val, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨Set.mem_insert pkt _,
        (Finset.ne_of_mem_erase (hdests (Finset.mem_def.mpr hq_val))).symm⟩
  · rcases hbcast_eq ▸ hb with rfl | hb
    · simp [s', pkt, bssBroadcastPacket, bssNextTimestamp]
    · refine (hinv.bcast_sender_bounds b hb).imp_right (le_trans · ?_)
      by_cases hbp : b.sender = p <;> simp [s', hbp, hpkt_ts_p]
  · rcases emittedPacket_append_cases hi hbi with ⟨hlt, hst, hbi'⟩ | ⟨_, hst, hbi'⟩
    · exact hst ▸ hinv.bcast_emitted_spec i hlt b hbi'
    · rw [hsome] at hbi'
      cases Option.some.inj hbi'
      rw [hst, ← hs]
      rfl
  · rcases emittedPacket_append_cases hj hbj with ⟨hjlt, _, hbj'⟩ | ⟨hjeq, _, hbj'⟩
    · have hilt : i < xl.length := Nat.lt_trans hij hjlt
      rw [emittedPacket_append_of_lt xl act hilt] at hbi
      exact hinv.same_sender_lt i j hilt hjlt b₁ b₂ hij hbi hbj' hsend
    · have hilt : i < xl.length := hjeq ▸ hij
      rw [emittedPacket_append_of_lt xl act hilt] at hbi
      rw [hsome] at hbj'
      cases Option.some.inj hbj'
      have hb₁_mem : b₁ ∈ BroadcastIn xl := ⟨i, hilt, hbi⟩
      have hb₁_spec := hinv.bcast_emitted_spec i hilt b₁ hbi
      have hvt_mono : ((bssStateAt xl i).proc p).vt ≤ (s.proc p).vt := by
        simpa only [hs, bssStateAt, ← bssRun_append, List.take_append_drop] using
          bssRun_vt_le (bssStateAt xl i) (xl.drop i) p
      have hb₁_le_s : b₁.ts ≤ (s.proc p).vt := fun r => by
        rcases eq_or_ne r b₁.sender with rfl | hr
        · exact hsend ▸ (hinv.bcast_sender_bounds b₁ hb₁_mem).2
        · rw [hb₁_spec, bssNextTimestamp, Function.update_of_ne hr, hsend]
          exact hvt_mono r
      exact ⟨lt_of_le_of_lt hb₁_le_s hvt_lt_pkt,
        by simpa only [hsend, pkt, bssBroadcastPacket, bssNextTimestamp, Function.update_self] using
          Nat.lt_succ_of_le (hb₁_le_s p)⟩

private theorem bssInv_of_vt_delivered_eq {F : Set P} {xl : List (BSSAction P V)}
    {s : BSSState P V} (hinv : BSSInv F xl s) {act : BSSAction P V}
    (hnone : emittedPacket (bssRun (bssInit P V) xl) act = none)
    (hvt : ∀ q, ((bssStep s act).proc q).vt = (s.proc q).vt)
    (hdeliv : ∀ q, ((bssStep s act).proc q).delivered = (s.proc q).delivered)
    (hhalted : ∀ q, ((bssStep s act).proc q).halted = true → q ∈ F)
    (hinFlight : ∀ m ∈ (bssStep s act).inFlight, m.pkt ∈ BroadcastIn xl ∧ m.pkt.sender ≠ m.dest)
    (hpending : ∀ q b, b ∈ ((bssStep s act).proc q).pending →
      b ∈ BroadcastIn xl ∧ b.sender ≠ q) :
    BSSInv F (xl ++ [act]) (bssStep s act) := by
  have hbcast_eq := broadcastIn_append_none hnone
  exact
    { halted_mem := hhalted
      inFlight_wf := fun m hm => hbcast_eq ▸ hinFlight m hm
      pending_wf := fun q b hb => hbcast_eq ▸ hpending q b hb
      delivered_mem := fun q b hb => hbcast_eq ▸ hinv.delivered_mem q b ((hdeliv q) ▸ hb)
      ts_le_vt := fun q b hb => (hvt q).symm ▸ hinv.ts_le_vt q b ((hdeliv q) ▸ hb)
      delivered_nodup := fun q => (hdeliv q).symm ▸ hinv.delivered_nodup q
      exists_delivered_of_le_vt := fun q r k hk1 hkle =>
        (hdeliv q).symm ▸ hinv.exists_delivered_of_le_vt q r k hk1 ((hvt q) ▸ hkle)
      bcast_sender_bounds := fun b hb =>
        (hvt b.sender).symm ▸ hinv.bcast_sender_bounds b (hbcast_eq ▸ hb)
      bcast_emitted_spec := nonBroadcast_emitted_spec hinv hnone
      same_sender_lt := nonBroadcast_same_sender_lt hinv hnone }

private theorem bssInv_of_validTrace {F : Set P} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F (bssInit P V) xl) :
    BSSInv F xl (bssRun (bssInit P V) xl) := by
  induction xl using List.reverseRecOn with
  | nil => exact bssInv_nil F
  | append_singleton xl act ih =>
    obtain ⟨hv_xl, hen⟩ := (bssValidTrace_append_iff F (bssInit P V) xl act).mp hv
    have hinv := ih hv_xl
    set s := bssRun (bssInit P V) xl with hs_def
    rw [bssRun_append, ← hs_def]
    change BSSInv F (xl ++ [act]) (bssStep s act)
    cases act with
    | broadcast p payload =>
      exact bssInv_step_broadcast hinv hs_def (Finset.Subset.refl _)
        (fun h => hinv.halted_mem p h) (.broadcast p payload) rfl
    | crashBroadcast p dests payload =>
      rcases hen with ⟨hpF, _, hdests⟩
      exact bssInv_step_broadcast hinv hs_def hdests
        (fun _ => hpF) (.crashBroadcast p dests payload) rfl
    | recv m =>
      obtain ⟨hm_bcast, hm_ne⟩ := hinv.inFlight_wf m hen.1
      refine bssInv_of_vt_delivered_eq hinv rfl
        (fun q => by simp [bssStep, bssExecRecv, Function.apply_update (fun _ => BSSProcState.vt)])
        (fun q => by simp [bssStep, bssExecRecv,
          Function.apply_update (fun _ => BSSProcState.delivered)])
        (fun q hq => hinv.halted_mem q (by
          simpa [bssStep, bssExecRecv, Function.apply_update (fun _ => BSSProcState.halted)]
            using hq))
        (fun m' hm' => hinv.inFlight_wf m' (Multiset.mem_of_mem_erase hm'))
        (fun q b hb => ?_)
      rcases eq_or_ne q m.dest with rfl | hq_dest
      · simp only [bssStep, bssExecRecv, Function.update_self, Multiset.mem_cons] at hb
        exact hb.elim (· ▸ ⟨hm_bcast, hm_ne⟩) (hinv.pending_wf _ b)
      · exact hinv.pending_wf q b (by simpa [bssStep, bssExecRecv, hq_dest] using hb)
    | deliver p pkt =>
      rcases hen with ⟨_, hpkt_pend, hdeliv⟩
      have hnone : emittedPacket (bssRun (bssInit P V) xl) (.deliver p pkt) = none := rfl
      have hbcast_eq := broadcastIn_append_none hnone
      refine bssInv_of_append_delivered hinv rfl hbcast_eq.symm.subset
        (hbcast_eq ▸ (hinv.pending_wf p pkt hpkt_pend).1)
        (hinv.halted_mem p)
        (fun m hm => hbcast_eq ▸ hinv.inFlight_wf m hm)
        (fun b hb => hbcast_eq ▸ hinv.pending_wf p b (Multiset.mem_of_mem_erase hb))
        hdeliv.1
        (fun r => by by_cases hrs : r = pkt.sender <;> simp [hrs, hdeliv.1, hdeliv.2])
        (fun b hb => ⟨(hinv.bcast_sender_bounds b (hbcast_eq ▸ hb)).1,
          le_trans (hinv.bcast_sender_bounds b (hbcast_eq ▸ hb)).2
            (bssStep_vt_le s (.deliver p pkt) b.sender b.sender)⟩)
        (nonBroadcast_emitted_spec hinv hnone)
        (nonBroadcast_same_sender_lt hinv hnone)
    | crash p =>
      refine bssInv_of_vt_delivered_eq hinv rfl
        (fun q => by simp [bssStep, bssExecCrash, Function.apply_update (fun _ => BSSProcState.vt)])
        (fun q => by simp [bssStep, bssExecCrash,
          Function.apply_update (fun _ => BSSProcState.delivered)])
        (fun q hq => ?_) hinv.inFlight_wf
        (fun q b hb => hinv.pending_wf q b (by
          simpa [bssStep, bssExecCrash, Function.apply_update (fun _ => BSSProcState.pending)]
            using hb))
      rcases eq_or_ne q p with rfl | hqp
      · exact hen.1
      · exact hinv.halted_mem q (by simpa [bssStep, bssExecCrash, hqp] using hq)
    | stutter =>
      exact bssInv_of_vt_delivered_eq hinv rfl (fun _ => rfl) (fun _ => rfl)
        hinv.halted_mem hinv.inFlight_wf hinv.pending_wf

private theorem bssInv_of_mTr {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) : BSSInv F xl s :=
  let ⟨hv, hs⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  hs ▸ bssInv_of_validTrace hv

/-! ### Integrity, duplicate freedom, and reachable-state vector-clock properties -/

/-- Single-group single-hop `CBCAST` uniform-integrity step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, p. 281 and [HadzilacosToueg1994], §3.1, p. 10 & §3.8, p. 14):
in any execution of `bssLTS F` (for arbitrary `F : Set P`), every packet delivered at any process
`q` (faulty or correct) was broadcast earlier in the trace by `pkt.sender`. -/
theorem bss_integrity {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hdeliv : pkt ∈ (s.proc q).delivered) :
    pkt ∈ BroadcastIn xl :=
  (bssInv_of_mTr hmtr).delivered_mem q pkt hdeliv

/-- Single-group single-hop `CBCAST` duplicate-freedom step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, p. 281 and [HadzilacosToueg1994], §3.1, p. 10 & §3.8, p. 14):
in any reachable state of `bssLTS F` (for arbitrary `F : Set P`), every process `q`'s delivery log
`(s.proc q).delivered` contains no duplicate packets. -/
theorem bss_no_duplicates {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) :
    (s.proc q).delivered.Nodup :=
  (bssInv_of_mTr hmtr).delivered_nodup q

/-- Every packet buffered in `(s.proc q).pending` along a reachable trace was broadcast in `xl`. -/
theorem bss_pending_mem_broadcastIn {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hpend : pkt ∈ (s.proc q).pending) :
    pkt ∈ BroadcastIn xl :=
  (bssInv_of_mTr hmtr).pending_wf q pkt hpend |>.1

/-- Every packet delivered at `q` has vector timestamp bounded by `(s.proc q).vt`. -/
theorem bss_delivered_ts_le_vt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hdeliv : pkt ∈ (s.proc q).delivered) :
    pkt.ts ≤ (s.proc q).vt :=
  (bssInv_of_mTr hmtr).ts_le_vt q pkt hdeliv

/-- If `1 ≤ k ≤ (s.proc q).vt r`, then `q` has delivered a packet from `r` with sender-coordinate
`k`. -/
theorem bss_exists_delivered_of_le_vt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q r : P) {k : ℕ}
    (hk1 : 1 ≤ k) (hkle : k ≤ (s.proc q).vt r) :
    ∃ pkt ∈ (s.proc q).delivered, pkt.sender = r ∧ pkt.ts r = k :=
  (bssInv_of_mTr hmtr).exists_delivered_of_le_vt q r k hk1 hkle

/-! ### Vector-clock characterization and causal delivery order -/

private theorem validTrace_take {F : Set P} {s₀ : BSSState P V} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F s₀ xl) (i : ℕ) :
    bssValidTrace F s₀ (xl.take i) := by
  induction xl generalizing s₀ i with
  | nil => simp [bssValidTrace]
  | cons act xl ih =>
    cases i
    exacts [trivial, ⟨hv.1, ih hv.2 _⟩]

/-- Two packets emitted by the same sender at steps `i` and `j` of a valid trace satisfy
`i < j ↔ b₁.ts < b₂.ts` and `i < j ↔ b₁.ts b₁.sender < b₂.ts b₂.sender`. -/
private theorem same_sender_emit_lt_iff {F : Set P} {xl : List (BSSAction P V)}
    (hinv : BSSInv F xl (bssRun (bssInit P V) xl))
    {i j : ℕ} (hi : i < xl.length) (hj : j < xl.length)
    {b₁ b₂ : Packet P V}
    (hbi : emittedPacket (bssStateAt xl i) xl[i] = some b₁)
    (hbj : emittedPacket (bssStateAt xl j) xl[j] = some b₂)
    (hsend : b₁.sender = b₂.sender) :
    (i < j ↔ b₁.ts < b₂.ts) ∧ (i < j ↔ b₁.ts b₁.sender < b₂.ts b₂.sender) := by
  refine ⟨⟨fun hij => (hinv.same_sender_lt i j hi hj b₁ b₂ hij hbi hbj hsend).1, fun hlt => ?_⟩,
    ⟨fun hij => (hinv.same_sender_lt i j hi hj b₁ b₂ hij hbi hbj hsend).2, fun hlt => ?_⟩⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · cases hbi.symm.trans hbj
      exact (lt_irrefl _ hlt).elim
    · exact absurd hlt (lt_asymm (hinv.same_sender_lt j i hj hi b₂ b₁ hji hbj hbi hsend.symm).1)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · cases hbi.symm.trans hbj
      exact (Nat.lt_irrefl _ hlt).elim
    · exact absurd hlt
        (Nat.lt_asymm (hinv.same_sender_lt j i hj hi b₂ b₁ hji hbj hbi hsend.symm).2)

/-- If `q`'s clock after the prefix `xl.take j` covers the sender coordinate of a broadcast packet,
then `q` had delivered that packet by then. -/
private theorem mem_delivered_take_of_ts_le {F : Set P} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F (bssInit P V) xl) {pkt : Packet P V} (hpkt : pkt ∈ BroadcastIn xl)
    (j : ℕ) {q : P} (hle : pkt.ts pkt.sender ≤ ((bssStateAt xl j).proc q).vt pkt.sender) :
    pkt ∈ ((bssStateAt xl j).proc q).delivered := by
  have hinv := bssInv_of_validTrace hv
  have hinv_j := bssInv_of_validTrace (validTrace_take hv j)
  obtain ⟨b, hb, hs, ht⟩ :=
    hinv_j.exists_delivered_of_le_vt q _ _ (hinv.bcast_sender_bounds pkt hpkt).1 hle
  obtain ⟨i, hi, hbi⟩ := broadcastIn_take_subset xl j (hinv_j.delivered_mem q b hb)
  obtain ⟨i', hi', hpi⟩ := hpkt
  have hlt_iff := (same_sender_emit_lt_iff hinv hi hi' hbi hpi hs).2
  have hgt_iff := (same_sender_emit_lt_iff hinv hi' hi hpi hbi hs.symm).2
  have heq : i = i' := by
    rcases lt_trichotomy i i' with h | rfl | h
    · exact ((hlt_iff.mp h).ne (hs.symm ▸ ht)).elim
    · rfl
    · exact ((hgt_iff.mp h).ne' (hs.symm ▸ ht)).elim
  subst heq
  cases hbi.symm.trans hpi
  exact hb

/-- If `q`'s current vector clock covers the sender coordinate of a broadcast packet `pkt`, then `q`
has already delivered `pkt`. -/
theorem bss_mem_delivered_of_ts_le {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) {pkt : Packet P V} (hpkt : pkt ∈ BroadcastIn xl)
    {q : P} (hle : pkt.ts pkt.sender ≤ (s.proc q).vt pkt.sender) :
    pkt ∈ (s.proc q).delivered := by
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  exact bssStateAt_length xl ▸
    mem_delivered_take_of_ts_le hv hpkt xl.length (bssStateAt_length xl ▸ hle)

private theorem same_sender_coord_lt_of_ts_lt {F : Set P} {xl : List (BSSAction P V)}
    (hinv : BSSInv F xl (bssRun (bssInit P V) xl)) {b₁ b₂ : Packet P V}
    (hb₁ : b₁ ∈ BroadcastIn xl) (hb₂ : b₂ ∈ BroadcastIn xl)
    (hsend : b₁.sender = b₂.sender) (hlt : b₁.ts < b₂.ts) :
    b₁.ts b₁.sender < b₂.ts b₂.sender := by
  obtain ⟨i, hi, hbi⟩ := hb₁
  obtain ⟨j, hj, hbj⟩ := hb₂
  have hiff := same_sender_emit_lt_iff hinv hi hj hbi hbj hsend
  exact hiff.2.mp (hiff.1.mpr hlt)

private theorem causalStep_ts_lt {F : Set P} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F (bssInit P V) xl) {b₁ b₂ : Packet P V}
    (hstep : CausalStep xl b₁ b₂) : b₁.ts < b₂.ts := by
  have hinv := bssInv_of_validTrace hv
  rcases hstep with ⟨i, j, hi, hj, hij, hbi, hbj, hsend⟩ | ⟨_, j, hj, hbj, hdel⟩
  · exact (hinv.same_sender_lt i j hi hj b₁ b₂ hij hbi hbj hsend).1
  · exact lt_of_le_of_lt ((bssInv_of_validTrace (validTrace_take hv j)).ts_le_vt _ b₁ hdel)
      (hinv.bcast_emitted_spec j hj b₂ hbj ▸ lt_update_self_iff.mpr (Nat.lt_succ_self _))

/-- Vector-clock causal-precedence characterization for single-group single-hop `CBCAST` (toward
#7297, after [BirmanSchiperStephenson1991], §4.3, p. 280): along any execution of `bssLTS F`, for
any two broadcast packets `b₁, b₂ ∈ BroadcastIn xl`, `b₁` causally precedes `b₂` iff
`b₁.ts < b₂.ts`. -/
theorem bss_causalPrec_iff_ts_lt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s)
    {b₁ b₂ : Packet P V} (hb₁ : b₁ ∈ BroadcastIn xl) (hb₂ : b₂ ∈ BroadcastIn xl) :
    CausalPrec xl b₁ b₂ ↔ b₁.ts < b₂.ts := by
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  have hinv := bssInv_of_validTrace hv
  refine ⟨fun hprec => ?_, fun hlt => ?_⟩
  · simpa only [Relation.transGen_eq_self] using
      Relation.TransGen.lift (r := CausalStep xl) (p := (· < ·)) Packet.ts
        (fun _ _ hstep => causalStep_ts_lt hv hstep) b₁ b₂ hprec
  obtain ⟨j, hj, hbj⟩ := hb₂
  by_cases hsend : b₁.sender = b₂.sender
  · obtain ⟨i, hi, hbi⟩ := hb₁
    exact .single (Or.inl ⟨i, j, hi, hj,
      (same_sender_emit_lt_iff hinv hi hj hbi hbj hsend).1.mpr hlt, hbi, hbj, hsend⟩)
  refine .single (Or.inr ⟨hb₁, j, hj, hbj, mem_delivered_take_of_ts_le hv hb₁ j ?_⟩)
  have h := hlt.le b₁.sender
  rwa [hinv.bcast_emitted_spec j hj b₂ hbj, bssNextTimestamp, Function.update_of_ne hsend] at h

private theorem local_bcast_ts_le_vt {F : Set P} {xl : List (BSSAction P V)}
    (hinv : BSSInv F xl (bssRun (bssInit P V) xl)) {k : ℕ} (hk_lt_len : k < xl.length)
    {q : P} {payload : V} {b₁ : Packet P V} (hb₁ : b₁ ∈ BroadcastIn xl)
    (hts_lt : b₁.ts < (bssBroadcastPacket (bssStateAt xl k) q payload).ts)
    (hemit_k : emittedPacket (bssStateAt xl k) xl[k] =
      some (bssBroadcastPacket (bssStateAt xl k) q payload)) :
    b₁.ts b₁.sender ≤ ((bssStateAt xl k).proc q).vt b₁.sender := by
  by_cases hsend : b₁.sender = q
  · have hlt_coord :=
      same_sender_coord_lt_of_ts_lt hinv hb₁ ⟨k, hk_lt_len, hemit_k⟩ hsend hts_lt
    simp only [hsend, bssBroadcastPacket, bssNextTimestamp, Function.update_self] at hlt_coord ⊢
    omega
  · simpa [bssBroadcastPacket, bssNextTimestamp, Function.update_of_ne hsend] using
      (le_of_lt hts_lt) b₁.sender

/-- Single-group single-hop `CBCAST` uniform causal-delivery step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, Safety, p. 282 and [HadzilacosToueg1994], §3.3 & §3.8, pp. 11,
15): in any execution of `bssLTS F` (for arbitrary `F : Set P`), if `b₁` causally precedes `b₂`
(`CausalPrec xl b₁ b₂`), then at every process `q : P` (faulty or correct) that has delivered `b₂`,
`b₁` has already been delivered at `q` strictly prior to `b₂`. -/
theorem bss_causal_delivery {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s)
    {b₁ b₂ : Packet P V} (hb₁ : b₁ ∈ BroadcastIn xl) (hb₂ : b₂ ∈ BroadcastIn xl)
    (hprec : CausalPrec xl b₁ b₂) (q : P) (hdel₂ : b₂ ∈ (s.proc q).delivered) :
    b₁ ∈ (s.proc q).delivered ∧
      (s.proc q).delivered.idxOf b₁ < (s.proc q).delivered.idxOf b₂ := by
  have hts_lt : b₁.ts < b₂.ts := (bss_causalPrec_iff_ts_lt hmtr hb₁ hb₂).mp hprec
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  have hinv := bssInv_of_validTrace hv
  have hex : ∃ m, m ≤ xl.length ∧ b₂ ∈ ((bssStateAt xl m).proc q).delivered :=
    ⟨xl.length, le_rfl, by rwa [bssStateAt_length]⟩
  obtain ⟨hm_le, hm_del₂⟩ := Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_add_one_of_ne_zero fun h => by
    rw [h] at hm_del₂
    simp [bssStateAt, bssRun, bssInit] at hm_del₂
  have hk_lt_len : k < xl.length := by omega
  have hnot_del₂_k : b₂ ∉ ((bssStateAt xl k).proc q).delivered := fun h =>
    Nat.find_min hex (by omega : k < Nat.find hex) ⟨by omega, h⟩
  have htake : xl.take (k + 1) = xl.take k ++ [xl[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt_len, Option.toList_some]
  have hen_k : BSSEnabled F (bssStateAt xl k) xl[k] :=
    ((bssValidTrace_append_iff F _ _ _).mp (htake ▸ validTrace_take hv (k + 1))).2
  replace hm_del₂ : b₂ ∈ ((bssStep (bssStateAt xl k) xl[k]).proc q).delivered := by
    rw [hk] at hm_del₂
    simpa only [bssStateAt, htake, bssRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using hm_del₂
  have hb₁_k : b₁ ∈ ((bssStateAt xl k).proc q).delivered := by
    refine mem_delivered_take_of_ts_le hv hb₁ k ?_
    cases hp : xl[k] with
    | broadcast p payload | crashBroadcast p _ payload =>
      rw [hp] at hm_del₂
      rcases eq_or_ne p q with rfl | hpq
      · obtain rfl : b₂ = bssBroadcastPacket (bssStateAt xl k) p payload := by
          simpa [bssStep, bssExecBroadcast, bssExecCrashBroadcast, hnot_del₂_k] using hm_del₂
        exact local_bcast_ts_le_vt hinv hk_lt_len hb₁ hts_lt (by simp [hp, emittedPacket])
      · simp [bssStep, bssExecBroadcast, bssExecCrashBroadcast, Function.update_of_ne hpq.symm,
          hnot_del₂_k] at hm_del₂
    | deliver p pkt =>
      rw [hp] at hm_del₂ hen_k
      rcases eq_or_ne p q with rfl | hpq
      · obtain rfl : b₂ = pkt := by simpa [bssStep, bssExecDeliver, hnot_del₂_k] using hm_del₂
        obtain ⟨-, -, hts_eq, hts_other⟩ := hen_k
        rcases eq_or_ne b₁.sender b₂.sender with hsend | hsend
        · have := same_sender_coord_lt_of_ts_lt hinv hb₁ hb₂ hsend hts_lt
          rw [hsend] at this ⊢
          omega
        · exact (hts_lt.le b₁.sender).trans (hts_other b₁.sender hsend)
      · simp [bssStep, bssExecDeliver, Function.update_of_ne hpq.symm, hnot_del₂_k] at hm_del₂
    | recv _ | crash _ | stutter =>
      rw [hp] at hm_del₂
      exact (hnot_del₂_k (by
        simpa only [bssStep, bssExecRecv, bssExecCrash, Function.update_eq_self,
          Function.apply_update (fun _ => BSSProcState.delivered)] using hm_del₂)).elim
  obtain ⟨tail, hl_eq⟩ : ((bssStateAt xl k).proc q).delivered <+:
      ((bssRun (bssInit P V) xl).proc q).delivered := by
    simpa only [bssStateAt, ← bssRun_append, List.take_append_drop] using
      bssRun_delivered_prefix (bssStateAt xl k) (xl.drop k) q
  rw [← hl_eq, List.idxOf_append_of_mem hb₁_k, List.idxOf_append_of_notMem hnot_del₂_k]
  exact ⟨List.mem_append_left _ hb₁_k,
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb₁_k) (Nat.le_add_right _ _)⟩

end Invariants

end Cslib.Distributed.CausalBroadcast
