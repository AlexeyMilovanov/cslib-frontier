/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit

/-!
# Separating register transitions from memory replay

For a public RAM tick, a claimed load word supplies the only memory information used
by the register and program-counter transition. Non-load ticks require a zero claim.
The read and write probes are then checked in chronological order, or equivalently
by an address-sorted memory verifier.

## Main definitions

* `Registers` and `Result` omit memory. `tick` uses a claim for a possible read.
* `localRun` collects a `Report`. `checked` and `circuitChecked` verify its probes.

## Main results

* `tick_correct` recovers one machine transition. `record_eq_run` recovers the full run.
* `run_iff_unique_claims` characterizes successful
  runs by a unique accepted list of claims.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace

variable {B : Basis} {r : ℕ}

/-- A local machine state, containing the program counter and the register file. -/
@[ext] structure Registers (r : ℕ) where
  /-- Index of the next instruction. -/
  pc : ℕ
  /-- The current words in the named registers. -/
  regs : Fin r → ℕ

/-- Restore a full RAM state by attaching its current memory to the local row. -/
@[expose] def Registers.attach (s : Registers r) (m : ℕ → ℕ) : State r := ⟨s.pc, s.regs, m⟩

/-- A register transition either supplies a new local state, halts, or faults. -/
inductive Result (r : ℕ) where
  /-- Continue in the indicated local state. -/
  | next (s : Registers r)
  /-- Halt with the indicated value. -/
  | halt (v : ℕ)
  /-- No successful transition. -/
  | fault

/-- Retain the program counter and registers of a native outcome. -/
@[expose] def forget : Outcome r → Result r
  | .next s => .next ⟨s.pc, s.data.regs⟩
  | .halt v => .halt v
  | .fault => .fault

/-- Reattach memory to a continuing result and preserve a terminal outcome. -/
@[expose] def restore (m : ℕ → ℕ) : Result r → Outcome r
  | .next s => .next (s.attach m)
  | .halt v => .halt v
  | .fault => .fault

/-- Local transition on a claimed read. Control and checked word operations use the
ordinary native instruction semantics; a load sees the claim. -/
@[expose] def tick (w : ℕ) (p : Program B r) (s : Registers r) (claim : ℕ) : Result r :=
  forget (step w p (s.attach fun _ => claim))

/-- The single addressed load, if the current instruction reads memory. -/
@[expose] def loadAddress (p : Program B r) (s : Registers r) : Option ℕ :=
  match p[s.pc]? with
  | some (.op (.load _ a)) => some (s.regs a)
  | _ => none

/-- The uniquely forced load claim, zero on a tick with no load. -/
@[expose] def readWord (p : Program B r) (s : Registers r) (m : ℕ → ℕ) : ℕ :=
  ((loadAddress p s).map m).getD 0

/-- The forced read slot is a word when the initial memory contains words. -/
theorem readWord_fits (w : ℕ) (p : Program B r) (s : Registers r) (m : ℕ → ℕ)
    (hm : ∀ a, Fits w (m a)) : Fits w (readWord p s m) := by
  unfold readWord
  cases loadAddress p s with
  | none => exact Nat.two_pow_pos w
  | some a => exact hm a

/-- If a non-load slot is zero, a memory returning its guessed word everywhere
produces exactly that guess as its native local input. -/
theorem readWord_const (p : Program B r) (s : Registers r) (q : ℕ)
    (h : (loadAddress p s).isSome ∨ q = 0) : readWord p s (fun _ => q) = q := by
  unfold readWord
  cases ha : loadAddress p s <;> simp_all

/-- The probe exposed by a local instruction, including the claimed word for a load. -/
@[expose] def probes (p : Program B r) (s : Registers r) (claim : ℕ) : List Probe :=
  match p[s.pc]? with
  | some (.op o) => o.probes (s.attach (fun _ => claim)).data
  | _ => []

/-- A native register tick emits at most one memory probe. -/
theorem probes_length (p : Program B r) (s : Registers r) (q : ℕ) : (probes p s q).length ≤ 1 := by
  cases h : p[s.pc]? with
  | none => simp [probes, h]
  | some i =>
    cases i with
    | op o => cases o <;> simp [probes, h, Op.probes]
    | jump | branch | halt | rand => simp [probes, h]

/-- Memory after the write of this tick, or the same memory when it makes no write. -/
@[expose] def memoryAfter (p : Program B r) (s : Registers r) (m : ℕ → ℕ) : ℕ → ℕ :=
  match p[s.pc]? with
  | some (.op (.store a v)) => Function.update m (s.regs a) (s.regs v)
  | _ => m

/-- Canonicality on non-loads and replay of the one local probe force the precise native
read value and next memory. This includes arbitrary bases and zero registers. -/
theorem replay_tick (p : Program B r) (s : Registers r) (m : ℕ → ℕ) (q : ℕ) :
    (if (loadAddress p s).isSome ∨ q = 0 then Probe.replayMemory (probes p s q) m else none) =
      if q = readWord p s m then some (memoryAfter p s m) else none := by
  cases hh : p[s.pc]? with
  | none => simp [loadAddress, probes, readWord, memoryAfter, hh, Probe.replayMemory]
  | some ins =>
    cases ins with
    | op o =>
      cases o <;> simp [loadAddress, probes, readWord, memoryAfter, hh, Op.probes,
        Registers.attach, Probe.replayMemory, eq_comm]
    | jump | branch | halt | rand =>
      simp [loadAddress, probes, readWord, memoryAfter, hh, Probe.replayMemory]

/-- The local transition with the forced read word restores exactly the native next state,
halt value, or fault, including every checked arithmetic operation. -/
theorem tick_correct (w : ℕ) (p : Program B r) (s : Registers r) (m : ℕ → ℕ) :
    restore (memoryAfter p s m) (tick w p s (readWord p s m)) = step w p (s.attach m) := by
  cases hh : p[s.pc]? with
  | none => simp [tick, step, Registers.attach, hh, forget, restore]
  | some ins =>
    cases ins with
    | jump | halt | rand =>
      simp [tick, step, Registers.attach, hh, forget, restore, memoryAfter]
    | branch c t =>
      cases c <;> simp [tick, step, Registers.attach, hh, forget, restore, memoryAfter]
    | op o =>
      cases o with
      | copy | load | store =>
        simp [tick, step, Registers.attach, hh, forget, restore, memoryAfter, readWord,
          loadAddress, Data.set, Data.write]
      | const d v =>
        by_cases h : Fits w v <;>
          simp [tick, step, Registers.attach, hh, Data.put, h, forget, restore, memoryAfter,
            Data.set]
      | alu f d args =>
        cases hv : B.interp w f (s.regs ∘ args) with
        | none => simp [tick, step, Registers.attach, hh, hv, forget, restore]
        | some v =>
          by_cases h : Fits w v <;>
            simp [tick, step, Registers.attach, hh, hv, Data.put, h, forget, restore,
              memoryAfter, Data.set]

/-- A successful checked execution, retaining its charged ticks and chronological probes. -/
structure Report where
  /-- Word returned by the halt instruction. -/
  output : ℕ
  /-- Number of instructions, including the halt and excluding padding. -/
  ticks : ℕ
  /-- Chronological memory accesses made by the local register transitions. -/
  log : List Probe
  deriving DecidableEq

/-- Charge one instruction and prepend its chronological probes to the remaining report. -/
@[expose] def charge (ps : List Probe) (r : Report) : Report := ⟨r.output, r.ticks + 1, ps ++ r.log⟩

/-- Check local transitions with one claimed load slot per tick. A halt permits exactly
one padded suffix, and an unused load slot must be zero. -/
@[expose] def localRun (w : ℕ) (p : Program B r) : List ℕ → Registers r → Option Report
  | [], _ => none
  | q :: qs, s =>
    if (loadAddress p s).isSome ∨ q = 0 then
      (match tick w p s q with
      | .next t => localRun w p qs t
      | .halt v => if qs = List.replicate qs.length 0 then some (Report.mk v 0 []) else none
      | .fault => none).map (charge (probes p s q))
    else none

/-- A successful local transcript charges the current instruction and preserves the
remaining duration on a continuing tick. -/
theorem localRun_cons_ticks (w : ℕ) (p : Program B r) (q : ℕ) (qs : List ℕ) (s : Registers r)
    (z : Report) (h : localRun w p (q :: qs) s = some z) :
    match tick w p s q with
    | .next t => ∃ y, localRun w p qs t = some y ∧ z.ticks = y.ticks + 1
    | .halt _ => z.ticks = 1
    | .fault => False := by
  rw [localRun] at h
  split at h
  · cases ht : tick w p s q with
    | fault => simp [ht] at h
    | halt v =>
      by_cases hpad : qs = List.replicate qs.length 0
      · simp only [ht, ite_eq_left hpad, Option.map_some, Option.some.injEq] at h
        subst z; rfl
      · simp only [ht, ite_eq_right hpad, Option.map_none] at h
        cases h
    | next t =>
      cases hr : localRun w p qs t with
      | none => simp [ht, hr] at h
      | some y =>
        simp only [ht, hr, Option.map_some, Option.some.injEq] at h
        subst z
        exact ⟨y, hr, rfl⟩
  · contradiction

/-- A successful local trace cannot outlast its supplied clock slots. -/
theorem ticks_le_length (w : ℕ) (p : Program B r) (qs : List ℕ) (s : Registers r) (z : Report)
    (h : localRun w p qs s = some z) : z.ticks ≤ qs.length := by
  induction qs generalizing s z with
  | nil => simp [localRun] at h
  | cons q qs ih =>
    have ht := localRun_cons_ticks _ _ _ _ _ _ h
    cases hstep : tick w p s q with
    | fault => simp [hstep] at ht
    | halt v => have htime : z.ticks = 1 := by simpa only [hstep] using ht
                simp [htime]
    | next t =>
      rw [hstep] at ht
      obtain ⟨y, hy, htime⟩ := ht
      simpa only [htime, List.length_cons, Nat.add_le_add_iff_right] using ih t y hy

/-- Replay the log once, after checking the complete local register and control trace. -/
@[expose] def checked (m : ℕ → ℕ) (r : Option Report) : Option Report :=
  r.bind fun t => if (Probe.replayMemory t.log m).isSome then some t else none

private theorem checked_charge (m : ℕ → ℕ) (ps : List Probe) (o : Option Report) :
    checked m (o.map (charge ps)) =
      (Probe.replayMemory ps m).bind fun m' => (checked m' o).map (charge ps) := by
  cases o with
  | none => simp [checked]
  | some o =>
    simp only [checked, Option.map_some, Option.bind_some, charge, Probe.replayMemory_append]
    cases Probe.replayMemory ps m <;> simp [apply_ite (Option.map _), charge]

/-- The load words actually supplied in the native execution, padded with zeros after
a halt or fault. -/
@[expose] def claims (w : ℕ) (p : Program B r) : ℕ → Registers r → (ℕ → ℕ) → List ℕ
  | 0, _, _ => []
  | n + 1, s, m =>
    let q := readWord p s m
    q :: match tick w p s q with
      | .next t => claims w p n t (memoryAfter p s m)
      | _ => List.replicate n 0

@[simp] theorem length_claims (w : ℕ) (p : Program B r) (n : ℕ) (s : Registers r) (m : ℕ → ℕ) :
    (claims w p n s m).length = n := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    simp only [claims, List.length_cons]
    split <;> simp [ih]

/-- The native execution with its memory probes recorded and its instruction bound enforced. -/
@[expose] def record (w : ℕ) (p : Program B r) : ℕ → Registers r → (ℕ → ℕ) → Option Report
  | 0, _, _ => none
  | n + 1, s, m =>
    let q := readWord p s m
    (match tick w p s q with
    | .next t => record w p n t (memoryAfter p s m)
    | .halt v => some (Report.mk v 0 [])
    | .fault => none).map (charge (probes p s q))

/-- Forgetting the probe log recovers precisely the ordinary RAM interpreter, including
the halt instruction's charge and rejection on timeout or fault. -/
theorem record_eq_run (w : ℕ) (p : Program B r) (n : ℕ) (s : Registers r) (m : ℕ → ℕ) :
    (record w p n s m).map (fun t => (t.output, t.ticks)) = run w p n (s.attach m) := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ← tick_correct]
    cases h : tick w p s (readWord p s m) with
    | fault | halt => simp [restore, record, h, charge]
    | next t =>
      simp only [restore, record, h, Option.map_map]
      rw [← ih t (memoryAfter p s m), Option.map_map]
      rfl

/-- Checking guessed register transitions and replaying just their memory log accepts
exactly the forced native transcript under the cap. Wrong and unused claims have no
successful extension. -/
theorem checked_localRun (w : ℕ) (p : Program B r) (qs : List ℕ) (s : Registers r) (m : ℕ → ℕ) :
    checked m (localRun w p qs s) =
      if qs = claims w p qs.length s m then record w p qs.length s m else none := by
  induction qs generalizing s m with
  | nil => rfl
  | cons q qs ih =>
    let ps := probes p s q
    let rest : Option Report := match tick w p s q with
      | .next t => localRun w p qs t
      | .halt v => if qs = List.replicate qs.length 0 then some (Report.mk v 0 []) else none
      | .fault => none
    have hhead : checked m (localRun w p (q :: qs) s) =
        (if (loadAddress p s).isSome ∨ q = 0 then Probe.replayMemory ps m else none).bind
          (fun m' => (checked m' rest).map (charge ps)) := by
      by_cases h : (loadAddress p s).isSome ∨ q = 0
      · simpa only [localRun, ite_eq_left h, rest, ps] using checked_charge m ps rest
      · simp [localRun, h, checked]
    rw [hhead, show (if (loadAddress p s).isSome ∨ q = 0 then Probe.replayMemory ps m else none)
      = _ from replay_tick p s m q]
    by_cases hq : q = readWord p s m
    · subst q
      simp only [ite_true, Option.bind_some, List.length_cons, claims, List.cons.injEq,
        true_and, record, ps, rest]
      cases ht : tick w p s (readWord p s m) with
      | fault => simp [checked]
      | halt v =>
        by_cases h : qs = List.replicate qs.length 0
        · simp only [ite_eq_left h, checked, Option.bind_some, Probe.replayMemory,
            Option.isSome_some, ite_true]
        · simp only [ite_eq_right h, checked, Option.bind_none, Option.map_none]
      | next t =>
        rw [ih]
        split_ifs <;> rfl
    · simp [hq, claims]

/-- A native run with a given output and duration has exactly one fixed-length assignment
of load slots passing both its local transitions and memory replay. -/
theorem run_iff_unique_claims (w : ℕ) (p : Program B r) (n : ℕ) (s : Registers r) (m : ℕ → ℕ)
    (v t : ℕ) :
    run w p n (s.attach m) = some (v, t) ↔
      ∃! qs : List ℕ, qs.length = n ∧
        (checked m (localRun w p qs s)).map (fun z => (z.output, z.ticks)) = some (v, t) := by
  rw [← record_eq_run]
  constructor
  · intro h
    refine ⟨claims w p n s m, ⟨length_claims .., ?_⟩, ?_⟩
    · simpa [checked_localRun] using h
    · rintro qs ⟨hlen, hq⟩
      rw [checked_localRun, hlen] at hq
      split at hq <;> simp_all
  · rintro ⟨qs, ⟨hlen, hq⟩, _⟩
    rw [checked_localRun, hlen] at hq
    split at hq <;> simp_all

/-- The native probe address and observed word fit whenever the current data fit. -/
theorem probes_bounded (w : ℕ) (p : Program B r) (s : Registers r) (m : ℕ → ℕ)
    (hs : (s.attach m).data.Bounded w) :
    ∀ z ∈ probes p s (readWord p s m), Fits w z.address ∧ Fits w z.value := by
  cases hh : p[s.pc]? with
  | none => simp [probes, hh]
  | some ins =>
    cases ins with
    | op o =>
      cases o <;> simp only [probes, readWord, loadAddress, hh, Op.probes, Registers.attach,
        Probe.address, Probe.value, List.mem_singleton, forall_eq, List.not_mem_nil,
        false_implies, implies_true] <;> constructor <;> first | exact hs.1 _ | exact hs.2 _
    | jump | branch | halt | rand => simp [probes, hh]

/-- Every native probe has word-sized address and value. -/
theorem record_log_bounded (w : ℕ) (p : Program B r) (n : ℕ) (s : Registers r) (m : ℕ → ℕ)
    (hs : (s.attach m).data.Bounded w) (z : Report) (hz : record w p n s m = some z) :
    ∀ a ∈ z.log, Fits w a.address ∧ Fits w a.value := by
  induction n generalizing s m z with
  | zero => simp [record] at hz
  | succ n ih =>
    rw [record] at hz
    have hp := probes_bounded w p s m hs
    cases ht : tick w p s (readWord p s m) with
    | fault => simp [ht] at hz
    | halt v => simp [ht] at hz; subst z; simpa [charge] using hp
    | next t =>
      have hstep := (tick_correct w p s m).symm
      rw [ht] at hstep
      have hn : Next w p (s.attach m) (t.attach (memoryAfter p s m)) := hstep
      have hb := hn.bounded hs
      cases h : record w p n t (memoryAfter p s m) with
      | none => simp [ht, h] at hz
      | some y =>
        simp only [ht, h, Option.map_some, Option.some.injEq] at hz
        subst z
        intro a ha
        exact (List.mem_append.mp ha).elim (hp a) (ih _ _ hb y h a)

open Circuits.Boolean Probe

/-- Check word widths and evaluate the fixed Boolean memory verifier on generated probes. -/
@[expose] def circuitChecked (w : ℕ) (m : ℕ → ℕ) (o : Option Report) : Option Report :=
  o.bind fun z =>
    let d := Nat.clog 2 z.log.length
    if z.log.all (fun t => decide (Fits w t.address ∧ Fits w t.value)) &&
        (traceCheck d w w).eval interpretation (traceInput d w w (paddedRows z.log m) m) 0
      then some z else none

/-- A successful Boolean memory check returns the original locally generated report. -/
theorem eq_some_of_circuitChecked (w : ℕ) (m : ℕ → ℕ) (o : Option Report) (z : Report)
    (h : circuitChecked w m o = some z) : o = some z := by
  cases o with
  | none => simp [circuitChecked] at h
  | some y =>
    simp only [circuitChecked, Option.bind_some] at h
    split at h
    · exact h
    · contradiction

private theorem circuitChecked_eq_filter (w : ℕ) (m : ℕ → ℕ) (hm : ∀ a, Fits w (m a))
    (o : Option Report) :
    circuitChecked w m o = (checked m o).filter
      (fun z => z.log.all fun t => decide (Fits w t.address ∧ Fits w t.value)) := by
  cases o with
  | none => rfl
  | some z =>
    by_cases h : ∀ t ∈ z.log, Fits w t.address ∧ Fits w t.value
    · have hall : z.log.all (fun t => decide (Fits w t.address ∧ Fits w t.value)) = true := by
        simpa using h
      have he := eval_traceCheck_padded w w z.log m (fun t ht => (h t ht).1)
        (fun t ht => (h t ht).2) (fun t _ => hm _) (hm 0)
      simp only [circuitChecked, checked, Option.bind_some, hall, Bool.true_and]
      by_cases hr : (replayMemory z.log m).isSome
      · simp only [ite_eq_left (he.mpr hr), ite_eq_left hr, Option.filter_some, hall, ite_true]
      · simp only [ite_eq_right (mt he.mp hr), ite_eq_right hr, Option.filter_none]
    · have hall : z.log.all (fun t => decide (Fits w t.address ∧ Fits w t.value)) = false := by
        simpa using h
      simp only [circuitChecked, checked, Option.bind_some, hall, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      split <;> simp only [Option.filter_some, hall, Bool.false_eq_true, ↓reduceIte,
        Option.filter_none]

/-- With bounded initial words, the fixed sorter and adjacent-read gates give exactly the
native replay verdict for every assignment of public load slots. -/
theorem circuitChecked_localRun (w : ℕ) (p : Program B r) (qs : List ℕ) (s : Registers r)
    (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    circuitChecked w m (localRun w p qs s) = checked m (localRun w p qs s) := by
  rw [circuitChecked_eq_filter w m hs.2, checked_localRun]
  split
  · cases h : record w p qs.length s m with
    | none => rfl
    | some z =>
      apply Option.filter_some_pos
      simpa using record_log_bounded w p qs.length s m hs z h
  · rfl

end Cslib.WordRAM.RegisterTrace
