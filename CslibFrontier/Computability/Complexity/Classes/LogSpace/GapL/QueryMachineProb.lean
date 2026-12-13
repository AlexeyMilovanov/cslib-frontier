/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fair-coin acceptance probability of compiled query machines

Relates the abstract fair-coin acceptance probability `Cslib.Complexity.nqmProb` of a halting
binary-choice `Turing.NondeterministicQueryMachine` to the exact rational acceptance ratio
`acceptCoins / 2 ^ fuel` of the compiled native fair-coin Turing machine `Native.table`.

## Main definitions

* `Cslib.Complexity.nqmProb`: fair-coin acceptance probability of a `NondeterministicQueryMachine`
  within a given step fuel.

## Main results

* `Cslib.Complexity.nqmProb_of_halted`: a halted state evaluates immediately to `1` or `0`.
* `Cslib.Complexity.nqmProb_succ_of_not_halted`: one fair-coin branching step averages the two
  successor probabilities.
* `Cslib.Complexity.table_acceptCoins_ratio`: for compiled `Routines`, the native fair-coin
  acceptance ratio of `Native.table` equals `nqmProb` at any halting clock.

## Implementation notes

* Deterministic phases of `Native.table` (`.init`, `.pass b`, `.check`, `.finish`) ignore their
  fair coin bit (`acceptCoinsFrom_det_step`), so running paths along deterministic subroutines
  preserve the acceptance ratio exactly (`acceptCoinsFrom_det_path`).
* Only `.choose` steps split probability `1/2` / `1/2` across `b = false` and `b = true`,
  matching the recursion of `nqmProb` step by step (`table_boundary_ratio`).
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
  _root_.Turing.NondeterministicQueryMachine

/-! ### Abstract query-machine acceptance probability -/

/-- Acceptance probability of a binary-choice query machine from state `s` within `fuel` steps. -/
@[expose] def nqmProb {σ : Type*} (Q : NondeterministicQueryMachine σ) (input : List Bool) :
    σ → ℕ → ℚ
  | s, 0 => if Q.accept s then 1 else 0
  | s, fuel + 1 =>
    if Q.halted s then (if Q.accept s then 1 else 0)
    else (nqmProb Q input (Q.step input s false) fuel +
      nqmProb Q input (Q.step input s true) fuel) / 2

/-- A halted query-machine state evaluates immediately to `1` (accepting) or `0` (rejecting). -/
theorem nqmProb_of_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = true) (fuel : ℕ) :
    nqmProb Q input s fuel = if Q.accept s then 1 else 0 := by
  cases fuel <;> simp [nqmProb, hh]

/-- A non-halted query-machine state averages the acceptance probabilities of its two branches. -/
theorem nqmProb_succ_of_not_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = false) (fuel : ℕ) :
    nqmProb Q input s (fuel + 1) =
      (nqmProb Q input (Q.step input s false) fuel +
        nqmProb Q input (Q.step input s true) fuel) / 2 := by
  simp [nqmProb, hh]

/-! ### Coin-string acceptance counts from arbitrary configurations -/

section CoinCounts

variable {k : ℕ} {State : Type} {input : List Bool}

/-- Every coin string of length `m` halts `P` from configuration `c`. -/
private def RunsInTimeFrom (P : MultiTapePTM k Bool State)
    (c : Cfg k Bool State input) (m : ℕ) : Prop :=
  ∀ w : List Bool, w.length = m → (P.stepCoins w c).Halted

private theorem runsInTimeFrom_step (P : MultiTapePTM k Bool State)
    {c : Cfg k Bool State input} {m : ℕ}
    (hr : RunsInTimeFrom P c (m + 1)) (b : Bool) :
    RunsInTimeFrom P ((P.withCoin b).toTM.step c) m := by
  intro w hw
  have h := hr (b :: w) (by simp [hw])
  rwa [MultiTapePTM.stepCoins_cons] at h

private theorem acceptCoinsFrom_det_step (P : MultiTapePTM k Bool State)
    {c c' : Cfg k Bool State input} {m : ℕ}
    (hstep : ∀ b, (P.withCoin b).toTM.step c = c') :
    (acceptCoinsFrom P c (m + 1) : ℚ) / 2 ^ (m + 1) = (acceptCoinsFrom P c' m : ℚ) / 2 ^ m := by
  rw [acceptCoinsFrom_succ, hstep false, hstep true, Nat.cast_add, pow_succ']
  have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [hne]
  ring

private theorem acceptCoinsFrom_det_path {S NS : Type}
    (P : MultiTapePTM k Bool NS) (D : MultiTapeTM k Bool S)
    (φ : Option S → Option NS) (hφ_some : ∀ s : S, φ (some s) ≠ none)
    (hstep : ∀ (c : Cfg k Bool S input), ¬c.Halted → ∀ b,
      (P.withCoin b).toTM.step (c.mapState φ) = (D.step c).mapState φ)
    (q : RelSeries (D.runningStepRel input)) {m : ℕ}
    (hr : RunsInTimeFrom P (q.head.mapState φ) m) :
    q.length ≤ m ∧ RunsInTimeFrom P (q.last.mapState φ) (m - q.length) ∧
      (acceptCoinsFrom P (q.head.mapState φ) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom P (q.last.mapState φ) (m - q.length) : ℚ) / 2 ^ (m - q.length) := by
  induction hlen : q.length generalizing q m with
  | zero =>
    have hql : q.last = q.head := by
      simp only [RelSeries.last, RelSeries.head]
      exact congrArg q (Fin.ext (by simp [hlen]))
    rw [hql, Nat.sub_zero]
    exact ⟨Nat.zero_le m, hr, rfl⟩
  | succ L ih =>
    have hpos : 0 < q.length := by omega
    have hs0 := q.step ⟨0, hpos⟩
    have hlive : ¬q.head.Halted := hs0.1
    have hlive_map : ¬(q.head.mapState φ).Halted := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hlive
      change φ q.head.state ≠ none
      rw [hs]
      exact hφ_some s
    cases m with
    | zero => exact absurd (hr [] rfl) hlive_map
    | succ m' =>
      have hq1 : q ⟨1, by omega⟩ = D.step q.head := (MultiTapeTM.step_iff.mp hs0.2).symm
      have hdet : ∀ b, (P.withCoin b).toTM.step (q.head.mapState φ) =
          (q ⟨1, by omega⟩).mapState φ := fun b => by rw [hstep q.head hlive b, ← hq1]
      have hratio1 := acceptCoinsFrom_det_step P (m := m') hdet
      have hr1 : RunsInTimeFrom P ((q ⟨1, by omega⟩).mapState φ) m' := by
        simpa only [hdet false] using runsInTimeFrom_step P hr false
      let q' := q.drop ⟨1, by omega⟩
      have hq'len : q'.length = L := by simp [q', hlen]
      have hq'head : q'.head = q ⟨1, by omega⟩ := rfl
      have hq'last : q'.last = q.last := by simp [q']
      obtain ⟨hle', hr', hrat'⟩ := ih q' (hq'head ▸ hr1) hq'len
      refine ⟨by omega, ?_, ?_⟩
      · simpa only [hq'last, hq'len, Nat.succ_sub_succ] using hr'
      · rw [hratio1, ← hq'head, hrat', hq'last]
        simp only [Nat.succ_sub_succ]

end CoinCounts

/-! ### Exact probability invariance for `Native.table` -/

section NativeTableProb

variable {α σ : Type} {Q : NondeterministicQueryMachine σ}
  {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ}

/-- Deterministic `.check` dispatch step preserves acceptance probability. -/
private theorem table_check_step_ratio (R : Routines Q start enc S)
    (a : α) (s : σ) (flag : Bool) (out : List Bool) {m : ℕ}
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m) :
    1 ≤ m ∧
      RunsInTimeFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
        (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out) (m - 1) ∧
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
          (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
          (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out)
          (m - 1) : ℚ) / 2 ^ (m - 1) := by
  let P := Native.table R.I R.P R.F R.C
  cases m with
  | zero =>
    have h := hr [] rfl
    simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg] at h
  | succ m' =>
    have hdet : ∀ b, (P.withCoin b).toTM.step
        (wordsCfg (enc a) (some .check) (R.boundary s flag) out) =
        wordsCfg (enc a) (some (if flag then .choose else .finish R.F.q₀))
          (R.boundary s flag) out := by
      intro b
      rw [Native.step_check R.I R.P R.F R.C b _ rfl]
      simp only [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, R.boundary_flag]
      cases flag <;> simp [flagWord, Cfg.withState]
    refine ⟨Nat.succ_pos _, ?_, ?_⟩
    · simpa only [hdet false, Nat.add_sub_cancel] using runsInTimeFrom_step P hr false
    · simpa only [Nat.add_sub_cancel] using acceptCoinsFrom_det_step P (m := m') hdet

/-- Deterministic `.finish` phase of `Native.table` evaluates to `1` or `0` by `Q.accept`. -/
private theorem table_finish_ratio (R : Routines Q start enc S)
    (a : α) (s : σ) (hs : (Q.withInit (start a)).Reachable (enc a) s) (flag : Bool) (m : ℕ)
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m) :
    (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m : ℚ) / 2 ^ m =
      if Q.accept s then 1 else 0 := by
  let P := Native.table R.I R.P R.F R.C
  obtain ⟨t, ht⟩ := R.final_spec a s hs flag
  obtain ⟨ws', e, he, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
  have hlast_halt : q₀.last.Halted := by
    rw [hqlast]
    rfl
  obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running hlast_halt
  have hmap : wordsCfg (enc a) (some (.finish R.F.q₀ : Native.State R.SI R.SP R.SF))
      (R.boundary s flag) [] = q.head.mapState Native.finishState := by
    rw [hhead', hqhead, mapState_wordsCfg]
    rfl
  have hlast_eq : q.last.mapState Native.finishState =
      wordsCfg (enc a) (none : Option (Native.State R.SI R.SP R.SF)) ws' [Q.accept s] := by
    simp [hlast', hqlast, Native.finishState, he]
  obtain ⟨_, _, hrat⟩ := acceptCoinsFrom_det_path P R.F Native.finishState
    (fun _ => by simp [Native.finishState])
    (fun c hc b => Native.step_finish R.I R.P R.F R.C b c hc) q (hmap ▸ hr)
  rw [hmap, hrat, hlast_eq, acceptCoinsFrom_of_halted P rfl]
  have hne : (2 : ℚ) ^ (m - q.length) ≠ 0 := pow_ne_zero _ (by norm_num)
  cases hacc : Q.accept s <;> simp [hne]

/-- Boundary-to-boundary acceptance-probability invariance for `Native.table`. -/
private theorem table_boundary_ratio (R : Routines Q start enc S) (a : α) :
    ∀ (r : ℕ) (s : σ) (_ : (Q.withInit (start a)).Reachable (enc a) s)
      (_ : ∀ choices : List Bool, choices.length = r →
        Q.halted (Q.replay (enc a) choices s) = true)
      (m : ℕ)
      (_ : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m),
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m : ℚ) / 2 ^ m =
        nqmProb Q (enc a) s r := by
  let P := Native.table R.I R.P R.F R.C
  intro r
  induction r with
  | zero =>
    intro s hs hr_halt m hm
    have hh : Q.halted s = true := hr_halt [] rfl
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh 0]
  | succ r ih =>
    intro s hs hr_halt m hm
    cases hh : Q.halted s with
    | true =>
      simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh (r + 1)]
    | false =>
      simp only [hh, Bool.not_false, ↓reduceIte] at hm ⊢
      cases m with
      | zero =>
        have h := hm [] rfl
        simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg] at h
      | succ m' =>
        -- Split on the fair coin chosen at `.choose`, then run `.pass b` and `.check`.
        rw [acceptCoinsFrom_succ, Nat.cast_add, pow_succ']
        have hchoose (b : Bool) :
            (P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) []) =
            wordsCfg (enc a) (some (.pass b (R.P b).q₀)) (R.boundary s true) [] := by
          rw [Native.step_choose R.I R.P R.F R.C b _ rfl, withState_wordsCfg]
        have hbranch (b : Bool) :
            (acceptCoinsFrom P ((P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) [])) m' : ℚ) / 2 ^ m' =
              nqmProb Q (enc a) (Q.step (enc a) s b) r := by
          rw [hchoose b]
          have hrm' : RunsInTimeFrom P
              (wordsCfg (enc a) (some (.pass b (R.P b).q₀)) (R.boundary s true) []) m' := by
            simpa only [hchoose b] using runsInTimeFrom_step P hm b
          obtain ⟨t, ht⟩ := R.pass_spec a s hs b true
          obtain ⟨ws', e, ⟨hws, he⟩, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
          have hlast_halt : q₀.last.Halted := by
            rw [hqlast]
            rfl
          obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running hlast_halt
          have hmap : wordsCfg (enc a)
              (some (.pass b (R.P b).q₀ : Native.State R.SI R.SP R.SF)) (R.boundary s true) [] =
              q.head.mapState (Native.passState b) := by
            rw [hhead', hqhead, mapState_wordsCfg]
            rfl
          have hlast_eq : q.last.mapState (Native.passState b) =
              wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
                (R.boundary (Q.step (enc a) s b) (!Q.halted (Q.step (enc a) s b))) [] := by
            simp [hlast', hqlast, Native.passState, hws, he]
          obtain ⟨_, hr_chk, hrat_p⟩ := acceptCoinsFrom_det_path P (R.P b) (Native.passState b)
            (fun _ => by simp [Native.passState])
            (fun c hc coin => Native.step_pass R.I R.P R.F R.C coin b c hc) q (hmap ▸ hrm')
          rw [hlast_eq] at hr_chk hrat_p
          obtain ⟨_, hr_next, hrat_chk⟩ := table_check_step_ratio R a (Q.step (enc a) s b)
            (!Q.halted (Q.step (enc a) s b)) [] hr_chk
          rw [hmap, hrat_p, hrat_chk]
          exact ih (Q.step (enc a) s b) (Reachable.step _ (enc a) hs b)
            (fun choices hlen => by
              simpa only [NondeterministicQueryMachine.replay_cons] using
                hr_halt (b :: choices) (by simp [hlen]))
            (m' - q.length - 1) hr_next
        have hne : (2 : ℚ) ^ m' ≠ 0 := pow_ne_zero m' (by norm_num)
        have hsplit (x y : ℚ) : (x + y) / (2 * 2 ^ m') = (x / 2 ^ m' + y / 2 ^ m') / 2 := by
          field_simp [hne]
        rw [hsplit, hbranch false, hbranch true, nqmProb_succ_of_not_halted Q (enc a) hh r]

/-- For a compiled `NondeterministicQueryMachine` whose branches all halt within `T` steps,
the acceptance probability of the native fair-coin machine `Native.table R.I R.P R.F R.C` equals
`nqmProb Q (enc a) (start a) T` exactly. -/
theorem table_acceptCoins_ratio (R : Routines Q start enc S) (a : α) {fuel T : ℕ}
    (hclock : R.machine.RunsInTime (enc a) fuel)
    (hhalt : (Q.withInit (start a)).HaltsWithin (enc a) T) :
    ((Native.table R.I R.P R.F R.C).acceptCoins (enc a) fuel : ℚ) / 2 ^ fuel =
      nqmProb Q (enc a) (start a) T := by
  let P := Native.table R.I R.P R.F R.C
  have hr_init : RunsInTimeFrom P (P.toNTM.initCfg (enc a)) fuel :=
    fun w hw => MultiTapePTM.halted_stepCoins P hclock (le_of_eq hw.symm)
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨wsI, eI, ⟨hwsI, heI⟩, q₀, hqhead, hqlast, _, _⟩ := hI _ _ [] ⟨rfl, rfl⟩
  have hlast_halt : q₀.last.Halted := by
    rw [hqlast]
    rfl
  obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running hlast_halt
  have hmap : P.toNTM.initCfg (enc a) = q.head.mapState Native.initState := by
    rw [hhead', hqhead, mapState_wordsCfg]
    apply Cfg.ext <;> try rfl
    funext i z
    simp [P, Native.table, wordsCfg, Cfg.init]
  have hlast_eq : q.last.mapState Native.initState =
      wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
        (R.boundary (start a) (!Q.halted (start a))) [] := by
    simp [hlast', hqlast, Native.initState, hwsI, heI]
  obtain ⟨_, hr_chk, hrat_I⟩ := acceptCoinsFrom_det_path P R.I Native.initState
    (fun _ => by simp [Native.initState])
    (fun c hc b => Native.step_init R.I R.P R.F R.C b c hc) q (hmap ▸ hr_init)
  rw [hlast_eq] at hr_chk hrat_I
  obtain ⟨_, hr_b0, hrat_chk⟩ := table_check_step_ratio R a (start a)
    (!Q.halted (start a)) [] hr_chk
  change (acceptCoinsFrom P (P.toNTM.initCfg (enc a)) fuel : ℚ) / 2 ^ fuel = _
  rw [hmap, hrat_I, hrat_chk]
  exact table_boundary_ratio R a T (start a) ((Q.withInit (start a)).reachable_init _) hhalt
    (fuel - q.length - 1) hr_b0

end NativeTableProb

end Cslib.Complexity
