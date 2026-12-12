/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.PairChannel
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
import CslibFrontier.Tactic.SuppCases

/-!
# Loop-free randomized Word-RAM blocks with write-set and fair-coin tracking

This module provides structured Hoare-style execution judgments for loop-free randomized Word-RAM
code blocks (`Code .standard r`) that simultaneously track memory write footprints (`W : Finset ℕ`)
and fair-coin discipline (`x.regs src = 1` on every `.rand` instruction), together with the bundled
simulation specification `RandSimSpec` used by the van Melkebeek–Watson Word-RAM compiler.

## Main definitions

* `Cslib.Complexity.VMW.ExecRandInW`: loop-free randomized block execution tracking write-set
  containment and fair-coin draws.
* `Cslib.Complexity.VMW.RandInWAndFair`: bundled write-footprint and fair-coin invariants for a
  randomized Word-RAM configuration.
* `Cslib.Complexity.VMW.RandSimSpec`: bundled halting, write-footprint/fair-coin, and acceptance-law
  specification for a randomized Word-RAM program state.

## Main results

* `Cslib.Complexity.VMW.ExecRandInW.randRunsInWriteSet_assemble`,
  `Cslib.Complexity.VMW.ExecRandInW.runRand_jump`,
  `Cslib.Complexity.VMW.ExecRandInW.randRunsInWriteSet_jump`: assembly and trailing-jump
  composition rules connecting structured `ExecRandInW` derivations to flat `Program` execution.
* `Cslib.Complexity.VMW.sim_step_jump`, `Cslib.Complexity.VMW.sim_step_pure_jump`: one-step
  backward rules for `RandSimSpec`.
* `Cslib.Complexity.VMW.eval_unifFin_one_map`, `Cslib.Complexity.VMW.unifFin_one_bind_pmf`:
  exact bridges between `ProbComp.unifFin 1` and `Cslib.Quantum.fairCoin`.

## Implementation notes

* `RandInWAndFair` and `RandSimSpec` are `Prop`-valued structures with named fields rather than
  nested conjunctions so downstream branch-simulation proofs avoid positional `.2.1`/`.2.2`
  projection chains.
-/

public section

namespace Cslib.Complexity.VMW

open Cslib.WordRAM Cslib.Quantum Cslib.Probability
open scoped ENNReal

variable {r : ℕ}

/-- Loop-free structured randomized execution of `c : Code .standard r` from `x` producing
`ProbComp (Data r × ℕ)` computation `m`, with every memory store targeting an address in `W` and
every `.rand` instruction drawing a fair coin (`x.regs src = 1`). -/
inductive ExecRandInW (w : ℕ) (W : Finset ℕ) :
    Code .standard r → Data r → ProbComp (Data r × ℕ) → Prop where
  /-- Single classical operation whose memory writes lie in `W`. -/
  | op {o : Op .standard r} {x y : Data r} (ho : o.eval w x = some y)
      (hW : Probe.writes (o.probes x) ⊆ W) :
      ExecRandInW w W (.op o) x (pure (y, 1))
  /-- Fair-coin draw (`x.regs src = 1`) fitting in word width `w`. -/
  | rand {dst src : Fin r} {x : Data r} (hfit : Fits w (x.regs src)) (hfair : x.regs src = 1) :
      ExecRandInW w W (.rand dst src) x
        (ProbComp.unifFin (x.regs src) >>= fun k => pure (x.set dst k.val, 1))
  /-- Sequential composition of two structured blocks. -/
  | seq {c₁ c₂ : Code .standard r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
      {m₂ : Data r → ProbComp (Data r × ℕ)}
      (h₁ : ExecRandInW w W c₁ x m₁)
      (h₂ : ∀ z ∈ m₁.support, ExecRandInW w W c₂ z.1 (m₂ z.1)) :
      ExecRandInW w W (.seq c₁ c₂) x
        (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2))
  /-- Taken conditional branch (`cond.Holds x`). -/
  | branch_pos {cond : Cond r} {pos neg : Code .standard r} {x : Data r}
      {m : ProbComp (Data r × ℕ)} (hc : cond.Holds x) (h : ExecRandInW w W pos x m) :
      ExecRandInW w W (.branch cond pos neg) x ((fun z => (z.1, z.2 + 1)) <$> m)
  /-- Untaken conditional branch (`¬cond.Holds x`). -/
  | branch_neg {cond : Cond r} {pos neg : Code .standard r} {x : Data r}
      {m : ProbComp (Data r × ℕ)} (hc : ¬cond.Holds x) (h : ExecRandInW w W neg x m) :
      ExecRandInW w W (.branch cond pos neg) x ((fun z => (z.1, z.2 + 2)) <$> m)

/-- Forget write-set and fair-coin tracking to recover standard `ExecRand`. -/
theorem ExecRandInW.execRand {w : ℕ} {W : Finset ℕ} {c : Code .standard r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m) :
    ExecRand w c x m := by
  induction h with
  | op ho _ => exact .op ho
  | rand hfit _ => exact .rand hfit
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih

/-- Every branch in the support of a loop-free block takes at most `c.size` steps. -/
theorem ExecRandInW.steps_le_size {w : ℕ} {W : Finset ℕ} {c : Code .standard r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m) :
    ∀ z ∈ m.support, z.2 ≤ c.size := by
  induction h with
  | op _ _ =>
    intro z hz
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact le_rfl
  | rand _ _ =>
    intro z hz
    supp_cases hz with ⟨_, rfl⟩
    exact le_rfl
  | seq _ _ ih₁ ih₂ =>
    intro z hz
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact Nat.add_le_add (ih₁ z₁ hz₁) (ih₂ z₁ hz₁ z₂ hz₂)
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    have hstep := ih z₀ hz₀
    simp only [Code.size, Cslib.Program.Code.size] at hstep ⊢
    omega

/-- Compose a deterministic first block with a possibly randomized continuation. -/
theorem ExecRandInW.seq_pure {w n₁ : ℕ} {W : Finset ℕ} {c₁ c₂ : Code .standard r}
    {x y : Data r} {m₂ : ProbComp (Data r × ℕ)}
    (h₁ : ExecRandInW w W c₁ x (pure (y, n₁))) (h₂ : ExecRandInW w W c₂ y m₂) :
    ExecRandInW w W (.seq c₁ c₂) x ((fun z => (z.1, n₁ + z.2)) <$> m₂) := by
  simpa only [pure_bind, ← bind_pure_comp] using
    ExecRandInW.seq h₁ (m₂ := fun _ => m₂) fun z hz =>
      (OracleComp.eq_of_mem_supportWith_pure hz).symm ▸ h₂

/-- Compose two deterministic blocks into a deterministic sequence. -/
theorem ExecRandInW.seq_pure_pure {w n₁ n₂ : ℕ} {W : Finset ℕ} {c₁ c₂ : Code .standard r}
    {x y z : Data r} (h₁ : ExecRandInW w W c₁ x (pure (y, n₁)))
    (h₂ : ExecRandInW w W c₂ y (pure (z, n₂))) :
    ExecRandInW w W (.seq c₁ c₂) x (pure (z, n₁ + n₂)) := by
  simpa only [map_pure] using h₁.seq_pure h₂

/-- Combined write-footprint and fair-coin invariant for `T` steps from `cfg`. -/
structure RandInWAndFair (w : ℕ) (p : Program .standard r) (W : Finset ℕ) (T : ℕ)
    (cfg : RandCfg r) : Prop where
  /-- Every memory write during `T` steps targets an address in `W`. -/
  writeSet : RandRunsInWriteSet w p W T cfg
  /-- Every `.rand` instruction executed during `T` steps draws a fair coin. -/
  fairCoins : RandFairCoins w p T cfg

/-- Backward step for `RandInWAndFair` across an unconditional jump. -/
theorem randInWAndFair_jump {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {target : ℕ} (hj : p[s.pc]? = some (.jump target))
    (h : RandInWAndFair w p W T (.running ⟨target, s.data⟩)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hj, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hj], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_jump hj] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact h.writeSet
  · rw [stepRand_jump hj] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact h.fairCoins

/-- Backward step for `RandInWAndFair` across a conditional branch. -/
theorem randInWAndFair_branch {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {c : Cond r} {target : ℕ} (hbr : p[s.pc]? = some (.branch c target))
    (h : RandInWAndFair w p W T (.running ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hbr, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hbr], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_branch hbr] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact h.writeSet
  · rw [stepRand_branch hbr] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact h.fairCoins

/-- `RandInWAndFair` holds immediately at a `.halt` instruction. -/
theorem randInWAndFair_halt {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {i : Fin r} (hh : p[s.pc]? = some (.halt i)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hh, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hh], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_halt hh] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact RandRunsInWriteSet.halted _ _ _ _ _ _
  · rw [stepRand_halt hh] at hm
    cases OracleComp.eq_of_mem_supportWith_pure hm
    exact RandFairCoins.halted _ _ _ _ _

private theorem randInWAndFair_assemble_branch {w pc T d : ℕ} {W : Finset ℕ}
    {cond : Cond r} {pos neg : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (hd : 1 ≤ d)
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc))
    (hT : ∀ z ∈ ((fun z => (z.1, z.2 + d)) <$> m).support, z.2 ≤ T ∧
      RandInWAndFair w p W (T - z.2) (.running ⟨pc + (Code.branch cond pos neg).size, z.1⟩))
    (hcont : ∀ k, T = k + 1 → d ≤ k + 1 →
      RandInWAndFair w p W k (.running ⟨if cond.Holds x then pc + neg.size + 2 else pc + 1, x⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  rw [Code.assemble] at hp
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty m
  have hTd : d ≤ T := by
    have hle := (hT (z₀.1, z₀.2 + d) (OracleComp.mem_supportWith_map_iff.mpr ⟨z₀, hz₀, rfl⟩)).1
    omega
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  exact randInWAndFair_branch hp.head (hcont k rfl hTd)

/-- Transport `ExecRandInW` across `Code.assemble` into `RandInWAndFair` for the assembled flat
program. -/
theorem ExecRandInW.randRunsInWriteSet_assemble {w pc T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc))
    (hT : ∀ z ∈ m.support, z.2 ≤ T ∧
      RandInWAndFair w p W (T - z.2) (.running ⟨pc + c.size, z.1⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  induction h generalizing pc T with
  | @op o x y ho hW =>
    obtain ⟨h1_le, h1_fair⟩ := hT (y, 1) rfl
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    have hget : p[pc]? = some (.op o) := hp.head
    refine ⟨⟨by simpa [probes, hget] using hW, fun cfg' hmem => ?_⟩,
      ⟨by simp [hget], fun cfg' hmem => ?_⟩⟩
    · rw [stepRand_op hget ho] at hmem
      cases OracleComp.eq_of_mem_supportWith_pure hmem
      simpa [Code.size] using h1_fair.writeSet
    · rw [stepRand_op hget ho] at hmem
      cases OracleComp.eq_of_mem_supportWith_pure hmem
      simpa [Code.size] using h1_fair.fairCoins
  | @rand dst src x hfit hfair =>
    have hget : p[pc]? = some (.rand dst src) := hp.head
    have h0 : (x.set dst 0, 1) ∈ (ProbComp.unifFin (x.regs src) >>=
        fun k => pure (x.set dst k.val, 1)).support :=
      OracleComp.mem_supportWith_bind_iff.mpr ⟨⟨0, Nat.succ_pos _⟩, by simp, rfl⟩
    have hT1 : 1 ≤ T := (hT _ h0).1
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    have hstep : ∀ cfg' ∈ (stepRand w p (.running ⟨pc, x⟩)).support,
        RandInWAndFair w p W k cfg' := fun cfg' hmem => by
      rw [stepRand_rand_of_fits hget hfit] at hmem
      supp_cases hmem with ⟨j, rfl⟩
      have hmem' : (x.set dst j.val, 1) ∈ (ProbComp.unifFin (x.regs src) >>=
          fun k => pure (x.set dst k.val, 1)).support :=
        OracleComp.mem_supportWith_bind_iff.mpr ⟨j, by simp, rfl⟩
      simpa [Code.size] using (hT _ hmem').2
    exact ⟨⟨by simp [probes, hget, Probe.writes], fun c' hm => (hstep c' hm).writeSet⟩,
      ⟨by simpa [hget] using hfair, fun c' hm => (hstep c' hm).fairCoins⟩⟩
  | @seq c₁ c₂ x m₁ m₂ h₁ h₂ ih₁ ih₂ =>
    change p.Contains pc (c₁.assemble pc ++ c₂.assemble (pc + c₁.size)) at hp
    refine ih₁ hp.append_left fun z₁ hz₁ => ?_
    have hmem : ∀ z₂ ∈ (m₂ z₁.1).support, (z₂.1, z₁.2 + z₂.2) ∈
        (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, a.2 + b.2)).support := fun z₂ hz₂ => by
      simp only [supp_norm]
      exact ⟨z₁, hz₁, z₂, hz₂, rfl, rfl⟩
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have hle1 : z₁.2 ≤ T := by
      have hbound := (hT _ (hmem z₂ hz₂)).1
      omega
    refine ⟨hle1, ih₂ z₁ hz₁ (by simpa only [Code.length_assemble] using hp.append_right)
      fun z₂' hz₂' => ?_⟩
    obtain ⟨h12_le, h12_fair⟩ := hT _ (hmem z₂' hz₂')
    refine ⟨by omega, ?_⟩
    have hsub : T - z₁.2 - z₂'.2 = T - (z₁.2 + z₂'.2) := by omega
    have hpc : pc + c₁.size + c₂.size = pc + (c₁.size + c₂.size) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, hpc] using h12_fair
  | @branch_pos cond pos neg x m hc h ih =>
    refine randInWAndFair_assemble_branch le_rfl hp hT fun k hk _ => ?_
    subst hk
    change p.Contains pc (.branch cond (pc + neg.size + 2) :: neg.assemble (pc + 1) ++
      .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) at hp
    simp only [hc, ↓reduceIte]
    have hpos_in : p.Contains (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right
      rw [Code.length_assemble] at h1
      have h2 := h1.cons_tail
      have heq : pc + 1 + neg.size + 1 = pc + neg.size + 2 := by omega
      rwa [heq] at h2
    refine ih hpos_in fun z hz => ?_
    obtain ⟨hz_le, hz_fair⟩ :=
      hT (z.1, z.2 + 1) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    refine ⟨by omega, ?_⟩
    have hsub : k - z.2 = k + 1 - (z.2 + 1) := by omega
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, hpc] using hz_fair
  | @branch_neg cond pos neg x m hc h ih =>
    refine randInWAndFair_assemble_branch (by decide) hp hT fun k hk hT2 => ?_
    subst hk
    change p.Contains pc (.branch cond (pc + neg.size + 2) :: neg.assemble (pc + 1) ++
      .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) at hp
    simp only [hc, ↓reduceIte]
    have hneg_in : p.Contains (pc + 1) (neg.assemble (pc + 1)) := hp.cons_tail.append_left
    have hjmp_in : p.Contains (pc + 1 + neg.size)
        (.jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right
      rwa [Code.length_assemble] at h1
    have hjmp : p[pc + 1 + neg.size]? = some (.jump (pc + neg.size + pos.size + 2)) := hjmp_in.head
    refine ih hneg_in fun z hz => ?_
    obtain ⟨hz_le, hz_fair⟩ :=
      hT (z.1, z.2 + 2) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    refine ⟨by omega, ?_⟩
    have hrem : k - z.2 = (k - z.2 - 1) + 1 := by omega
    rw [hrem]
    refine randInWAndFair_jump hjmp ?_
    have hsub : k - z.2 - 1 = k + 1 - (z.2 + 2) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, Nat.add_assoc] using hz_fair

/-- Execute an assembled block followed immediately by a jump to `nextPC`. -/
theorem ExecRandInW.runRand_jump {w pc nextPC T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc)) (hj : p[pc + c.size]? = some (.jump nextPC))
    (hT : ∀ z ∈ m.support, z.2 + 1 ≤ T) :
    runRand w p T (.running ⟨pc, x⟩) =
      m >>= fun z => runRand w p (T - (z.2 + 1)) (.running ⟨nextPC, z.1⟩) := by
  rw [h.execRand.runRand_assemble hp fun z hz => Nat.le_of_succ_le (hT z hz)]
  refine OracleComp.bind_congr_on_support fun z hz => ?_
  have hbound := hT z hz
  have hrem : T - z.2 = T - (z.2 + 1) + 1 := by omega
  rw [hrem, runRand_succ, stepRand_jump hj, pure_bind]

/-- Transport `ExecRandInW` across an assembled block followed by a jump to `nextPC`. -/
theorem ExecRandInW.randRunsInWriteSet_jump {w pc nextPC T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc)) (hj : p[pc + c.size]? = some (.jump nextPC))
    (hT : ∀ z ∈ m.support, z.2 + 1 ≤ T ∧
      RandInWAndFair w p W (T - (z.2 + 1)) (.running ⟨nextPC, z.1⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  refine h.randRunsInWriteSet_assemble hp fun z hz => ?_
  obtain ⟨hz_le, hz_fair⟩ := hT z hz
  refine ⟨Nat.le_of_succ_le hz_le, ?_⟩
  have hrem : T - z.2 = T - (z.2 + 1) + 1 := by omega
  rw [hrem]
  exact randInWAndFair_jump hj hz_fair

/-- Bundled simulation target for a randomized Word-RAM state `s`: halting within `T` steps,
write-footprint and fair-coin discipline in `W`, and exact acceptance distribution `target`. -/
structure RandSimSpec (w : ℕ) (p : Program .standard r) (W : Finset ℕ) (T : ℕ)
    (s : State r) (target : PMF Bool) : Prop where
  /-- Every execution branch halts within `T` steps. -/
  halts : RandHaltsWithin w p s T
  /-- Every memory write stays in `W` and every `.rand` draws a fair coin. -/
  inWAndFair : RandInWAndFair w p W T (.running s)
  /-- The halted acceptance bit matches `target`. -/
  acceptLaw : (evalRand w p T s).map RandCfg.isAccept = target

/-- Backward step for `RandSimSpec` across an unconditional jump. -/
theorem sim_step_jump {w T pc nextPC : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {d : Data r} {target : PMF Bool}
    (hjmp : p[pc]? = some (.jump nextPC)) (hT : 1 ≤ T)
    (hnext : RandSimSpec w p W (T - 1) ⟨nextPC, d⟩ target) :
    RandSimSpec w p W T ⟨pc, d⟩ target := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  refine ⟨fun cfg hcfg => ?_, randInWAndFair_jump hjmp hnext.inWAndFair, ?_⟩
  · rw [runRand_succ, stepRand_jump hjmp, pure_bind] at hcfg
    exact hnext.halts cfg hcfg
  · rw [evalRand, runRand_succ, stepRand_jump hjmp, pure_bind]
    exact hnext.acceptLaw

/-- Backward step for `RandSimSpec` across a deterministic structured block followed by a jump. -/
theorem sim_step_pure_jump {w pc nextPC k T : ℕ} {p : Program .standard r}
    {W : Finset ℕ} {code : Code .standard r} {d d' : Data r} {target : PMF Bool}
    (hcode : p.Contains pc (code.assemble pc))
    (hjmp : p[pc + code.size]? = some (.jump nextPC))
    (hexec : ExecRandInW w W code d (pure (d', k)))
    (hkT : k + 1 ≤ T)
    (hnext : RandSimSpec w p W (T - (k + 1)) ⟨nextPC, d'⟩ target) :
    RandSimSpec w p W T ⟨pc, d⟩ target := by
  have hrun_eq := hexec.runRand_jump (T := T) hcode hjmp fun z hz => by
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact hkT
  simp only [pure_bind] at hrun_eq
  refine ⟨fun cfg hcfg => ?_, hexec.randRunsInWriteSet_jump hcode hjmp fun z hz => ?_, ?_⟩
  · rw [hrun_eq] at hcfg
    exact hnext.halts cfg hcfg
  · cases OracleComp.eq_of_mem_supportWith_pure hz
    exact ⟨hkT, hnext.inWAndFair⟩
  · rw [evalRand, hrun_eq]
    exact hnext.acceptLaw

private theorem eval_bin_eq {w : ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hv : f.eval (d.regs i) (d.regs j) = v) (hfit : Fits w v) :
    (Op.bin f dst i j).eval w d = some (d.set dst v) :=
  Op.eval_alu_eq_some.mpr ⟨v, congrArg some hv, hfit, rfl⟩

/-- Single-step `ExecRandInW` rule for a binary ALU operation. -/
theorem exec_bin {w : ℕ} {W : Finset ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hv : f.eval (d.regs i) (d.regs j) = v) (hfit : Fits w v) :
    ExecRandInW w W (.op (.bin f dst i j)) d (pure (d.set dst v, 1)) :=
  .op (eval_bin_eq hv hfit) (by simp [Op.bin, Op.probes, Probe.writes])

/-- Mapping a function over `ProbComp.unifFin 1` produces the same `PMF` as mapping over
`fairCoin`. -/
theorem eval_unifFin_one_map {α : Type} (f : ℕ → α) :
    ((fun k : Fin 2 => f k.val) <$> ProbComp.unifFin 1).eval =
      fairCoin.map fun b : Bool => f b.toNat := by
  rw [ProbComp.eval_map, ProbComp.eval_unifFin]
  ext a
  simp only [PMF.map_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Fin.sum_univ_two, Fintype.sum_bool,
    Fin.val_zero, Fin.val_one, Bool.toNat_false, Bool.toNat_true]
  exact add_comm _ _

/-- Binding `(ProbComp.unifFin 1).eval` against a binary family `f : Fin 2 → PMF α` equals
`fairCoin.bind g` when `0` matches `false` and `1` matches `true`. -/
theorem unifFin_one_bind_pmf {α : Type*} (f : Fin 2 → PMF α) (g : Bool → PMF α)
    (h0 : f 0 = g false) (h1 : f 1 = g true) :
    (ProbComp.unifFin 1).eval.bind f = fairCoin.bind g := by
  rw [ProbComp.eval_unifFin]
  ext a
  simp only [PMF.bind_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Fin.sum_univ_two, Fintype.sum_bool,
    h0, h1]
  exact add_comm _ _

end Cslib.Complexity.VMW
