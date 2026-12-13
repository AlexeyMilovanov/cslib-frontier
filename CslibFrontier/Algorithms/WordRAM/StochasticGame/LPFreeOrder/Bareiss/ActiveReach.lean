/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Bareiss.MatrixInit
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 3b: Active Reachability Relaxation and Inactive Entry Zeroing

Realizes and specifies Stages 2 and 3 (`activeReachAndZeroProg`) of Phase 3 of the LP-free
permutation-order Simple Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: runs `r`
backward reachability relaxation passes over `[reachBase, escBase)` to compute `permReach1 π`,
and then zeros all rows and columns outside `permReach1 π` in `[matSignBase, nextSignBase)` so
that the sign-magnitude matrix equals `halfAvgSystemTable (permActiveMatrix π) (permActiveRhs π)`.

## Main definitions

* `activeReachAndZeroProg`: combined Word-RAM subroutine executing `r` reachability passes
  followed by inactive row/column zeroing.
* `ActiveReachAndZeroSafe`: word-width and address safety precondition for
  `activeReachAndZeroProg`.

## Main results

* `realizes_activeReachAndZeroProg`: `Basis.exact` realization certificate with zero local work.
* `activeReachAndZeroProg_spec`: functional correctness against `halfAvgSystemTable` of the
  active reduced system and `O((r + 1) ^ 3)` memory-cost bound.

## Implementation notes

* All inner step programs (`reachInnerStep`, `reachRowStep`, `reachPassStep`,
  `zeroInactiveCellStep`, `zeroInactiveRowStep`), their shared row-argument record
  `ReachRowArgs`, their `Prop`-structure safety predicates, and intermediate loop specs remain
  `private`; only the combined Stage 2–3 entry point `activeReachAndZeroProg` is exported.
* Row-major index bounds and distinctness use `stride_omega` and `List.fin_mul_add_inj`, and
  `MatCanonSM.of_modifies` preserves matrix entries across the reachability passes.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-! ## Stage 2–3 programs and Word-RAM realization -/

private structure ReachRowArgs where
  params : SSGParams
  row : ℕ

private word_enc_structure reachRowArgsWords : ReachRowArgs where
  params : ssgParamsWords, row : wordWords

private instance : WordEncoding ReachRowArgs := ⟨5, reachRowArgsWords⟩

private def reachInnerStep (d : ReachRowArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let i := d.1.row
  let j := d.2
  let s ← Memory.read (matSignBase p + (i * (p.r + 1) + j))
  let m ← Memory.read (matMagBase p + (i * (p.r + 1) + j))
  let rj ← Memory.read (reachBase p + j)
  if s = 1 ∧ 0 < m ∧ rj = 1 then
    Memory.write (reachBase p + i) 1
  pure (j + 1)

private def reachRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate reachInnerStep ⟨p, i⟩ p.r 0
  pure (i + 1)

private def reachPassStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let t := d.2
  let _ ← Memory.read 0
  let _ ← iterate reachRowStep p p.r 0
  pure (t + 1)

private def zeroInactiveCellStep (d : ReachRowArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let i := d.1.row
  let j := d.2
  let ri ← Memory.read (reachBase p + i)
  let rj ← if j < p.r then Memory.read (reachBase p + j) else pure 1
  if ri = 0 ∨ rj = 0 then
    let idx := i * (p.r + 1) + j
    Memory.write (matSignBase p + idx) 0
    Memory.write (matMagBase p + idx) (if i = j then 2 else 0)
  pure (j + 1)

private def zeroInactiveRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate zeroInactiveCellStep ⟨p, i⟩ (p.r + 1) 0
  pure (i + 1)

/-- Stage 2–3 Word-RAM subroutine: propagates active reachability over `r` relaxation passes and
zeros inactive rows and columns of the sign-magnitude matrix. -/
def activeReachAndZeroProg (p : SSGParams) : Memory.Prog ℕ := do
  let _ ← iterate reachPassStep p p.r 0
  iterate zeroInactiveRowStep p p.r 0

private structure ReachInnerSafe (w : ℕ) (d : ReachRowArgs × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1.params s
  row_lt : d.1.row < d.1.params.r
  col_lt : d.2 < d.1.params.r

private structure ReachRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  row_lt : d.2 < d.1.r
  inner_safe : iterationSafe reachInnerStep ReachInnerSafe w ⟨d.1, d.2⟩ d.1.r 0 s

private structure ReachPassSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  pass_lt : d.2 < d.1.r
  row_safe : iterationSafe reachRowStep ReachRowSafe w d.1 d.1.r 0 s

private structure ZeroInactiveCellSafe (w : ℕ) (d : ReachRowArgs × ℕ) (s : Memory.State) :
    Prop where
  base : ssgBaseSafe w d.1.params s
  row_lt : d.1.row < d.1.params.r
  col_le : d.2 ≤ d.1.params.r

private structure ZeroInactiveRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  row_lt : d.2 < d.1.r
  cell_safe : iterationSafe zeroInactiveCellStep ZeroInactiveCellSafe w ⟨d.1, d.2⟩ (d.1.r + 1) 0 s

private structure ActiveReachAndZeroSafeRep (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop where
  base : ssgBaseSafe w p s
  reach_safe : iterationSafe reachPassStep ReachPassSafe w p p.r 0 s
  zero_safe :
    iterationSafe zeroInactiveRowStep ZeroInactiveRowSafe w p p.r 0
      ((Memory.spec 0).clientState s (iterate reachPassStep p p.r 0))

/-- Word-width and address safety precondition for `activeReachAndZeroProg`. -/
def ActiveReachAndZeroSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  ActiveReachAndZeroSafeRep w p s

private theorem realizes_reachInnerStep :
    Realizes .exact reachInnerStep WordEncoding.encode WordEncoding.encode
      ReachInnerSafe (fun _ _ => 0) := by
  unfold reachInnerStep
  realize
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hj⟩ := h
    exact hw.of_le (by stride_omega)

private theorem realizes_reachRowStep :
    Realizes .exact reachRowStep WordEncoding.encode WordEncoding.encode
      ReachRowSafe (fun _ _ => 0) := by
  unfold reachRowStep
  realize [realizes_reachInnerStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

private theorem realizes_reachPassStep :
    Realizes .exact reachPassStep WordEncoding.encode WordEncoding.encode
      ReachPassSafe (fun _ _ => 0) := by
  unfold reachPassStep
  realize [realizes_reachRowStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, ht, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

private theorem realizes_zeroInactiveCellStep :
    Realizes .exact zeroInactiveCellStep WordEncoding.encode WordEncoding.encode
      ZeroInactiveCellSafe (fun _ _ => 0) := by
  unfold zeroInactiveCellStep
  realize
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hj⟩ := h
    exact hw.of_le (by stride_omega)

private theorem realizes_zeroInactiveRowStep :
    Realizes .exact zeroInactiveRowStep WordEncoding.encode WordEncoding.encode
      ZeroInactiveRowSafe (fun _ _ => 0) := by
  unfold zeroInactiveRowStep
  realize [realizes_zeroInactiveCellStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

/-- `Basis.exact` realization certificate for `activeReachAndZeroProg`. -/
theorem realizes_activeReachAndZeroProg :
    Realizes .exact activeReachAndZeroProg WordEncoding.encode WordEncoding.encode
      ActiveReachAndZeroSafe (fun _ _ => 0) := by
  unfold activeReachAndZeroProg
  realize [realizes_reachPassStep, realizes_zeroInactiveRowStep]
  all_goals
    obtain ⟨_, h1, h2⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)

/-! ## Stage 2: active reachability relaxation correctness -/

private abbrev reachSet (inst : SSGInstance) (s : Memory.State) : Finset (Fin inst.game.r) :=
  Finset.univ.filter fun i => s.mem (reachBase (pInst inst) + i.val) = 1

private abbrev permActiveTable (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Cslib.RowTable ℤ :=
  halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)

section ActiveReachSpecs

variable {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}

private theorem reachInnerLoop_spec {t' : Memory.State} (i : Fin inst.game.r)
    (ht'_base : ssgBaseSafe w (pInst inst) t')
    (ht'_mat : MatCanonSM (pInst inst) (rawPermEntry inst.game π) t')
    (hbit' : ∀ u : Fin inst.game.r,
      t'.mem (reachBase (pInst inst) + u.val) = 0 ∨ t'.mem (reachBase (pInst inst) + u.val) = 1)
    (hhi' : reachSet inst t' ⊆ inst.game.permReach1 π) :
    iterationSafe reachInnerStep ReachInnerSafe w ⟨pInst inst, i.val⟩ (pInst inst).r 0 t' ∧
      Memory.FramedTriple w t' (iterate reachInnerStep ⟨pInst inst, i.val⟩ (pInst inst).r 0)
        (4 * (pInst inst).r) (Set.Ico (reachBase (pInst inst)) (escBase (pInst inst)))
        fun _ t'' =>
          (∀ u : Fin inst.game.r, u ≠ i →
            t''.mem (reachBase (pInst inst) + u.val) = t'.mem (reachBase (pInst inst) + u.val)) ∧
          (t''.mem (reachBase (pInst inst) + i.val) = 0 ∨
            t''.mem (reachBase (pInst inst) + i.val) = 1) ∧
          (t'.mem (reachBase (pInst inst) + i.val) = 1 →
            t''.mem (reachBase (pInst inst) + i.val) = 1) ∧
          (t''.mem (reachBase (pInst inst) + i.val) = 1 → i ∈ inst.game.permReach1 π) ∧
          (∀ j : Fin inst.game.r, j ≠ i → 0 < inst.game.permMatrix π i j →
            t'.mem (reachBase (pInst inst) + j.val) = 1 →
            t''.mem (reachBase (pInst inst) + i.val) = 1) := by
  set p := pInst inst
  have hi : i.val < p.r := i.isLt
  have ⟨_, _, _, _, hfr_t'⟩ := ht'_base
  exact Memory.FramedTriple.iterate
    (fun j jj t'' => jj = j ∧
      (∀ u : Fin inst.game.r, u ≠ i →
        t''.mem (reachBase p + u.val) = t'.mem (reachBase p + u.val)) ∧
      (t''.mem (reachBase p + i.val) = 0 ∨ t''.mem (reachBase p + i.val) = 1) ∧
      (t'.mem (reachBase p + i.val) = 1 → t''.mem (reachBase p + i.val) = 1) ∧
      (t''.mem (reachBase p + i.val) = 1 → i ∈ inst.game.permReach1 π) ∧
      (∀ u : Fin inst.game.r, u.val < j → u ≠ i →
        0 < inst.game.permMatrix π i u →
        t'.mem (reachBase p + u.val) = 1 → t''.mem (reachBase p + i.val) = 1))
    ⟨rfl, fun _ _ => rfl, hbit' i, id, fun h1 =>
      hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), fun _ h => by omega⟩
    (fun j hj jj t'' ⟨hjj, hoth, hbi, hmono, hsound, hseen⟩ hmod'' => by
      subst jj
      have ht''_base := ssgBaseSafe_of_modifies ht'_base hmod''
      have ⟨hw, _, _, _, hfr_t''⟩ := ht''_base
      have hmul : i.val * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
      let jFin : Fin inst.game.r := ⟨j, hj⟩
      -- Read canonical sign-magnitude representation of `(2I - A_π)_{i, j}` from preserved `mat`.
      have ht''_mat := ht'_mat.of_modifies hfr_t' hmod'' fun _ hm =>
        Or.inl (by
          have := (Set.mem_Ico.mp hm).2
          wram_omega)
      have hsm_ij : IsCanonSM (t''.mem (matSignBase p + (i.val * (p.r + 1) + j)))
          (t''.mem (matMagBase p + (i.val * (p.r + 1) + j)))
          (halfAvgMMatrix (inst.game.permMatrix π) i jFin) := by
        have h := ht''_mat i ⟨j, Nat.lt_succ_of_lt hj⟩
        dsimp only [rawPermEntry] at h
        rwa [dite_eq_left hj] at h
      refine ⟨⟨ht''_base, hi, hj⟩, ?_⟩
      have hfit1 : Fits w 1 := hw.of_le (by wram_omega)
      unfold reachInnerStep
      framed_triple
      · -- Triggered relaxation: off-diagonal entry is negative and `reach[j] = 1`.
        rename_i hcond
        obtain ⟨hs1, hmpos, hrj1⟩ := hcond
        have hneg := hsm_ij.neg_iff.mp ⟨hs1, hmpos⟩
        have hij_ne : jFin ≠ i := fun heq => by
          rw [heq] at hneg
          simp only [halfAvgMMatrix, SimpleStochasticGame.permMatrix, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
            ↓reduceIte, mul_one] at hneg
          split_ifs at hneg <;> omega
        have hpos_m : 0 < inst.game.permMatrix π i jFin := by
          rw [halfAvgMMatrix_apply_ne _ (Ne.symm hij_ne)] at hneg
          omega
        have hj_in : jFin ∈ inst.game.permReach1 π :=
          hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hoth jFin hij_ne).symm.trans hrj1⟩)
        have hi_in : i ∈ inst.game.permReach1 π := by
          rw [← inst.game.permReachStep_permReach1 π, SimpleStochasticGame.mem_permReachStep_iff]
          exact Or.inr (Or.inr ⟨jFin, hpos_m, hj_in⟩)
        refine ⟨rfl, fun u hu => ?_, Or.inr (by update_simp), fun _ => by update_simp,
          fun _ => hi_in, fun _ _ _ _ _ => by update_simp⟩
        have : u.val ≠ i.val := fun h => hu (Fin.ext h)
        update_simp
        exact hoth u hu
      · -- Untriggered branch: rule out a missed positive edge from `i` to `j`.
        rename_i hcond
        refine ⟨rfl, hoth, hbi, hmono, hsound, fun u hu hne hpos ht'u => ?_⟩
        by_cases huj : u.val = j
        · have huf : u = jFin := Fin.ext huj
          have hneg : halfAvgMMatrix (inst.game.permMatrix π) i jFin < 0 := by
            rw [← huf, halfAvgMMatrix_apply_ne _ (Ne.symm hne)]
            omega
          obtain ⟨h1, h2⟩ := hsm_ij.neg_iff.mpr hneg
          have hoth_u := hoth u hne
          rw [huj] at hoth_u ht'u
          exact absurd ⟨h1, h2, hoth_u.trans ht'u⟩ hcond
        · exact hseen u (by omega) hne hpos ht'u)
    (fun _ t'' ⟨_, h1, h2, h3, h4, h5⟩ _ => ⟨h1, h2, h3, h4, fun j => h5 j j.isLt⟩)

private theorem reachRowLoop_spec {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t)
    (ht_mat : MatCanonSM (pInst inst) (rawPermEntry inst.game π) t)
    (hbit : ∀ u : Fin inst.game.r,
      t.mem (reachBase (pInst inst) + u.val) = 0 ∨ t.mem (reachBase (pInst inst) + u.val) = 1)
    (hbase_sub : Finset.univ.filter (fun i : Fin inst.game.r => 0 < inst.game.permRhs π i) ⊆
      reachSet inst t)
    (hhi : reachSet inst t ⊆ inst.game.permReach1 π) :
    iterationSafe reachRowStep ReachRowSafe w (pInst inst) (pInst inst).r 0 t ∧
      Memory.FramedTriple w t (iterate reachRowStep (pInst inst) (pInst inst).r 0)
        ((1 + 4 * (pInst inst).r) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (escBase (pInst inst)))
        fun _ t' =>
          (∀ u : Fin inst.game.r,
            t'.mem (reachBase (pInst inst) + u.val) = 0 ∨
              t'.mem (reachBase (pInst inst) + u.val) = 1) ∧
          inst.game.permReachStep π (reachSet inst t) ⊆ reachSet inst t' ∧
          reachSet inst t' ⊆ inst.game.permReach1 π := by
  set p := pInst inst
  have ⟨_, _, _, _, hfr_t⟩ := ht_base
  exact Memory.FramedTriple.iterate
    (fun i idx' t' => idx' = i ∧
      (∀ u : Fin inst.game.r,
        t'.mem (reachBase p + u.val) = 0 ∨ t'.mem (reachBase p + u.val) = 1) ∧
      reachSet inst t ⊆ reachSet inst t' ∧
      reachSet inst t' ⊆ inst.game.permReach1 π ∧
      (∀ u : Fin inst.game.r, u.val < i →
        u ∈ inst.game.permReachStep π (reachSet inst t) → u ∈ reachSet inst t'))
    ⟨rfl, hbit, Finset.Subset.refl _, hhi, fun _ h => by omega⟩
    (fun i hi idx' t' ⟨hidx', hbit', hsub', hhi', hprog'⟩ hmod' => by
      subst idx'
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have ⟨_, _, _, _, hfr_t'⟩ := ht'_base
      have ht'_mat := ht_mat.of_modifies hfr_t hmod' fun _ hm =>
        Or.inl (by
          have := (Set.mem_Ico.mp hm).2
          wram_omega)
      let iFin : Fin inst.game.r := ⟨i, hi⟩
      have hInner := reachInnerLoop_spec iFin ht'_base ht'_mat hbit' hhi'
      obtain ⟨_, t'', _, _, hft_in, -, hoth, hbi, hmono, hsound, hseen⟩ := hInner.2.exists_eq
      refine ⟨⟨ht'_base, hi, hInner.1⟩, ?_⟩
      unfold reachRowStep
      framed_triple
      · refine ⟨rfl, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu hstep => ?_⟩
        · by_cases hui : u = iFin
          · exact hui ▸ hbi
          · exact (hoth u hui).symm ▸ hbit' u
        · simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hu' :=
            (Finset.mem_filter.mp (hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))).2
          by_cases hui : u = iFin
          · subst u
            exact hmono hu'
          · exact (hoth u hui).trans hu'
        · simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_cases hui : u = iFin
          · subst u
            exact hsound hu
          · exact hhi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hoth u hui).symm.trans hu⟩)
        · simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hui : u.val = i
          · have huf : u = iFin := Fin.ext hui
            subst u
            rw [SimpleStochasticGame.mem_permReachStep_iff] at hstep
            rcases hstep with hu_t | hrhs_pos | ⟨j, hpos_m, hj_t⟩
            · exact hmono (Finset.mem_filter.mp (hsub' hu_t)).2
            · exact hmono (Finset.mem_filter.mp
                (hsub' (hbase_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrhs_pos⟩)))).2
            · by_cases hji : j = iFin
              · exact hmono (Finset.mem_filter.mp (hsub' (hji ▸ hj_t))).2
              · exact hseen j hji hpos_m (Finset.mem_filter.mp (hsub' hj_t)).2
          · exact (hoth u (fun h => hui (congrArg Fin.val h))).trans
              (Finset.mem_filter.mp (hprog' u (by omega) hstep)).2
      · dsimp only [p]
        omega)
    (fun _ t' ⟨_, hbit', _, hhi', hprog'⟩ _ => ⟨hbit', fun u hu => hprog' u u.isLt hu, hhi'⟩)

private theorem reachPasses_spec {s1 : Memory.State} (hs1_base : ssgBaseSafe w (pInst inst) s1)
    (hs1_mat : MatCanonSM (pInst inst) (rawPermEntry inst.game π) s1)
    (hs1_reach : ∀ i : Fin inst.game.r,
      s1.mem (reachBase (pInst inst) + i.val) = if 0 < inst.game.permRhs π i then 1 else 0) :
    iterationSafe reachPassStep ReachPassSafe w (pInst inst) (pInst inst).r 0 s1 ∧
      Memory.FramedTriple w s1 (iterate reachPassStep (pInst inst) (pInst inst).r 0)
        ((1 + (pInst inst).r * (1 + 4 * (pInst inst).r)) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (escBase (pInst inst)))
        fun _ t => ∀ i : Fin inst.game.r,
          (t.mem (reachBase (pInst inst) + i.val) = 0 ∨
            t.mem (reachBase (pInst inst) + i.val) = 1) ∧
          (t.mem (reachBase (pInst inst) + i.val) = 1 ↔ i ∈ inst.game.permReach1 π) := by
  set p := pInst inst
  have ⟨_, _, _, _, hfr1⟩ := hs1_base
  let baseR : Finset (Fin inst.game.r) := Finset.univ.filter fun i => 0 < inst.game.permRhs π i
  have hbaseR_sub : baseR ⊆ inst.game.permReach1 π :=
    iterate_le_subset (inst.game.permReachStep_inc π) baseR (Nat.zero_le _)
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      (∀ i : Fin inst.game.r, t.mem (reachBase p + i.val) = 0 ∨ t.mem (reachBase p + i.val) = 1) ∧
      (inst.game.permReachStep π)^[k] baseR ⊆ reachSet inst t ∧
      reachSet inst t ⊆ inst.game.permReach1 π)
    ⟨rfl, fun i => by
        rw [hs1_reach i]
        split_ifs <;> simp,
      fun i hi => by
        simp only [Function.iterate_zero, id_eq, baseR, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs1_reach i, ite_eq_left hi]⟩,
      fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        rw [hs1_reach i] at h1
        apply hbaseR_sub
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hpos : 0 < inst.game.permRhs π i
        · exact hpos
        · rw [ite_eq_right hpos] at h1
          exact absurd h1 (by decide)⟩
    (fun k hk idx t ⟨hidx, hbit, hlow, hhi⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have ⟨_, _, _, _, hfr_t⟩ := ht_base
      have ht_mat := hs1_mat.of_modifies hfr1 hmod fun _ hm =>
        Or.inl (by
          have := (Set.mem_Ico.mp hm).2
          wram_omega)
      have hRows := reachRowLoop_spec ht_base ht_mat hbit
        ((iterate_le_subset (inst.game.permReachStep_inc π) baseR (Nat.zero_le _)).trans hlow) hhi
      obtain ⟨_, t', _, _, hft_r, -, hbit', hstep_sub, hhi'⟩ := hRows.2.exists_eq
      refine ⟨⟨ht_base, hk, hRows.1⟩, ?_⟩
      unfold reachPassStep
      framed_triple
      · refine ⟨rfl, hbit', ?_, hhi'⟩
        rw [Function.iterate_succ_apply']
        intro u hu
        apply hstep_sub
        rw [SimpleStochasticGame.mem_permReachStep_iff] at hu ⊢
        rcases hu with h1 | h2 | ⟨j, hm, hj⟩
        · exact Or.inl (hlow h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨j, hm, hlow hj⟩)
      · rw [Nat.mul_comm (1 + 4 * p.r) p.r]
        omega)
    (fun _ t ⟨_, hbit, hlow, hhi⟩ _ => fun i => ⟨hbit i,
      ⟨fun h1 => hhi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩),
       fun hmem => (Finset.mem_filter.mp (hlow hmem)).2⟩⟩)

/-! ## Stage 3: zeroing inactive rows and columns -/

private theorem permActiveTable_entry_eq {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (i : Fin G.r) (j : Fin (G.r + 1)) :
    (permActiveTable G π).entry i.val j.val =
      if hjr : j.val < G.r then
        if i ∈ G.permReach1 π ∧ ⟨j.val, hjr⟩ ∈ G.permReach1 π then rawPermEntry G π i j
        else if i.val = j.val then 2 else 0
      else if i ∈ G.permReach1 π then rawPermEntry G π i j else 0 := by
  rw [permActiveTable, halfAvgSystemTable_entry]
  dsimp only [halfAvgSystemMatrix, rawPermEntry]
  by_cases hjr : j.val < G.r
  · rw [dite_eq_left hjr, dite_eq_left hjr]
    simp only [halfAvgMMatrix, SimpleStochasticGame.permActiveMatrix, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> omega
  · rw [dite_eq_right hjr, dite_eq_right hjr]
    simp only [SimpleStochasticGame.permActiveRhs, Matrix.of_apply, dite_eq_right hjr]

private theorem zeroInactiveCell_step_spec {t' : Memory.State}
    (i : Fin inst.game.r) (j : Fin (inst.game.r + 1))
    (ht'_base : ssgBaseSafe w (pInst inst) t')
    (ht'_reach : ∀ u : Fin inst.game.r,
      (t'.mem (reachBase (pInst inst) + u.val) = 0 ∨
        t'.mem (reachBase (pInst inst) + u.val) = 1) ∧
      (t'.mem (reachBase (pInst inst) + u.val) = 1 ↔ u ∈ inst.game.permReach1 π))
    (hmat' : MatCanonSM (pInst inst)
      (fun a b =>
        if a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val) then
          (permActiveTable inst.game π).entry a.val b.val
        else rawPermEntry inst.game π a b) t') :
    ZeroInactiveCellSafe w (⟨pInst inst, i.val⟩, j.val) t' ∧
      Memory.FramedTriple w t' (zeroInactiveCellStep (⟨pInst inst, i.val⟩, j.val)) 4
        (Set.Ico (matSignBase (pInst inst)) (nextSignBase (pInst inst)))
        fun jj t'' => jj = j.val + 1 ∧
          MatCanonSM (pInst inst)
            (fun a b =>
              if a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val + 1) then
                (permActiveTable inst.game π).entry a.val b.val
              else rawPermEntry inst.game π a b) t'' := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr_t'⟩ := ht'_base
  have hi : i.val < p.r := i.isLt
  have hj : j.val < p.r + 1 := j.isLt
  have hmul : i.val * (p.r + 1) + j.val < p.r * (p.r + 1) := by stride_omega
  have hri_zero : t'.mem (reachBase p + i.val) = 0 ↔ i ∉ inst.game.permReach1 π := by
    rw [← (ht'_reach i).2]
    rcases (ht'_reach i).1 with h | h <;> simp [h]
  have hT_entry := permActiveTable_entry_eq (G := inst.game) (π := π) i j
  have hlt_iff (a : Fin inst.game.r) (b : Fin (inst.game.r + 1)) (hne : ¬(a = i ∧ b = j)) :
      (a.val < i.val ∨ a.val = i.val ∧ b.val < j.val + 1) ↔
        (a.val < i.val ∨ a.val = i.val ∧ b.val < j.val) := by
    have : ¬(a.val = i.val ∧ b.val = j.val) := fun h => hne ⟨Fin.ext h.1, Fin.ext h.2⟩
    omega
  -- Helper for branches that leave cell `(i, j)` untouched.
  have hkeep_eq (heq : (permActiveTable inst.game π).entry i.val j.val =
      rawPermEntry inst.game π i j) :
      MatCanonSM p (fun a b =>
        if a.val < i.val ∨ a.val = i.val ∧ b.val < j.val + 1 then
          (permActiveTable inst.game π).entry a.val b.val
        else rawPermEntry inst.game π a b) t' := fun a b => by
    dsimp only
    by_cases hab : a = i ∧ b = j
    · obtain ⟨ha, hb⟩ := hab
      subst a b
      rw [ite_eq_left (Or.inr ⟨rfl, Nat.lt_succ_self _⟩), heq]
      have hprev := hmat' i j
      dsimp only at hprev
      rwa [ite_eq_right (by omega)] at hprev
    · simpa only [hlt_iff a b hab] using hmat' a b
  -- Helper for branches that overwrite cell `(i, j)` with `(0, if i = j then 2 else 0)`.
  have hwrite_post (hval : (permActiveTable inst.game π).entry i.val j.val =
      if i.val = j.val then 2 else 0) :
      MatCanonSM p (fun a b =>
        if a.val < i.val ∨ a.val = i.val ∧ b.val < j.val + 1 then
          (permActiveTable inst.game π).entry a.val b.val
        else rawPermEntry inst.game π a b)
        ⟨Function.update (Function.update t'.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) 0)
          (matMagBase p + (i.val * (p.r + 1) + j.val)) (if i.val = j.val then 2 else 0),
          t'.frontier⟩ := fun a b => by
    dsimp only
    have ha := a.isLt
    have hb := b.isLt
    have hmul_ab : a.val * (p.r + 1) + b.val < p.r * (p.r + 1) := by stride_omega
    by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      rw [ite_eq_left (Or.inr ⟨rfl, Nat.lt_succ_self _⟩), hval]
      update_simp
      split_ifs <;> exact IsCanonSM.ofNat _
    · have hneq_idx : a.val * (p.r + 1) + b.val ≠ i.val * (p.r + 1) + j.val := fun h =>
        hab ((List.fin_mul_add_inj (x₁ := a) (x₂ := i) (y₁ := b) (y₂ := j)).mp h)
      update_simp
      simpa only [hlt_iff a b hab] using hmat' a b
  have hfit0 : Fits w 0 := hw.of_le (by wram_omega)
  have hfit_val : Fits w (if i.val = j.val then 2 else 0) :=
    hw.of_le (by
      have : (if i.val = j.val then 2 else 0) ≤ 2 := by split_ifs <;> decide
      wram_omega)
  refine ⟨⟨ht'_base, hi, Nat.le_of_lt_succ hj⟩, ?_⟩
  change Memory.FramedTriple w t' (zeroInactiveCellStep (⟨p, i.val⟩, j.val)) 4
    (Set.Ico (matSignBase p) (nextSignBase p)) _
  unfold zeroInactiveCellStep
  -- Branch on matrix column (`j < r`) vs RHS column (`j = r`), and active vs inactive.
  by_cases hjr : j.val < p.r
  · by_cases hor : t'.mem (reachBase p + i.val) = 0 ∨ t'.mem (reachBase p + j.val) = 0
    · framed_triple [hjr, hor]
      refine ⟨rfl, hwrite_post ?_⟩
      have hnot_both : ¬(i ∈ inst.game.permReach1 π ∧
          (⟨j.val, hjr⟩ : Fin inst.game.r) ∈ inst.game.permReach1 π) := fun ⟨h1, h2⟩ => by
        rcases hor with hz | hz
        · exact hri_zero.mp hz h1
        · have h1' : t'.mem (reachBase p + j.val) = 1 := (ht'_reach ⟨j.val, hjr⟩).2.mpr h2
          omega
      rw [hT_entry, dite_eq_left hjr, ite_eq_right hnot_both]
    · framed_triple [hjr, hor]
      have hboth : i ∈ inst.game.permReach1 π ∧
          (⟨j.val, hjr⟩ : Fin inst.game.r) ∈ inst.game.permReach1 π :=
        ⟨(ht'_reach i).2.mp ((ht'_reach i).1.resolve_left fun h => hor (.inl h)),
         (ht'_reach ⟨j.val, hjr⟩).2.mp
           ((ht'_reach ⟨j.val, hjr⟩).1.resolve_left fun h => hor (.inr h))⟩
      exact ⟨rfl, hkeep_eq (by rw [hT_entry, dite_eq_left hjr, ite_eq_left hboth])⟩
  · by_cases hor : t'.mem (reachBase p + i.val) = 0 ∨ (1 : ℕ) = 0
    · framed_triple [hjr, hor]
      refine ⟨rfl, hwrite_post ?_⟩
      have hnoti : i ∉ inst.game.permReach1 π := hri_zero.mp (hor.resolve_right (by decide))
      rw [hT_entry, dite_eq_right hjr, ite_eq_right hnoti, ite_eq_right (by omega : i.val ≠ j.val)]
    · framed_triple [hjr, hor]
      have hi_in : i ∈ inst.game.permReach1 π :=
        (ht'_reach i).2.mp ((ht'_reach i).1.resolve_left fun h => hor (.inl h))
      exact ⟨rfl, hkeep_eq (by rw [hT_entry, dite_eq_right hjr, ite_eq_left hi_in])⟩

private theorem zeroInactiveRows_spec {s2 : Memory.State}
    (hs2_base : ssgBaseSafe w (pInst inst) s2)
    (hs2_reach : ∀ i : Fin inst.game.r,
      (s2.mem (reachBase (pInst inst) + i.val) = 0 ∨
        s2.mem (reachBase (pInst inst) + i.val) = 1) ∧
      (s2.mem (reachBase (pInst inst) + i.val) = 1 ↔ i ∈ inst.game.permReach1 π))
    (hs2_mat : MatCanonSM (pInst inst) (rawPermEntry inst.game π) s2) :
    iterationSafe zeroInactiveRowStep ZeroInactiveRowSafe w (pInst inst) (pInst inst).r 0 s2 ∧
      Memory.FramedTriple w s2 (iterate zeroInactiveRowStep (pInst inst) (pInst inst).r 0)
        ((1 + 4 * ((pInst inst).r + 1)) * (pInst inst).r)
        (Set.Ico (matSignBase (pInst inst)) (nextSignBase (pInst inst)))
        fun _ t => MatCanonSM (pInst inst)
          (fun i j => (permActiveTable inst.game π).entry i.val j.val) t := by
  set p := pInst inst
  have ⟨_, _, _, _, hfr2⟩ := hs2_base
  let rawEntry := rawPermEntry inst.game π
  let T := permActiveTable inst.game π
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      MatCanonSM p (fun i j => if i.val < k then T.entry i.val j.val else rawEntry i j) t)
    ⟨rfl, fun i j => by simpa using hs2_mat i j⟩
    (fun i hi idx t ⟨hidx, hmat⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs2_base hmod
      have ⟨_, _, _, _, hfr_t⟩ := ht_base
      have hCells :
          iterationSafe zeroInactiveCellStep ZeroInactiveCellSafe w ⟨p, i⟩ (p.r + 1) 0 t ∧
          Memory.FramedTriple w t (iterate zeroInactiveCellStep ⟨p, i⟩ (p.r + 1) 0)
            (4 * (p.r + 1)) (Set.Ico (matSignBase p) (nextSignBase p)) fun _ t' =>
              MatCanonSM p
                (fun a b => if a.val < i + 1 then T.entry a.val b.val else rawEntry a b) t' :=
        Memory.FramedTriple.iterate
          (fun j jj t' => jj = j ∧
            MatCanonSM p
              (fun a b => if a.val < i ∨ (a.val = i ∧ b.val < j) then T.entry a.val b.val
                else rawEntry a b) t')
          ⟨rfl, fun a b => by simpa using hmat a b⟩
          (fun j hj jj t' ⟨hjj, hmat'⟩ hmod' => by
            subst jj
            have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
            have hnr (u : Fin inst.game.r) (hm : reachBase p + u.val ∈
                Set.Ico (matSignBase p) (nextSignBase p)) : False := by
              have := (Set.mem_Ico.mp hm).1
              have := u.isLt
              wram_omega
            refine zeroInactiveCell_step_spec ⟨i, hi⟩ ⟨j, hj⟩ ht'_base (fun u => ?_) hmat'
            have := u.isLt
            rw [hmod'.2 _ (by wram_omega) (hnr u), hmod.2 _ (by wram_omega) (hnr u)]
            exact hs2_reach u)
          (fun _ t' ⟨_, hmat'⟩ _ a b => by
            have hiff : (a.val < i ∨ a.val = i ∧ b.val < p.r + 1) ↔ a.val < i + 1 := by
              have := b.isLt
              omega
            simpa only [hiff] using hmat' a b)
      obtain ⟨_, t', _, _, hft_c, -, hmat'⟩ := hCells.2.exists_eq
      refine ⟨⟨ht_base, hi, hCells.1⟩, ?_⟩
      unfold zeroInactiveRowStep
      framed_triple)
    (fun _ t ⟨_, hmat⟩ _ i j => by
      have h := hmat i j
      dsimp only at h ⊢
      rwa [ite_eq_left i.isLt] at h)

/-- Functional and `O((r + 1) ^ 3)` memory-cost specification for `activeReachAndZeroProg`. -/
theorem activeReachAndZeroProg_spec {s1 : Memory.State}
    (hs1_base : ssgBaseSafe w (pInst inst) s1)
    (hs1_mat : MatCanonSM (pInst inst) (rawPermEntry inst.game π) s1)
    (hs1_reach : ∀ i : Fin inst.game.r,
      s1.mem (reachBase (pInst inst) + i.val) = if 0 < inst.game.permRhs π i then 1 else 0) :
    ActiveReachAndZeroSafe w (pInst inst) s1 ∧
      Memory.FramedTriple w s1 (activeReachAndZeroProg (pInst inst))
        ((1 + (pInst inst).r * (1 + 4 * (pInst inst).r)) * (pInst inst).r +
          (1 + 4 * ((pInst inst).r + 1)) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (nextSignBase (pInst inst)))
        fun _ t => MatCanonSM (pInst inst)
          (fun i j =>
            (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)).entry
              i.val j.val) t := by
  set p := pInst inst
  have ⟨_, _, _, _, hfr1⟩ := hs1_base
  have hReach := reachPasses_spec hs1_base hs1_mat hs1_reach
  obtain ⟨_, s2, _, hs2_st, hft_r, hs2_mod, hs2_reach⟩ := hReach.2.exists_eq
  have hs2_base := ssgBaseSafe_of_modifies hs1_base hs2_mod
  have hs2_mat := hs1_mat.of_modifies hfr1 hs2_mod fun _ hm =>
    Or.inl (by
      have := (Set.mem_Ico.mp hm).2
      wram_omega)
  have hZeroInact := zeroInactiveRows_spec hs2_base hs2_reach hs2_mat
  obtain ⟨_, s3, _, _, hft_z, -, hs3_mat⟩ := hZeroInact.2.exists_eq
  refine ⟨?_, ?_⟩
  · refine ⟨hs1_base, hReach.1, ?_⟩
    rw [hs2_st]
    exact hZeroInact.1
  · unfold activeReachAndZeroProg
    framed_triple

end ActiveReachSpecs

end Cslib.Algorithms.WordRAM.StochasticGame
