/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound

/-!
# Regression and Non-Vacuity Tests for `DisjointSet.LowerBound`

Kernel-checked, strictly zero-`Real` / zero-`Complex` / zero-`noncomputable` tests exercising:
1. Concrete path-compression, path-halving, and path-splitting parent maps and validity witnesses;
2. Pointwise coarsened-coloring star-lift (`colorCrossings_coarse_add_one_le`) on a concrete chain;
3. Multi-token `exists_validForestExec_hardSchedule` (including non-token cross-color pointers) and
   Tarjan–van Leeuwen lower bounds;
4. Two-sided `Nat.inverseAckermannTwo` sandwich, concrete `UnionFind.run` pincer, superlinearity,
   and linear pure-query contrast (`runSameList_total_le_linear`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.DataStructure.DisjointSet.InverseAckermannLowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.LowerBound

/-! ### 1. Concrete Chain Compressions and Star-Lift Witnesses -/

-- Depth-4 chain `0 → 1 → 2 → 3 → 4 → 4` on `Fin 5`: exact compression parent maps and validity.
example :
    let F : ColoredPointerForest 5 5 :=
      { parent := fun v => ⟨min (v.val + 1) 4, by omega⟩
        col := id
        acyclic := by decide }
    rootChain F 5 0 = [0, 1, 2, 3, 4] ∧
    colorCrossings F.col (rootChain F 5 0) = 4 ∧
    (List.finRange 5).map (fullCompressParent F 0) = [4, 4, 4, 4, 4] ∧
    (List.finRange 5).map (pathHalveChain F.parent (rootChain F 5 0)) = [2, 2, 4, 4, 4] ∧
    (List.finRange 5).map (pathSplitParent F 0) = [2, 3, 4, 4, 4] ∧
    ((∃ F', F'.parent = fullCompressParent F 0 ∧ IsValidPathRewire F F' 0) ∧
     (∃ F', F'.parent = pathHalveChain F.parent (rootChain F 5 0) ∧ IsValidPathRewire F F' 0) ∧
     (∃ F', F'.parent = pathSplitParent F 0 ∧ IsValidPathRewire F F' 0)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, exists_standardCompressions_valid _ 0⟩

-- Concrete 2-block × 2-color star-lift witness: `0 → 1 → 2 → 2` has 1 coarse crossing and 2 fine.
example :
    let F : ColoredPointerForest (2 * 2) 3 :=
      { parent := fun v => ⟨min (v.val + 1) 2, by omega⟩
        col := fun v => ⟨v.val, by omega⟩
        acyclic := by decide }
    let coarseCol : Fin 3 → Fin 2 := fun u =>
      ⟨(F.col u).val / 2, Nat.div_lt_of_lt_mul (F.col u).isLt⟩
    colorCrossings coarseCol (rootChain F 3 0) = 1 ∧
    colorCrossings F.col (rootChain F 3 0) = 2 ∧
    colorCrossings coarseCol (rootChain F 3 0) + 1 ≤ colorCrossings F.col (rootChain F 3 0) :=
  ⟨by decide, by decide,
    colorCrossings_coarse_add_one_le _ 0 (by decide) (by decide)⟩

/-! ### 2. Schedule Parameters, Multi-Token Hard Execution, and Halving/Splitting -/

-- Concrete values of `hardRank` and `hardFindCount` at levels `k = 1, 2`.
example :
    hardRank 0 5 = 0 ∧
    hardRank 1 3 = 6 ∧
    hardRank 2 0 = 2 ∧
    hardRank 2 1 = 4 ∧
    hardRank 2 2 = 12 ∧
    hardFindCount 1 2 = 32 ∧
    hardFindCount 2 1 = 4 ∧
    hardFindCount 2 2 = 2048 := by
  have h20 : hardRank 2 0 = 2 := by rw [hardRank]
  have h21 : hardRank 2 1 = 4 := by
    rw [hardRank, h20]
    dsimp only
    rw [hardRank]
  have h22 : hardRank 2 2 = 12 := by
    rw [hardRank, h21]
    dsimp only
    rw [hardRank]
  refine ⟨by rw [hardRank], by rw [hardRank], h20, h21, h22, ?_, ?_, ?_⟩
  · simp only [hardFindCount, show hardRank 1 2 = 4 from by rw [hardRank]]
  · simp only [hardFindCount, h21]
  · simp only [hardFindCount, h22]

-- Multi-token instantiation (`V = 2 * N`, two physical nodes per color, with cross-color parent
-- pointers on non-token nodes) at `(k, d) = (2, 1)`, forcing `8 ≤ crossSteps` across `4` finds.
example :
    let N := 2 ^ hardRank 2 1
    let p₀ : Fin (2 * N) → Fin (2 * N) := fun u =>
      if u.val < N then u else ⟨0, Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩
    let F₀ : ColoredPointerForest N (2 * N) :=
      { parent := p₀
        col := fun u => ⟨u.val % N, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        acyclic := fun v => by
          have hNpos : 0 < N := Nat.pow_pos (by decide)
          have hidem : ∀ u : Fin (2 * N), p₀ (p₀ u) = p₀ u := fun u => by
            dsimp only [p₀]
            by_cases hu : u.val < N
            · simp only [hu, ↓reduceIte]
            · simp only [hu, ↓reduceIte, hNpos]
          have hiter : ∀ k : ℕ, 1 ≤ k → p₀^[k] v = p₀ v := fun k hk => by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [Function.iterate_succ_apply, Function.iterate_fixed (hidem v)]
          rw [hiter (2 * N) (by omega)]
          exact hidem v }
    let pol : AdversaryPolicy N (2 * N) :=
      { firstWins := fun _ r₁ r₂ => decide (r₁.val < r₂.val)
        rewire := fun F _ => F
        valid_rewire := fun F v => IsValidPathRewire.refl F v }
    ∃ (F₁ : ColoredPointerForest N (2 * N)) (grk₁ : Fin (2 * N) → ℕ) (crossSteps : ℕ),
      IsValidForestExec pol F₀ F₁ (2 ^ hardRank 2 1 - 1) (hardFindCount 2 1) crossSteps ∧
      IsValidRankedForestExec pol F₀ (fun _ => 0) F₁ grk₁ (2 ^ hardRank 2 1 - 1)
        (hardFindCount 2 1) crossSteps ∧
      2 * hardFindCount 2 1 ≤ crossSteps :=
  let N := 2 ^ hardRank 2 1
  have hmod : ∀ c : Fin N, c.val % N = c.val := fun c => Nat.mod_eq_of_lt c.isLt
  exists_validForestExec_hardSchedule (by decide) 1 _ _
    (fun c => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_mul_of_pos_left N (by decide))⟩)
    (fun c => Fin.ext (hmod c))
    (fun c => by simp only [c.isLt, ↓reduceIte])

-- Binder-free instantiation of path halving and path splitting `Ω(m · α(m, N))` at `(3, 2)`
-- universally quantified over all root-link tie-breaking rules `firstWins` (equal-ghost-rank
-- executions with `N - 1` links and unpadded bounds).
example :
    let d := 4 ^ (3 - 1) * 2
    let N := 2 ^ hardRank 3 d
    let m := (N - 1) + 2 * N
    let F₀ : ColoredPointerForest N N := ⟨id, id, fun _ => rfl⟩
    (∀ firstWins : (Fin N → Fin N) → Fin N → Fin N → Bool,
      ∃ (polHalve : AdversaryPolicy N N) (F₁ : ColoredPointerForest N N)
          (grk₁ : Fin N → ℕ) (crossSteps : ℕ),
        polHalve.firstWins = firstWins ∧
        (∀ F v, (polHalve.rewire F v).parent = pathHalveChain F.parent (rootChain F N v)) ∧
        IsValidForestExec polHalve F₀ F₁ (N - 1) (2 * N) crossSteps ∧
        IsValidRankedForestExec polHalve F₀ (fun _ => 0) F₁ grk₁ (N - 1) (2 * N) crossSteps ∧
        3 * (2 * N) ≤ crossSteps ∧
        m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps) ∧
    (∀ firstWins : (Fin N → Fin N) → Fin N → Fin N → Bool,
      ∃ (polSplit : AdversaryPolicy N N) (F₁ : ColoredPointerForest N N)
          (grk₁ : Fin N → ℕ) (crossSteps : ℕ),
        polSplit.firstWins = firstWins ∧
        (∀ F v, (polSplit.rewire F v).parent = pathSplitParent F v) ∧
        IsValidForestExec polSplit F₀ F₁ (N - 1) (2 * N) crossSteps ∧
        IsValidRankedForestExec polSplit F₀ (fun _ => 0) F₁ grk₁ (N - 1) (2 * N) crossSteps ∧
        3 * (2 * N) ≤ crossSteps ∧
        m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps) :=
  pathHalving_and_pathSplitting_omega_inverseAckermann (k := 3) (q := 2) (by decide) (by decide)

/-! ### 3. Two-Parameter Pincer, Superlinearity, and Pure-Query Contrast -/

-- Concrete sandwich check `5 ≤ α(m, N) ≤ 6` and live `UnionFind.run` pincer at `(k, q) = (4, 3)`.
example :
    let N := 2 ^ hardRank 4 (4 ^ 3 * 3)
    let m := (N - 1) + 3 * N
    5 ≤ Nat.inverseAckermannTwo m N ∧
    Nat.inverseAckermannTwo m N ≤ 6 ∧
    ∃ client : (spec N).Client PUnit,
      let hist := (spec N).clientHistory (Partition.discrete N) client
      let steps := total id (UnionFind.run (UnionFind.init N) client).traces
      hist.length = m ∧ hist.length / N = 3 ∧
      hist.length * Nat.inverseAckermannTwo hist.length N ≤ 2 * steps ∧
      steps ≤ hist.length * (5 * Nat.inverseAckermannTwo hist.length N + 2) := by
  refine ⟨le_inverseAckermannTwo_hardParams (k := 4) (q := 3) (by decide) (by decide),
    inverseAckermannTwo_hardParams_le (k := 4) (q := 3) (by decide), ?_⟩
  obtain ⟨client, hlen, hdiv, _, _, hlb, hub⟩ :=
    unionFind_twoParam_inverseAckermann_pincer (k := 4) (q := 3) (by decide) (by decide)
  exact ⟨client, hlen, by rwa [hlen], by rwa [hlen], by rwa [hlen]⟩

-- Concrete superlinearity instantiation at density `q = 2`: no bound `100 * m` holds universally.
example :
    ∃ (n : ℕ) (client : (spec n).Client PUnit),
      let m := ((spec n).clientHistory (Partition.discrete n) client).length
      2 * n ≤ m ∧ 100 * m < total id (UnionFind.run (UnionFind.init n) client).traces := by
  have hnot := not_exists_linear_bound_unionFind 2
  by_contra hall
  refine hnot ⟨100, fun n client hqm => Nat.le_of_not_gt fun hgt => ?_⟩
  exact hall ⟨n, client, hqm, hgt⟩

-- Concrete pure-query execution after building a 4-node tree: verifies both exact trace and bound.
example :
    let build : (spec 4).Client PUnit := do
      let _ ← union 0 1
      let _ ← union 2 3
      let _ ← union 0 2
    let rBuild := UnionFind.run (UnionFind.init 4) build
    let qs : List (Fin 4 × Fin 4) := [(0, 3), (0, 2), (1, 3), (0, 1), (2, 3)]
    let rSame := UnionFind.run rBuild.state (runSameList qs)
    total id rSame.traces = 18 ∧
    total id rSame.traces ≤ 4 * qs.length + 4 :=
  ⟨by decide, runSameList_total_le_linear _ [(0, 3), (0, 2), (1, 3), (0, 1), (2, 3)]⟩

end CslibFrontierTests.DataStructure.DisjointSet.InverseAckermannLowerBound
