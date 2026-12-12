/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ColoredForest
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ForestTrace
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.HardSchedule
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.AckermannSandwich
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.UnionFindCoupling
import CslibFrontier.DataStructure.DisjointSet.Tarjan

/-!
# Zero-`Real` `Ω(m · α(m, n))` Lower Bound and Two-Parameter Pincer for Disjoint Sets

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` matching inverse-Ackermann lower bound
complementing the amortized upper bound of [Tarjan1975], [Seidel2006], and [CLRS2009] across
separable ancestor-rewiring pointer forests ([Tarjan1977]; [Tarjan1979]; [TarjanVanLeeuwen1984]):

1. **Separable Ancestor-Rewiring Colored Pointer Forests (`ColoredForest`):** explicit full path
   compression, Tarjan–van Leeuwen path halving, and path splitting ([TarjanVanLeeuwen1984]),
   together with the pointwise coarsened-color star-lift lemma.
2. **Adversarial Policies, Ranked Traces, and Tournaments (`ForestTrace`):** `AdversaryPolicy`,
   `IsValidForestExec`, `IsValidRankedForestExec`, ghost-ranked `ForestTrace` combinators,
   equal-rank pairing tournaments, block/star lifting, and multi-token patching.
3. **Primitive-Recursive Hard Schedule (`HardSchedule`):** the schedule `hardRank k d` and
   `hardFindCount k d` ([Tarjan1977]; [Tarjan1979]) forcing `k * hardFindCount k d` color-changing
   pointer traversals under every adversarial tie-breaking and path-rewiring policy.
4. **Ackermann Growth Sandwich (`AckermannSandwich`):** two-sided comparison between `hardRank` and
   `Nat.ackermann` establishing `k + 1 ≤ α(m, N) ≤ k + 2`.
5. **Concrete `UnionFind.run` Coupling and Pure-Query Potential (`UnionFindCoupling`):** compiles
   ranked traces into live `UnionFind.run (UnionFind.init N)` clients and bounds pure `same`
   sequences via the `deepSet` cardinality potential.

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.ColoredPointerForest`: separable colored
  parent-pointer forest on `Fin V` colored by `Fin K`.
* `Cslib.DataStructure.DisjointSet.LowerBound.rootChain`: fuel-bounded root-directed parent chain
  from a query node.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings`: count of color-changing parent edges
  along a node chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidPathRewire`: valid strict-ancestor rewiring
  relation along a find chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.fullCompressParent`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathHalveChain`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathSplitParent`: computable parent maps for full
  compression, path halving, and path splitting.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardRank`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardFindCount`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardSize`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardOpCount`: primitive-recursive schedule parameters.
* `Cslib.DataStructure.DisjointSet.LowerBound.AdversaryPolicy`,
  `Cslib.DataStructure.DisjointSet.LowerBound.IsValidForestExec`,
  `Cslib.DataStructure.DisjointSet.LowerBound.IsValidRankedForestExec`: adversarial tie-breaking /
  rewiring policies and operational forest executions (tracking link count, query count, color
  crossings, and equal-ghost-rank linking).
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList`: client executing a sequence of pure
  equivalence queries.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.exists_standardCompressions_valid`: full compression,
  path halving, and path splitting preserve acyclicity and satisfy `IsValidPathRewire`.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings_coarse_add_one_le`: pointwise
  coarsened-coloring star-lift inequality.
* `Cslib.DataStructure.DisjointSet.LowerBound.exists_validForestExec_hardSchedule`: universal
  `k * hardFindCount k d` crossing lower bound across every multi-token forest and
  `AdversaryPolicy`.
* `Cslib.DataStructure.DisjointSet.LowerBound.pathHalving_and_pathSplitting_omega_inverseAckermann`:
  two-parameter `Ω(m · α(m, N))` lower bound for exact path halving and exact path splitting
  ([TarjanVanLeeuwen1984]).
* `Cslib.DataStructure.DisjointSet.LowerBound.inverseAckermannTwo_hardParams_le`,
  `Cslib.DataStructure.DisjointSet.LowerBound.le_inverseAckermannTwo_hardParams`: two-sided
  sandwich `k + 1 ≤ α(m, N) ≤ k + 2`.
* `Cslib.DataStructure.DisjointSet.LowerBound.unionFind_twoParam_inverseAckermann_pincer`: tight
  two-parameter `Θ(m · α(m, N))` pincer on concrete `UnionFind.run`.
* `Cslib.DataStructure.DisjointSet.LowerBound.not_exists_linear_bound_unionFind`: superlinearity of
  `UnionFind.run` at every density `q : ℕ`.
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList_total_le_linear`: linear
  `4 * qs.length + n` step bound for pure `same` sequences.

## Implementation notes

This umbrella module re-exports the five infrastructure submodules under
`CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound` and proves all nine headline
results in one defining module so downstream clients and result registries import a single entry
point. Reducible abbreviations `hardSize`, `hardOpCount`, and `ColoredPointerForest.discrete` keep
every public theorem statement free of inline `let` bindings while preserving definitional
compatibility.

## References

* [CLRS2009]
* [Seidel2006]
* [Tarjan1975]
* [Tarjan1977]
* [Tarjan1979]
* [TarjanVanLeeuwen1984]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### Standard compression validity and coarsened-coloring star-lift -/

/-- Full path compression, path halving, and path splitting each preserve acyclicity and satisfy
`IsValidPathRewire` with their exact computable parent arrays. -/
theorem exists_standardCompressions_valid {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    (∃ F' : ColoredPointerForest K V,
      F'.parent = fullCompressParent F v ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathHalveChain F.parent (rootChain F V v) ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathSplitParent F v ∧ IsValidPathRewire F F' v) :=
  ⟨⟨(fullCompressParent_valid F v).toForest, rfl,
      (fullCompressParent_valid F v).isValidPathRewire⟩,
   ⟨(pathHalveChain_valid F v).toForest, rfl,
      (pathHalveChain_valid F v).isValidPathRewire⟩,
   ⟨(pathSplitParent_valid F v).toForest, rfl,
      (pathSplitParent_valid F v).isValidPathRewire⟩⟩

/-- **Pointwise Coarsened-Coloring Star-Lift Lemma:** when every node of fine color `F.col v` has
its parent in the same coarse `blockSize`-block while the root of `v` has a distinct fine color,
fine color crossings exceed coarse block crossings by at least `1`. -/
theorem colorCrossings_coarse_add_one_le {numBlocks blockSize V : ℕ}
    (F : ColoredPointerForest (numBlocks * blockSize) V) (v : Fin V)
    (hlocal : ∀ u : Fin V, F.col u = F.col v →
      (F.col (F.parent u)).val / blockSize = (F.col v).val / blockSize)
    (hne_root : F.col (F.parent^[V] v) ≠ F.col v) :
    colorCrossings (coarseColor ∘ F.col) (rootChain F V v) + 1 ≤
      colorCrossings F.col (rootChain F V v) :=
  colorCrossings_coarse_chain_le F coarseColor v (fun u hu => Fin.ext (hlocal u hu)) hne_root

/-! ### Universal separable ancestor-rewiring lower bound -/

/-- **Universal Separable Ancestor-Rewiring Lower Bound** (in the memoryless-on-forest-state
strict-ancestor-rewiring model `AdversaryPolicy`, cf. [Tarjan1977]; [Tarjan1979]): for all `k ≥ 1`,
`d : ℕ`, every valid multi-token forest `F₀` with one root token per color, and every
`AdversaryPolicy`, there exists a valid execution performing `2 ^ hardRank k d - 1` equal-ghost-rank
root links (so each merged root combines `2 ^ r` root tokens at ghost rank `r`, independent of
pre-existing physical component sizes or heights in `F₀`) and issuing `hardFindCount k d` queries
traversing at least `k * hardFindCount k d` color-changing parent pointers. -/
theorem exists_validForestExec_hardSchedule {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {V : ℕ}
    (pol : AdversaryPolicy (2 ^ hardRank k d) V)
    (F₀ : ColoredPointerForest (2 ^ hardRank k d) V)
    (tok : Fin (2 ^ hardRank k d) → Fin V)
    (htok : ∀ c : Fin (2 ^ hardRank k d), F₀.col (tok c) = c)
    (hroot : ∀ c : Fin (2 ^ hardRank k d), F₀.parent (tok c) = tok c) :
    ∃ (F₁ : ColoredPointerForest (2 ^ hardRank k d) V) (grk₁ : Fin V → ℕ) (crossSteps : ℕ),
      IsValidForestExec pol F₀ F₁ (2 ^ hardRank k d - 1) (hardFindCount k d) crossSteps ∧
      IsValidRankedForestExec pol F₀ (fun _ => 0) F₁ grk₁ (2 ^ hardRank k d - 1)
        (hardFindCount k d) crossSteps ∧
      k * hardFindCount k d ≤ crossSteps := by
  let G₀ : ColoredPointerForest (2 ^ hardRank k d) V := ⟨id, F₀.col, fun _ => rfl⟩
  have hinit : ScheduleInit (D := 2 * d) 0 G₀ (fun _ => 0) tok (fun c _ => tok c) :=
    ⟨htok, fun _ => rfl, fun _ => rfl, fun c _ => htok c,
      fun _ _ => Function.iterate_id V ▸ rfl, fun _ => rfl⟩
  obtain ⟨_, grk₁, ps, crossSteps, _, hsched⟩ :=
    hardSchedule_aux k hk d 0 (patchPolicy pol tok F₀) G₀ (fun _ => 0) tok (fun c _ => tok c) hinit
  have hcl₀ : ∀ u, (∃ c, u = tok c) → ∃ c, G₀.parent u = tok c := fun _ h => h
  have hpf₀ : patchForest tok F₀ G₀ hcl₀ = F₀ := by
    apply ColoredPointerForest.ext
    · funext u
      change patchParent tok F₀.parent G₀.parent u = F₀.parent u
      by_cases hu : ∃ c, u = tok c
      · obtain ⟨c, rfl⟩ := hu
        rw [patchParent, ite_eq_left ⟨c, rfl⟩]
        exact (hroot c).symm
      · exact ite_eq_right hu
    · rfl
  obtain ⟨F₁, hexec⟩ := hsched.trace.toExec_patch hcl₀ fun v hv => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨p.1, rfl⟩
  rw [hpf₀, List.length_map, hsched.ps_length] at hexec
  exact ⟨F₁, grk₁, crossSteps, hexec.toExec, hexec, hsched.crossings_ge⟩

/-! ### Two-sided inverse-Ackermann sandwich and path halving / splitting -/

/-- Upper bound `Nat.inverseAckermannTwo m N ≤ k + 2` for all `k ≥ 1` and `q : ℕ`. -/
theorem inverseAckermannTwo_hardParams_le {k q : ℕ} (hk : 1 ≤ k) :
    Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) ≤ k + 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- Degenerate density `q = 0`: `hardOpCount k 0 / hardSize k 0 = 0` and `hardRank k 0 ≤ 2`.
    rw [Nat.inverseAckermannTwo, Nat.inverseAckermannAt_le_iff (by omega),
      hardParams_div k 0, max_eq_right (Nat.le_refl 1)]
    have hrk0 : hardRank k 0 ≤ 2 := by
      rcases k with _ | _ | k'
      · omega
      · simp [hardRank_one]
      · simp [hardRank_succ_succ_zero]
    have hlog : Nat.log 2 (hardSize k 0) = hardRank k 0 := by
      simp only [hardSize, Nat.mul_zero]
      exact Nat.log_pow (b := 2) (by decide) _
    have hack : 7 ≤ Nat.ackermann (k + 2) 1 :=
      (by decide : 7 ≤ Nat.ackermann 2 1).trans (Nat.ackermann_monotone_left 1 (by omega))
    rw [hlog]
    omega
  · -- Positive density `q ≥ 1`: apply `hardRank_lt_ackermann_upper` and `ackermann_apply_le_succ`.
    rw [Nat.inverseAckermannTwo, Nat.inverseAckermannAt_le_iff (by omega),
      hardParams_div k q, max_eq_right (Nat.succ_pos q)]
    have hlog : Nat.log 2 (hardSize k q) = hardRank k (4 ^ (k - 1) * q) :=
      Nat.log_pow (b := 2) (by decide) _
    rw [hlog]
    set d := 4 ^ (k - 1) * q
    have hrk : hardRank k d < Nat.ackermann (k + 1) (2 * d + 2) :=
      hardRank_lt_ackermann_upper k d
    have hk_eq : (k - 1) + 2 = k + 1 := by omega
    have hd_le : 2 * d + 3 ≤ Nat.ackermann (k + 1) (q + 1) := by
      have h := two_mul_four_pow_lt_ackermann q (k - 1)
      rwa [hk_eq] at h
    have hq_le : q + 1 < Nat.ackermann (k + 1) (2 * d + 2) := by
      have hqd : q ≤ d := Nat.le_mul_of_pos_left q (Nat.pow_pos (by decide))
      exact lt_of_le_of_lt (by omega) (Nat.lt_ackermann (k + 1) (2 * d + 2))
    have hdouble :
        2 * Nat.ackermann (k + 1) (2 * d + 2) + 2 < Nat.ackermann (k + 1) (2 * d + 3) :=
      two_mul_ackermann_lt_succ (k := k + 1) (by omega) (2 * d + 2)
    have hstep : Nat.ackermann (k + 1) (2 * d + 3) ≤ Nat.ackermann (k + 2) (q + 1) :=
      ackermann_apply_le_succ hd_le
    omega

/-- Lower bound `k + 1 ≤ Nat.inverseAckermannTwo m N` for all `k ≥ 2, q ≥ 1`. -/
theorem le_inverseAckermannTwo_hardParams {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    k + 1 ≤ Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) := by
  refine Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => ?_)
  have hlt := (Nat.inverseAckermannAt_le_iff (k := k) (by omega)).mp hle
  rw [hardParams_div k q, max_eq_right (Nat.succ_pos q),
    Nat.log_pow (b := 2) (by decide)] at hlt
  have hge : Nat.ackermann k (q + 1) ≤ hardRank k (4 ^ (k - 1) * q) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    cases k' with
    | zero =>
      exact (ackermann_two_le_hardRank (q + 1)).trans (hardRank_mono_right 2 (by omega))
    | succ k₀ =>
      have hp : 16 ≤ 4 ^ (k₀ + 2) := by
        calc (16 : ℕ) = 4 ^ 2 := rfl
          _ ≤ 4 ^ (k₀ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 16 * q ≤ 4 ^ (k₀ + 2) * q := Nat.mul_le_mul_right q hp
      exact (ackermann_le_hardRank_ge_three k₀ (q + 1)).trans
        (hardRank_mono_right (k₀ + 3) (by
          simp only [Nat.succ_sub_one]
          omega))
  omega

/-- **Tarjan–van Leeuwen Path-Halving and Path-Splitting `Ω(m · α(m, N))` Lower Bound**
([TarjanVanLeeuwen1984]): on the discrete forest of size `N = hardSize k q` (`k, q ≥ 1`), for
**every** root-link tie-breaking rule `firstWins`, both exact path halving and exact path splitting
give valid `AdversaryPolicy` instances and admit valid ranked executions (`IsValidRankedForestExec`
from initial ghost rank `fun _ => 0`, alongside `IsValidForestExec`) performing `N - 1`
equal-ghost-rank root links and `q * N` finds whose unpadded color-changing traversals satisfy
`k * (q * N) ≤ crossSteps` and
`hardOpCount k q * (Nat.inverseAckermannTwo (hardOpCount k q) N - 2) ≤ 2 * crossSteps`. -/
theorem pathHalving_and_pathSplitting_omega_inverseAckermann {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (∀ firstWins : (Fin (hardSize k q) → Fin (hardSize k q)) →
        Fin (hardSize k q) → Fin (hardSize k q) → Bool,
      ∃ (polHalve : AdversaryPolicy (hardSize k q) (hardSize k q))
        (F₁ : ColoredPointerForest (hardSize k q) (hardSize k q))
        (grk₁ : Fin (hardSize k q) → ℕ) (crossSteps : ℕ),
        polHalve.firstWins = firstWins ∧
        (∀ F v, (polHalve.rewire F v).parent =
          pathHalveChain F.parent (rootChain F (hardSize k q) v)) ∧
        IsValidForestExec polHalve (ColoredPointerForest.discrete (hardSize k q)) F₁
          (hardSize k q - 1) (q * hardSize k q) crossSteps ∧
        IsValidRankedForestExec polHalve (ColoredPointerForest.discrete (hardSize k q))
          (fun _ => 0) F₁ grk₁ (hardSize k q - 1) (q * hardSize k q) crossSteps ∧
        k * (q * hardSize k q) ≤ crossSteps ∧
        hardOpCount k q * (Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) - 2) ≤
          2 * crossSteps) ∧
    (∀ firstWins : (Fin (hardSize k q) → Fin (hardSize k q)) →
        Fin (hardSize k q) → Fin (hardSize k q) → Bool,
      ∃ (polSplit : AdversaryPolicy (hardSize k q) (hardSize k q))
        (F₁ : ColoredPointerForest (hardSize k q) (hardSize k q))
        (grk₁ : Fin (hardSize k q) → ℕ) (crossSteps : ℕ),
        polSplit.firstWins = firstWins ∧
        (∀ F v, (polSplit.rewire F v).parent = pathSplitParent F v) ∧
        IsValidForestExec polSplit (ColoredPointerForest.discrete (hardSize k q)) F₁
          (hardSize k q - 1) (q * hardSize k q) crossSteps ∧
        IsValidRankedForestExec polSplit (ColoredPointerForest.discrete (hardSize k q))
          (fun _ => 0) F₁ grk₁ (hardSize k q - 1) (q * hardSize k q) crossSteps ∧
        k * (q * hardSize k q) ≤ crossSteps ∧
        hardOpCount k q * (Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) - 2) ≤
          2 * crossSteps) := by
  set d := 4 ^ (k - 1) * q
  set N := hardSize k q
  set m := hardOpCount k q
  have hM : hardFindCount k d = q * N := hardFindCount_hardParams k q
  have halpha0 : Nat.inverseAckermannTwo m N ≤ k + 2 := inverseAckermannTwo_hardParams_le hk
  have halpha : Nat.inverseAckermannTwo m N - 2 ≤ k := by omega
  have hm_le : m ≤ 2 * (q * N) := by
    have hN_le : N ≤ q * N := Nat.le_mul_of_pos_left N hq
    have hm_def : m = (N - 1) + q * N := rfl
    omega
  have hbound : ∀ crossSteps : ℕ, k * (q * N) ≤ crossSteps →
      m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps := fun cs hcs => by
    calc m * (Nat.inverseAckermannTwo m N - 2)
        ≤ (2 * (q * N)) * k := Nat.mul_le_mul hm_le halpha
      _ = 2 * (k * (q * N)) := by
          rw [Nat.mul_assoc 2 (q * N) k, Nat.mul_comm (q * N) k]
      _ ≤ 2 * cs := Nat.mul_le_mul_left 2 hcs
  refine ⟨fun firstWins => ?_, fun firstWins => ?_⟩
  · let polHalve : AdversaryPolicy N N :=
      ⟨firstWins,
       fun F v => (pathHalveChain_valid F v).toForest,
       fun F v => (pathHalveChain_valid F v).isValidPathRewire⟩
    obtain ⟨F₁h, grk₁h, csh, hexh, hrankh, hleh⟩ := exists_validForestExec_hardSchedule hk d
      polHalve (ColoredPointerForest.discrete N) id (fun _ => rfl) (fun _ => rfl)
    rw [hM] at hexh hrankh hleh
    exact ⟨polHalve, F₁h, grk₁h, csh, rfl, fun _ _ => rfl, hexh, hrankh, hleh, hbound csh hleh⟩
  · let polSplit : AdversaryPolicy N N :=
      ⟨firstWins,
       fun F v => (pathSplitParent_valid F v).toForest,
       fun F v => (pathSplitParent_valid F v).isValidPathRewire⟩
    obtain ⟨F₁s, grk₁s, css, hexs, hranks, hles⟩ := exists_validForestExec_hardSchedule hk d
      polSplit (ColoredPointerForest.discrete N) id (fun _ => rfl) (fun _ => rfl)
    rw [hM] at hexs hranks hles
    exact ⟨polSplit, F₁s, grk₁s, css, rfl, fun _ _ => rfl, hexs, hranks, hles, hbound css hles⟩

/-! ### Exact two-parameter `UnionFind.run` pincer, superlinearity, and pure-query contrast -/

/-- **Exact Two-Parameter `Θ(m · Nat.inverseAckermannTwo m n)` Pincer on Live `UnionFind.run`**
([Tarjan1975]; [Tarjan1979]): for all `k ≥ 2, q ≥ 1`, some client on `N = hardSize k q` elements
of length `m = hardOpCount k q` achieves `k + 1 ≤ α(m, N) ≤ k + 2` and forces
`m * α(m, N) ≤ 2 * steps` alongside `steps ≤ m * (5 * α(m, N) + 2)`. -/
theorem unionFind_twoParam_inverseAckermann_pincer {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ client : (spec (hardSize k q)).Client PUnit,
      ((spec (hardSize k q)).clientHistory
        (Partition.discrete (hardSize k q)) client).length = hardOpCount k q ∧
      hardOpCount k q / hardSize k q = q ∧
      k + 1 ≤ Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) ∧
      Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) ≤ k + 2 ∧
      hardOpCount k q * Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) ≤
        2 * total id (UnionFind.run (UnionFind.init (hardSize k q)) client).traces ∧
      total id (UnionFind.run (UnionFind.init (hardSize k q)) client).traces ≤
        hardOpCount k q *
          (5 * Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) + 2) := by
  -- Extract a hard schedule under `ufPolicy` and replay it as a concrete `UnionFind.run` client.
  set d := 4 ^ (k - 1) * q
  set N := hardSize k q
  obtain ⟨_, _, ps, crossSteps, _, hsched⟩ :=
    hardSchedule_aux k (by omega) d 0 (ufPolicy N) (ColoredPointerForest.discrete N) (fun _ => 0)
      id (fun c _ => c)
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ _ => Function.iterate_id N ▸ rfl, fun _ => rfl⟩
  obtain ⟨client, hlen, hsteps_ge⟩ :=
    trace_to_unionFind_client (hsched.trace.mono fun _ _ => trivial) rfl
      (UnionFind.init N) (Partition.discrete N)
      (fun u => UnionFind.parent_ofSize N u.val)
      (fun u => UnionFind.rank_ofSize N u.val)
  have hM : hardFindCount k d = q * N := hardFindCount_hardParams k q
  have hcross_le : k * (q * N) ≤ crossSteps := hM ▸ hsched.crossings_ge
  rw [List.length_map, hsched.ps_length, hM] at hlen hsteps_ge
  -- Combine the two-sided inverse-Ackermann sandwich with the lower and Tarjan upper bounds.
  have hlo : k + 1 ≤ Nat.inverseAckermannTwo (hardOpCount k q) N :=
    le_inverseAckermannTwo_hardParams hk hq
  have hhi : Nat.inverseAckermannTwo (hardOpCount k q) N ≤ k + 2 :=
    inverseAckermannTwo_hardParams_le (by omega)
  have hm_le : hardOpCount k q ≤ 2 * (q * N) := by
    have hN_le : N ≤ q * N := Nat.le_mul_of_pos_left N hq
    have hm_def : hardOpCount k q = (N - 1) + q * N := rfl
    omega
  have hlb : hardOpCount k q * Nat.inverseAckermannTwo (hardOpCount k q) N ≤
      2 * total id (UnionFind.run (UnionFind.init N) client).traces := by
    calc hardOpCount k q * Nat.inverseAckermannTwo (hardOpCount k q) N
        ≤ (2 * (q * N)) * (k + 2) := Nat.mul_le_mul hm_le hhi
      _ = 2 * (2 * (q * N) + k * (q * N)) := by
          rw [Nat.mul_add 2 (2 * (q * N)) (k * (q * N)), Nat.mul_add (2 * (q * N)) k 2,
            Nat.mul_assoc 2 (q * N) k, Nat.mul_comm (q * N) k,
            Nat.mul_comm (2 * (q * N)) 2, Nat.add_comm]
      _ ≤ 2 * (2 * (q * N) + crossSteps) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hcross_le _)
      _ ≤ 2 * total id (UnionFind.run (UnionFind.init N) client).traces :=
          Nat.mul_le_mul_left 2 hsteps_ge
  obtain ⟨_, _, hub⟩ := UnionFind.tarjan_run_two_param client
  have hub' : total id (UnionFind.run (UnionFind.init N) client).traces ≤
      hardOpCount k q * (5 * Nat.inverseAckermannTwo (hardOpCount k q) N + 2) := by
    change total id (UnionFind.run (UnionFind.init N) client).traces ≤
      ((spec N).clientHistory (Partition.discrete N) client).length *
        (5 * Nat.inverseAckermannTwo
          ((spec N).clientHistory (Partition.discrete N) client).length N + 2) at hub
    rwa [hlen] at hub
  exact ⟨client, hlen, hardParams_div k q, hlo, hhi, hlb, hub'⟩

/-- **Tarjan Superlinearity Theorem:** at every fixed density `q : ℕ`, no linear bound `C * m`
holds on the step cost of `UnionFind.run (UnionFind.init n)` across clients with `q * n ≤ m`. -/
theorem not_exists_linear_bound_unionFind (q : ℕ) :
    ¬ ∃ C : ℕ, ∀ (n : ℕ) (client : (spec n).Client PUnit),
      q * n ≤ ((spec n).clientHistory (Partition.discrete n) client).length →
      total id (UnionFind.run (UnionFind.init n) client).traces ≤
        C * ((spec n).clientHistory (Partition.discrete n) client).length := by
  rintro ⟨C, hC⟩
  let q' := max 1 q
  have hq' : 1 ≤ q' := Nat.le_max_left 1 q
  let k := 2 * C + 2
  let N := hardSize k q'
  obtain ⟨client, hlen, _, hlo, _, hlb, _⟩ :=
    unionFind_twoParam_inverseAckermann_pincer (k := k) (q := q') (by omega) hq'
  let m := ((spec N).clientHistory (Partition.discrete N) client).length
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ 2 (by decide)
  have hqm' : q' * N ≤ m := by
    change q' * N ≤ ((spec N).clientHistory (Partition.discrete N) client).length
    rw [hlen]
    exact Nat.le_add_left _ _
  have hqm : q * N ≤ m := (Nat.mul_le_mul_right N (Nat.le_max_right 1 q)).trans hqm'
  have hm_pos : 1 ≤ m := (Nat.mul_le_mul hq' hN_pos).trans hqm'
  have hub := hC N client hqm
  have hlo' : 2 * C + 3 ≤ Nat.inverseAckermannTwo m N := by
    change 2 * C + 3 ≤ Nat.inverseAckermannTwo
      ((spec N).clientHistory (Partition.discrete N) client).length N
    rwa [hlen]
  have hlb' : m * Nat.inverseAckermannTwo m N ≤
      2 * total id (UnionFind.run (UnionFind.init N) client).traces := by
    change ((spec N).clientHistory (Partition.discrete N) client).length *
      Nat.inverseAckermannTwo ((spec N).clientHistory (Partition.discrete N) client).length N ≤ _
    rwa [hlen]
  have h1 : m * (2 * C + 3) ≤ 2 * total id (UnionFind.run (UnionFind.init N) client).traces :=
    (Nat.mul_le_mul_left m hlo').trans hlb'
  have h2 : 2 * total id (UnionFind.run (UnionFind.init N) client).traces ≤ m * (2 * C) := by
    calc 2 * total id (UnionFind.run (UnionFind.init N) client).traces
        ≤ 2 * (C * m) := Nat.mul_le_mul_left 2 hub
      _ = m * (2 * C) := by rw [← Nat.mul_assoc, Nat.mul_comm _ m]
  have h3 : 2 * C + 3 ≤ 2 * C := Nat.le_of_mul_le_mul_left (h1.trans h2) hm_pos
  omega

/-- **Pure-Query Linear Cost Bound** ([CLRS2009]): from any `UnionFind.State n`, any sequence `qs`
of `same` queries finishes in at most `4 * qs.length + n` steps, showing that union–find
interleaving is necessary for superlinear cost. -/
theorem runSameList_total_le_linear {n : ℕ} (s : UnionFind.State n)
    (qs : List (Fin n × Fin n)) :
    total id (UnionFind.run s (runSameList qs)).traces ≤ 4 * qs.length + n := by
  have hpot := runSameList_total_add_deepSet_le qs s
  have hdeep : (deepSet s.uf).card ≤ n := (deepSet_card_le s.uf).trans (Nat.le_of_eq s.size_eq)
  omega

end Cslib.DataStructure.DisjointSet.LowerBound
