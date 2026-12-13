/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic and information-theoretic distributional Round Elimination Lemmas

This module formalizes the exact deterministic Round Elimination Lemmas
(`det_round_elim_alice_prefix`, `det_round_elim_bob`) and the information-theoretic distributional
Round Elimination Lemmas (`dist_round_elim_alice_prefix`, `dist_round_elim_bob`) of
[Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
[Miltersen, Nisan, Safra and Wigderson, Section 4.1, Lemma 11][MiltersenNisanSafraWigderson1998].

Using the exact KL chain rule on `k`-fold i.i.d. distributions conditioned on an `a`-bit message,
Pinsker's inequality (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`), and
statistical-distance score bounds (`Cslib.Probability.PMF.abs_sum_mul_sub_le_of_nonneg`),
eliminating an `a`-bit Alice message on `aliceElimPrefix k f` (or a `b`-bit Bob message on
`bobElim k f`) adds distributional error at most `√(a * Real.log 2 / (2 * k))`.

## Main definitions

* `Cslib.Communication.PrefixBobInput`, `Cslib.Communication.aliceElimPrefix`,
  `Cslib.Communication.bobElim`: `k`-fold selection problems.
* `Cslib.Communication.aliceElimDist`, `Cslib.Communication.bobElimDist`: `k`-fold selection
  distributions.

## Main results

* `Cslib.Communication.det_round_elim_alice_prefix`, `Cslib.Communication.det_round_elim_bob`:
  zero-error deterministic Round Elimination Lemmas.
* `Cslib.Communication.dist_round_elim_alice_prefix`, `Cslib.Communication.dist_round_elim_bob`:
  information-theoretic distributional Round Elimination Lemmas.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. Sen, S. Venkatesh, *Lower Bounds for Predecessor Searching in the Cell Probe
  Model*][SenVenkatesh2008]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-- Bob's input type in the `k`-fold Alice-prefix selection problem `aliceElimPrefix k f`:
an index `i : Fin k`, a prefix `prev : (j : Fin k) → j < i → X`, and an input `y : Y`. -/
abbrev PrefixBobInput (k : ℕ) (X Y : Type*) : Type _ :=
  (i : Fin k) × ((j : Fin k) → j < i → X) × Y

/-- The `k`-fold Alice-prefix selection problem `f^(k, A)`
[Miltersen, Nisan, Safra and Wigderson, Section 4.1][MiltersenNisanSafraWigderson1998]: Alice holds
`x : Fin k → X`, Bob holds `⟨i, prev, y⟩`, output is `f (x i) y`. -/
@[expose]
def aliceElimPrefix {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (x : Fin k → X) : PrefixBobInput k X Y → Z
  | ⟨i, _, y⟩ => f (x i) y

/-- The `k`-fold Bob-selection problem `f^(k, B)`: Alice holds `(i, x) : Fin k × X`, Bob holds
`y : Fin k → Y`, output is `f x (y i)`. -/
@[expose]
def bobElim {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (axIn : Fin k × X) (y : Fin k → Y) : Z :=
  f axIn.2 (y axIn.1)

/-! ### Exact deterministic Round Elimination -/

/-- Core pigeonhole lemma for exact deterministic round elimination: any coloring
`send : (Fin k → X) → M` with `Fintype.card M ≤ k` admits a coordinate `i : Fin k`, a prefix
`prev : (j : Fin k) → j < i → X`, a message `m₀ : M`, and a completion `ext : X → (Fin k → X)`
extending `prev` and placing `x` at index `i` such that `∀ x, send (ext x) = m₀`. -/
private theorem exists_universal_prefix {X M : Type*} [Nonempty X] [Fintype M]
    {k : ℕ} (hk : Fintype.card M ≤ k) (send : (Fin k → X) → M) :
    ∃ (i : Fin k) (prev : (j : Fin k) → j < i → X) (m₀ : M) (ext : X → (Fin k → X)),
      (∀ x j (hj : j < i), ext x j = prev j hj) ∧
      (∀ x, ext x i = x) ∧
      (∀ x, send (ext x) = m₀) := by
  classical
  -- Set of messages reachable by extending a length-`r` prefix `p : Fin r → X`.
  let reach (r : ℕ) (hr : r ≤ k) (p : Fin r → X) : Finset M :=
    univ.filter fun m => ∃ full : Fin k → X,
      (∀ j : Fin r, full ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = p j) ∧ send full = m
  by_contra hno
  -- If no universal prefix exists, we build by induction on `r ≤ k` a prefix `p : Fin r → X`
  -- with `(reach r hr p).card + r ≤ Fintype.card M`.
  have hbuild : ∀ (r : ℕ) (hr : r ≤ k), ∃ p : Fin r → X,
      (reach r hr p).card + r ≤ Fintype.card M := by
    intro r
    induction r with
    | zero =>
        intro hr
        refine ⟨Fin.elim0, ?_⟩
        simpa using card_le_univ (reach 0 hr Fin.elim0)
    | succ r ih =>
        intro hr
        obtain ⟨p, hp⟩ := ih (by omega)
        -- Since `reach r` is nonempty (any completion of `p` yields a message), pick `m₀`.
        obtain ⟨x₀⟩ := ‹Nonempty X›
        let full0 : Fin k → X := fun j => if hj : j.val < r then p ⟨j.val, hj⟩ else x₀
        have hm₀_mem : send full0 ∈ reach r (by omega) p := by
          rw [mem_filter]
          exact ⟨mem_univ _, full0, fun j => by simp [full0, j.isLt], rfl⟩
        set m₀ := send full0
        -- By `hno`, `(⟨r, hr⟩, p)` cannot be `m₀`-universal, so some `xBad : X` kills `m₀`.
        have hex_bad : ∃ xBad : X, ∀ full : Fin k → X,
            (∀ j : Fin r, full ⟨j.val, by omega⟩ = p j) →
            full ⟨r, hr⟩ = xBad → send full ≠ m₀ := by
          by_contra hall
          push Not at hall
          choose ext hext using hall
          apply hno
          refine ⟨⟨r, hr⟩, fun j hj => p ⟨j.val, hj⟩, m₀, ext,
            fun x j hj => (hext x).1 ⟨j.val, hj⟩, fun x => (hext x).2.1, fun x => (hext x).2.2⟩
        obtain ⟨xBad, hxBad⟩ := hex_bad
        let p' : Fin (r + 1) → X := fun j => if hj : j.val < r then p ⟨j.val, hj⟩ else xBad
        have hsub : reach (r + 1) hr p' ⊆ (reach r (by omega) p).erase m₀ := by
          intro m hm
          rw [mem_erase]
          rcases (mem_filter.mp hm).2 with ⟨full, hfull, rfl⟩
          have hpref : ∀ j : Fin r, full ⟨j.val, by omega⟩ = p j := fun j => by
            have := hfull ⟨j.val, by omega⟩
            simpa [p', j.isLt] using this
          have hcur : full ⟨r, hr⟩ = xBad := by
            have := hfull ⟨r, Nat.lt_succ_self r⟩
            simpa [p'] using this
          exact ⟨hxBad full hpref hcur, mem_filter.mpr ⟨mem_univ _, full, hpref, rfl⟩⟩
        have hcard_lt : (reach (r + 1) hr p').card < (reach r (by omega) p).card :=
          lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hm₀_mem)
        exact ⟨p', by omega⟩
  obtain ⟨p, hp⟩ := hbuild k le_rfl
  have hnonempty : 1 ≤ (reach k le_rfl p).card :=
    Finset.card_pos.mpr ⟨send p, mem_filter.mpr ⟨mem_univ _, p, fun _ => rfl, rfl⟩⟩
  omega

/-- **Exact deterministic Alice-first Round Elimination**: if `2 ^ a ≤ k` and a `(t + 1)`-round
Alice-first `AsymProto` computes `aliceElimPrefix k f` on every consistent input pair, then there
is a `t`-round Bob-first `AsymProto` computing `f` with zero error. -/
theorem det_round_elim_alice_prefix {X Y Z : Type*} [Nonempty X] {a b t k : ℕ}
    (hk : 2 ^ a ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true)
    (hP : ∀ (x : Fin k → X) (i : Fin k) (y : Y),
      P.run x ⟨i, fun j _ => x j, y⟩ = f (x i) y) :
    ∃ P' : AsymProto X Y Z a b t false, ∀ x y, P'.run x y = f x y := by
  cases P with
  | output z =>
      have hk0 : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos a) hk
      refine ⟨.output z, fun x y => ?_⟩
      simpa using hP (fun _ => x) ⟨0, hk0⟩ y
  | alice send next =>
      have hcard : Fintype.card (BitString a) ≤ k := by simpa [BitString] using hk
      obtain ⟨i, prev, m₀, ext, hprev, hi, hsend⟩ := exists_universal_prefix hcard send
      refine ⟨(next m₀).comap ext (fun y => ⟨i, prev, y⟩), fun x y => ?_⟩
      rw [AsymProto.run_comap]
      have hfull := hP (ext x) i y
      have hpref_eq : (fun j (_ : j < i) => ext x j) = prev :=
        funext fun j => funext fun hj => hprev x j hj
      rw [AsymProto.run_alice, hsend x, hpref_eq, hi x] at hfull
      exact hfull

/-- **Exact deterministic Bob-first Round Elimination**: if `2 ^ b ≤ k` and a `(t + 1)`-round
Bob-first `AsymProto` computes `bobElim k f`, then there is a `t`-round Alice-first `AsymProto`
computing `f` with zero error. Obtained directly from `det_round_elim_alice_prefix` via
`AsymProto.swapPlayers`. -/
theorem det_round_elim_bob {X Y Z : Type*} [Nonempty Y] {a b t k : ℕ}
    (hk : 2 ^ b ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false)
    (hP : ∀ (i : Fin k) (x : X) (y : Fin k → Y), P.run (i, x) y = f x (y i)) :
    ∃ P' : AsymProto X Y Z a b t true, ∀ x y, P'.run x y = f x y := by
  obtain ⟨Q, hQ⟩ := det_round_elim_alice_prefix hk (fun y x => f x y)
    (P.swapPlayers.comap id fun ⟨i, _, x⟩ => (i, x))
    fun y i x => by simpa [AsymProto.run_comap, AsymProto.run_swapPlayers] using hP i x y
  exact ⟨Q.swapPlayers, fun x y => by simpa [AsymProto.run_swapPlayers] using hQ y x⟩

/-! ### Information-theoretic distributional Round Elimination -/

/-- The `k`-fold Alice-prefix selection distribution `aliceElimDist k ν`: draw `x ~ (ν.map fst)^k`
independently, draw `i ~ Unif(Fin k)`, draw `y ~ PMF.conditionalSnd ν (x i)`, and output
`(x, ⟨i, fun j _ => x j, y⟩)`. -/
noncomputable def aliceElimDist {X Y : Type*} [Fintype X]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k → X) × PrefixBobInput k X Y) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.fst).bind fun x =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (PMF.conditionalSnd ν (x i)).map fun y => (x, ⟨i, fun j _ => x j, y⟩)

/-- The `k`-fold Bob-selection distribution `bobElimDist k ν`: draw `y ~ (ν.map snd)^k`
independently, draw `i ~ Unif(Fin k)`, draw `x ~ PMF.conditionalSnd (ν.map Prod.swap) (y i)`,
and output `((i, x), y)`. -/
noncomputable def bobElimDist {X Y : Type*} [Fintype Y]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k × X) × (Fin k → Y)) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.snd).bind fun y =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (PMF.conditionalSnd (ν.map Prod.swap) (y i)).map fun x => ((i, x), y)

/-- Strict prefix `(x_0, ..., x_{i-1})` of a `k`-tuple `x : Fin k → X`. -/
private def prefOf {X : Type*} {k : ℕ} (i : Fin k) (x : Fin k → X) :
    (j : Fin k) → j < i → X := fun j _ => x j

/-- Every point in the support of `aliceElimDist k hk ν` has consistent prefix
`prev = (fun j _ => x j)` and second coordinate in `(ν.map Prod.snd).support`. -/
theorem mem_support_aliceElimDist {X Y : Type*} [Fintype X] {k : ℕ} (hk : 0 < k)
    (ν : PMF (X × Y)) {x : Fin k → X} {i : Fin k} {prev : (j : Fin k) → j < i → X} {y : Y}
    (hq : (x, ⟨i, prev, y⟩) ∈ (aliceElimDist k hk ν).support) :
    prev = (fun j _ => x j) ∧ y ∈ (ν.map Prod.snd).support := by
  supp_cases hq [aliceElimDist] with ⟨x', _, i', y', hy', rfl, hbob⟩
  have hi : i' = i := congrArg Sigma.fst hbob
  subst hi
  rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj hbob).2) with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  by_cases hxi : x' i' ∈ (ν.map Prod.fst).support
  · exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(x' i', y'), (PMF.mem_support_conditionalSnd_iff ν (x' i') hxi y').mp hy', rfl⟩
  · have hnot : x' i' ∉ (ν.bind fun p => PMF.pure p.1).support := hxi
    rw [PMF.conditionalSnd, dite_eq_right hnot] at hy'
    exact hy'

/-- Every tuple `yvec` in the support of `bobElimDist k hk ν` has every coordinate in
`(ν.map Prod.snd).support`. -/
theorem mem_support_bobElimDist {X Y : Type*} [Fintype Y] {k : ℕ} (hk : 0 < k)
    (ν : PMF (X × Y)) {j : Fin k} {x : X} {yvec : Fin k → Y}
    (hq : ((j, x), yvec) ∈ (bobElimDist k hk ν).support) :
    ∀ j' : Fin k, yvec j' ∈ (ν.map Prod.snd).support := by
  supp_cases hq [bobElimDist] with ⟨yvec', hyvec', j', x', _, _, rfl⟩
  exact (PMF.mem_support_pi_iff (fun _ : Fin k => ν.map Prod.snd) yvec').mp hyvec'

/-- Flattened index `(i, m, prev)` for conditioning coordinate `i` on message `m` and prefix
`prev`. -/
private abbrev PrefixIdx (k a : ℕ) (X : Type*) : Type _ :=
  Σ i : Fin k, BitString a × ((j : Fin k) → j < i → X)

/-- Conditional distribution of coordinate `i` under `P0 = μ^k` given
`(send x = m, prefOf i x = prev)` (defaulting to `μ` on zero-probability fibers). -/
private noncomputable def condCoord {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a)
    (m : BitString a) (i : Fin k) (prev : (j : Fin k) → j < i → X) : PMF X :=
  open Classical in
  let P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  if h : ∃ x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev}, x ∈ P0.support then
    (P0.filter {x | send x = m ∧ prefOf i x = prev} h).map fun x => x i
  else μ

/-- Fiberwise sum collapse over `(send x, prefOf i x)`. -/
private theorem sum_filter_send_prefOf {X : Type*} [Fintype X] {k a : ℕ}
    (send : (Fin k → X) → BitString a) (i : Fin k)
    [∀ m prev, DecidablePred fun x : Fin k → X => send x = m ∧ prefOf i x = prev]
    (g : BitString a → ((j : Fin k) → j < i → X) → (Fin k → X) → ℝ) :
    ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
      ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev), g m prev x =
    ∑ x : Fin k → X, g (send x) (prefOf i x) x := by
  classical
  rw [← Fintype.sum_prod_type']
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → X)))
    (t := (univ : Finset (BitString a × ((j : Fin k) → j < i → X))))
    (g := fun x => (send x, prefOf i x))
    (f := fun x => g (send x) (prefOf i x) x) (fun _ _ => mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun mp _ => ?_
  have hfilt : univ.filter (fun x : Fin k → X => send x = mp.1 ∧ prefOf i x = mp.2) =
      univ.filter (fun x : Fin k → X => (send x, prefOf i x) = mp) := by
    ext x
    simp [Prod.ext_iff]
  refine Finset.sum_congr hfilt fun x hx => ?_
  have hpair := Prod.mk.inj (mem_filter.mp hx).2
  rw [hpair.1, hpair.2]

/-- Disintegrating `condCoord μ send m i prev` against its fiber weight recovers the restricted
product sum over `{x | send x = m ∧ prefOf i x = prev}`, on both positive- and zero-mass fibers. -/
private theorem weight_mul_sum_condCoord {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a) (m : BitString a) (i : Fin k)
    (prev : (j : Fin k) → j < i → X)
    [DecidablePred fun x : Fin k → X => send x = m ∧ prefOf i x = prev] (g : X → ℝ) :
    ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
      ∑ u : X, (condCoord μ send m i prev u).toReal * g u =
    ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
      ((PMF.pi fun _ : Fin k => μ) x).toReal * g (x i) := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  set E : Set (Fin k → X) := {x | send x = m ∧ prefOf i x = prev}
  by_cases h : ∃ x ∈ E, x ∈ P0.support
  · have hw : 0 < (P0.toOuterMeasure E).toReal := (PMF.toOuterMeasure_toReal_pos_iff P0 E).mpr h
    have hcond : condCoord μ send m i prev = (P0.filter E h).map (fun x => x i) := by
      simp only [condCoord, P0, E]
      exact dite_eq_left h
    rw [hcond, PMF.sum_map_mul, Finset.mul_sum,
      ← Finset.sum_subset (subset_univ (univ.filter fun x => send x = m ∧ prefOf i x = prev))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ∈ E := (mem_filter.mp hx).2
      rw [PMF.filter_apply_toReal, ite_eq_left hx', ← mul_assoc, mul_div_cancel₀ _ hw.ne']
    · intro x _ hnot
      have hx' : x ∉ E := fun hmem => hnot (mem_filter.mpr ⟨mem_univ x, hmem⟩)
      simp [hx']
  · have hw0 : (P0.toOuterMeasure E).toReal = 0 := by
      by_contra hne
      exact h ((PMF.toOuterMeasure_toReal_pos_iff P0 E).mp
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))
    rw [hw0, zero_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have hx0 : P0 x = 0 := by
      by_contra hne
      exact h ⟨x, (mem_filter.mp hx).2, (PMF.mem_support_iff P0 x).mpr hne⟩
    simp [hx0]

/-- Pointwise KL chain-rule telescoping along coordinates `0, ..., k - 1` for
`x ∈ (μ^k).support`. -/
private theorem kl_chain_rule_telescope {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a) (x : Fin k → X)
    (hx : x ∈ (PMF.pi fun _ : Fin k => μ).support) :
    ∑ i : Fin k, Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal /
        (μ (x i)).toReal) =
      Real.log (1 /
        ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x' | send x' = send x}).toReal) := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  set m := send x
  let pMass (r : ℕ) : ℝ :=
    (P0.toOuterMeasure {x' : Fin k → X | send x' = m ∧ ∀ j : Fin k, j.val < r → x' j = x j}).toReal
  have hpMass_pos (r : ℕ) : 0 < pMass r :=
    (PMF.toOuterMeasure_toReal_pos_iff P0 _).mpr ⟨x, ⟨rfl, fun _ _ => rfl⟩, hx⟩
  have hcond_ratio (i : Fin k) :
      (condCoord μ send m i (prefOf i x) (x i)).toReal = pMass (i.val + 1) / pMass i.val := by
    have hset : {x' : Fin k → X | send x' = m ∧ prefOf i x' = prefOf i x} =
        {x' : Fin k → X | send x' = m ∧ ∀ j : Fin k, j.val < i.val → x' j = x j} := by
      ext x'
      simp only [Set.mem_ofPred_eq, prefOf, funext_iff]
      exact Iff.rfl
    have hdis := weight_mul_sum_condCoord μ send m i (prefOf i x)
      (fun u => if u = x i then (1 : ℝ) else 0)
    have hlhs : ∑ u : X, (condCoord μ send m i (prefOf i x) u).toReal *
        (if u = x i then (1 : ℝ) else 0) =
        (condCoord μ send m i (prefOf i x) (x i)).toReal := by
      simp [mul_ite]
    have hrhs : ∑ x' ∈ univ.filter (fun x' : Fin k → X => send x' = m ∧ prefOf i x' = prefOf i x),
        (P0 x').toReal * (if x' i = x i then (1 : ℝ) else 0) = pMass (i.val + 1) := by
      dsimp only [pMass]
      rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have hiff : (send x' = m ∧ ∀ j : Fin k, j.val < i.val + 1 → x' j = x j) ↔
          (send x' = m ∧ prefOf i x' = prefOf i x) ∧ x' i = x i := by
        simp only [prefOf, funext_iff, Nat.lt_succ_iff_lt_or_eq]
        refine ⟨fun ⟨hm, hall⟩ => ⟨⟨hm, fun j hj => hall j (Or.inl hj)⟩, hall i (Or.inr rfl)⟩,
          fun ⟨⟨hm, hpre⟩, hxi⟩ => ⟨hm, fun j hj =>
            hj.elim (hpre j) (fun heq => Fin.ext heq ▸ hxi)⟩⟩
      rw [Set.mem_ofPred_eq, hiff]
      by_cases h1 : send x' = m ∧ prefOf i x' = prefOf i x
      · by_cases h2 : x' i = x i <;> simp [h1, h2]
      · simp [h1]
    rw [hlhs, hrhs, hset] at hdis
    exact (eq_div_iff (hpMass_pos i.val).ne').mpr (by linarith)
  have hμ_pos (i : Fin k) : 0 < (μ (x i)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff μ _).mp
      ((PMF.mem_support_pi_iff (fun _ : Fin k => μ) x).mp hx i)) (PMF.apply_ne_top μ _)
  have hterm_log (i : Fin k) :
      Real.log ((condCoord μ send m i (prefOf i x) (x i)).toReal / (μ (x i)).toReal) =
        (Real.log (pMass (i.val + 1)) - Real.log (pMass i.val)) - Real.log (μ (x i)).toReal := by
    rw [hcond_ratio i,
      Real.log_div (div_pos (hpMass_pos (i.val + 1)) (hpMass_pos i.val)).ne' (hμ_pos i).ne',
      Real.log_div (hpMass_pos (i.val + 1)).ne' (hpMass_pos i.val).ne']
  simp_rw [hterm_log]
  rw [Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range fun r => Real.log (pMass (r + 1)) - Real.log (pMass r),
    Finset.sum_range_sub (fun r => Real.log (pMass r))]
  have hprod_μ : ∑ i : Fin k, Real.log (μ (x i)).toReal = Real.log (P0 x).toReal := by
    rw [show (P0 x).toReal = ∏ i : Fin k, (μ (x i)).toReal by
      simp [P0, PMF.pi_apply, ENNReal.toReal_prod]]
    exact (Real.log_prod fun i _ => (hμ_pos i).ne').symm
  have hpMass_k : pMass k = (P0 x).toReal := by
    have hset : {x' : Fin k → X | send x' = m ∧ ∀ j : Fin k, j.val < k → x' j = x j} = {x} := by
      ext x'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, h⟩ => funext fun j => h j j.isLt, fun h => ?_⟩
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩
    dsimp only [pMass]
    rw [hset]
    simp
  have hpMass_0 : pMass 0 = (P0.toOuterMeasure {x' | send x' = m}).toReal := by
    dsimp only [pMass]
    congr 2
    ext x'
    simp
  rw [hprod_μ, hpMass_k, hpMass_0, Real.log_div one_ne_zero
    (hpMass_0 ▸ hpMass_pos 0).ne', Real.log_one]
  ring

/-- The Shannon entropy (in nats) of any `a`-bit message distribution is at most `a * log 2`. -/
private theorem entropy_map_bitString_le {α : Type*} [Finite α] {a : ℕ}
    (P0 : PMF α) (send : α → BitString a) :
    ∑ m : BitString a,
      (P0.toOuterMeasure {x' | send x' = m}).toReal *
        Real.log (1 / (P0.toOuterMeasure {x' | send x' = m}).toReal) ≤
      (a : ℝ) * Real.log 2 := by
  classical
  let := Fintype.ofFinite α
  let Q : PMF (BitString a) := P0.map send
  have hQm (m : BitString a) : (Q m).toReal = (P0.toOuterMeasure {x' | send x' = m}).toReal := by
    rw [PMF.map_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun x _ => by simp [eq_comm]
  have hent := PMF.entropy_le_logb_card_of_support_subset Q (s := (univ : Finset (BitString a)))
    (fun _ _ => mem_univ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : Real.logb 2 ((univ : Finset (BitString a)).card : ℝ) = (a : ℝ) := by
    simp [BitString, Real.logb_pow, Real.logb_self_eq_one]
  rw [PMF.entropy_eq_sum, hcard, div_le_iff₀ hlog2] at hent
  refine (Finset.sum_congr rfl fun m _ => ?_).trans_le hent
  rw [← hQm m, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- **KL chain rule for conditioning an i.i.d. law `pi (fun _ : Fin k => μ)` on a single message
`send : (Fin k → X) → BitString a`**: the average squared statistical distance of the conditional
coordinate laws from `μ` is at most `a * Real.log 2 / 2`. -/
private theorem kl_chain_rule_dist_sq_le {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a) :
    (∑ q : PrefixIdx k a X,
      let ⟨i, m, prev⟩ := q
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ ^ 2) ≤
      (a : ℝ) * Real.log 2 / 2 := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  have hpinsker (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
      2 * ((P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ ^ 2) ≤
      ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
        (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) := by
    rw [← weight_mul_sum_condCoord μ send m i prev
      (fun u => Real.log ((condCoord μ send m i prev u).toReal / (μ u).toReal))]
    have hsupp : (condCoord μ send m i prev).support ⊆ μ.support := by
      dsimp only [condCoord]
      split_ifs with h
      · intro u hu
        supp_cases hu with ⟨x, hx, rfl⟩
        exact (PMF.mem_support_pi_iff (fun _ : Fin k => μ) x).mp
          ((PMF.mem_support_filter_iff h).mp hx).2 i
      · exact Set.Subset.rfl
    have hmul := mul_le_mul_of_nonneg_left (PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp)
      (ENNReal.toReal_nonneg (a := P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}))
    linarith
  have h1 :
      2 * (∑ q : PrefixIdx k a X, let ⟨i, m, prev⟩ := q
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
          dist (condCoord μ send m i prev) μ ^ 2) ≤
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal *
            Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ =>
      Finset.sum_le_sum fun prev _ => hpinsker i m prev
  have h2 :
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) =
      ∑ m : BitString a, (P0.toOuterMeasure {x' | send x' = m}).toReal *
        Real.log (1 / (P0.toOuterMeasure {x' | send x' = m}).toReal) := by
    simp_rw [sum_filter_send_prefOf]
    rw [Finset.sum_comm]
    have hpt (x : Fin k → X) :
        ∑ i : Fin k, (P0 x).toReal *
          Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal / (μ (x i)).toReal) =
        (P0 x).toReal * Real.log (1 / (P0.toOuterMeasure {x' | send x' = send x}).toReal) := by
      rw [← Finset.mul_sum]
      by_cases hx : x ∈ P0.support
      · rw [kl_chain_rule_telescope μ send x hx]
      · simp [show P0 x = 0 by simpa [PMF.mem_support_iff] using hx]
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → X)))
      (t := (univ : Finset (BitString a))) (g := send) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], ← Finset.sum_mul]
    congr 1
    rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by simp
  linarith [entropy_map_bitString_le P0 send]

/-- Under `aliceElimDist k hk ν`, the marginal distribution of the target pair `(x i, y)` is `ν`. -/
private theorem aliceElimDist_map_target_eq {X Y : Type*} [Fintype X]
    {k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) :
    (aliceElimDist k hk ν).map (fun (x, ⟨i, _, y⟩) => (x i, y)) = ν := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold aliceElimDist
  rw [PMF.map_bind]
  have h1 : (PMF.pi fun _ : Fin k => ν.map Prod.fst).bind
      (fun x => ((PMF.uniformOfFintype (Fin k)).bind fun i =>
        (PMF.conditionalSnd ν (x i)).map fun y =>
          (x, (⟨i, fun j _ => x j, y⟩ : PrefixBobInput k X Y))).map
          fun (x, ⟨i, _, y⟩) => (x i, y)) =
      (PMF.uniformOfFintype (Fin k)).bind fun i =>
        ((PMF.pi fun _ : Fin k => ν.map Prod.fst).map fun x => x i).bind fun u =>
          (PMF.conditionalSnd ν u).map (u, ·) := by
    simp_rw [PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun i => ?_)
    rw [PMF.bind_map]
    rfl
  rw [h1]
  simp_rw [PMF.pi_map_eval, PMF.bind_conditionalSnd]
  exact PMF.bind_const _ _

/-- Total weight over `PrefixIdx k a X` equals `k` and weighted TV distance sum is at most
`k * √(a * log 2 / (2 * k))` by Cauchy–Schwarz and `kl_chain_rule_dist_sq_le`. -/
private theorem dist_round_elim_tv_sum_le {X : Type*} [Fintype X] {k a : ℕ} (hk : 0 < k)
    (μ : PMF X) (send : (Fin k → X) → BitString a) :
    ((∑ q : PrefixIdx k a X,
      let ⟨i, m, prev⟩ := q
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal) =
      (k : ℝ)) ∧
    ((∑ q : PrefixIdx k a X,
      let ⟨i, m, prev⟩ := q
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ) ≤
      (k : ℝ) * Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  let wF : PrefixIdx k a X → ℝ := fun ⟨i, m, prev⟩ =>
    (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal
  let dF : PrefixIdx k a X → ℝ := fun ⟨i, m, prev⟩ => dist (condCoord μ send m i prev) μ
  have hsum_w : ∑ q : PrefixIdx k a X, wF q = (k : ℝ) := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have hinner (i : Fin k) : ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal = 1 := by
      have hterm (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal =
            ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
              (P0 x).toReal := by
        simpa only [mul_one, PMF.sum_toReal] using
          weight_mul_sum_condCoord μ send m i prev (fun _ => 1)
      simp_rw [hterm]
      rw [sum_filter_send_prefOf send i fun _ _ x => (P0 x).toReal, PMF.sum_toReal]
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    simp
  refine ⟨hsum_w, ?_⟩
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (PrefixIdx k a X))
    (r := fun q => wF q * dF q) (f := wF) (g := fun q => wF q * dF q ^ 2)
    (fun ⟨_, _, _⟩ _ => ENNReal.toReal_nonneg)
    (fun ⟨_, _, _⟩ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun _ _ => by
      ring_nf
      rfl)
  rw [hsum_w] at hcs
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have harg_nn : 0 ≤ (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg (by norm_num))) (by positivity)
  have hsq_le : (∑ q : PrefixIdx k a X, wF q * dF q) ^ 2 ≤
      ((k : ℝ) * Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt harg_nn]
    calc (∑ q : PrefixIdx k a X, wF q * dF q) ^ 2
        ≤ (k : ℝ) * ∑ q : PrefixIdx k a X, wF q * dF q ^ 2 := hcs
      _ ≤ (k : ℝ) * ((a : ℝ) * Real.log 2 / 2) :=
          mul_le_mul_of_nonneg_left (kl_chain_rule_dist_sq_le (k := k) μ send) hk_pos.le
      _ = (k : ℝ) ^ 2 * ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
  exact le_of_abs_le (abs_le_of_sq_le_sq hsq_le
    (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)))

/-- **Distributional Round Elimination Lemma (Alice speaks first)**
([Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
[Miltersen, Nisan, Safra and Wigderson, Section 4.1, Lemma 11][MiltersenNisanSafraWigderson1998]):
if a `(t + 1)`-round Alice-first `[a, b]`-bit protocol `P` solves `aliceElimPrefix k f` with
distributional error at most `ε` under `aliceElimDist k hk ν`, then there exists a deterministic
`t`-round Bob-first `[a, b]`-bit protocol `P'` solving `f` with distributional error at most
`ε + √(a * Real.log 2 / (2 * k))` under `ν`. -/
theorem dist_round_elim_alice_prefix {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true) {ε : ℝ}
    (hP : P.distError (aliceElimDist k hk ν) (aliceElimPrefix k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t false,
      P'.distError ν f ≤ ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  cases P with
  | output z =>
      refine ⟨.output z, ?_⟩
      have heq : (AsymProto.output z : AsymProto X Y Z a b t false).distError ν f =
          (AsymProto.output z :
            AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true).distError
            (aliceElimDist k hk ν) (aliceElimPrefix k f) := by
        simp only [AsymProto.distError, AsymProto.run_output, aliceElimPrefix]
        have h := PMF.sum_map_mul (aliceElimDist k hk ν) (fun (x, ⟨i, _, y⟩) => (x i, y))
          (fun xy => if z = f xy.1 xy.2 then (0 : ℝ) else 1)
        rwa [aliceElimDist_map_target_eq hk ν] at h
      rw [heq]
      exact hP.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  | alice send next =>
      set μ : PMF X := ν.map Prod.fst
      set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
      let errOf (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X)
          (full : Fin k → X) (u : X) : ℝ :=
        ∑ y : Y, (PMF.conditionalSnd ν u y).toReal *
          if (next m).run full ⟨i, prev, y⟩ = f u y then 0 else 1
      obtain ⟨u₀, _⟩ := μ.support_nonempty
      have hne_full : (univ : Finset (Fin k → X)).Nonempty := ⟨fun _ => u₀, mem_univ _⟩
      let bestFull i m prev u : Fin k → X :=
        (Finset.exists_min_image univ (fun full => errOf i m prev full u) hne_full).choose
      have hbestFull i m prev u (full' : Fin k → X) :
          errOf i m prev (bestFull i m prev u) u ≤ errOf i m prev full' u :=
        (Finset.exists_min_image univ (fun full => errOf i m prev full u) hne_full).choose_spec.2
          full' (mem_univ full')
      let P' : PrefixIdx k a X → AsymProto X Y Z a b t false := fun ⟨i, m, prev⟩ =>
        (next m).comap (bestFull i m prev) (fun y => ⟨i, prev, y⟩)
      let wF : PrefixIdx k a X → ℝ := fun ⟨i, m, prev⟩ =>
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal
      let dF : PrefixIdx k a X → ℝ := fun ⟨i, m, prev⟩ => dist (condCoord μ send m i prev) μ
      let errSum : PrefixIdx k a X → ℝ := fun ⟨i, m, prev⟩ =>
        ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal * errOf i m prev x (x i)
      have hweighted (q : PrefixIdx k a X) :
          wF q * (P' q).distError ν f ≤ errSum q + wF q * dF q := by
        rcases q with ⟨i, m, prev⟩
        have hshift : (P' ⟨i, m, prev⟩).distError ν f ≤
            (∑ u : X, (condCoord μ send m i prev u).toReal *
              errOf i m prev (bestFull i m prev u) u) +
            dist (condCoord μ send m i prev) μ := by
          rw [AsymProto.distError, ← PMF.bind_conditionalSnd ν, Fintype.sum_prod_type]
          simp only [PMF.bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum,
            P', AsymProto.run_comap, errOf]
          have htv := PMF.abs_sum_mul_sub_le_of_nonneg μ (condCoord μ send m i prev)
            (fun u => errOf i m prev (bestFull i m prev u) u) (bound := 1)
            (fun u => Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (fun u => PMF.sum_mul_le _ _ 1 fun _ => by split_ifs <;> norm_num)
          rw [dist_comm, one_mul] at htv
          linarith [le_of_abs_le htv]
        have hmul := mul_le_mul_of_nonneg_left hshift
          (ENNReal.toReal_nonneg (a := P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}))
        rw [mul_add, weight_mul_sum_condCoord μ send m i prev] at hmul
        exact hmul.trans (add_le_add (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hbestFull i m prev (x i) x) ENNReal.toReal_nonneg) le_rfl)
      have ⟨htotal_w, htv_sum⟩ := dist_round_elim_tv_sum_le hk μ send
      have herr_sum : ∑ q : PrefixIdx k a X, errSum q =
          (k : ℝ) * (AsymProto.alice send next).distError
            (aliceElimDist k hk ν) (aliceElimPrefix k f) := by
        rw [Fintype.sum_sigma]
        simp_rw [Fintype.sum_prod_type, errSum, sum_filter_send_prefOf]
        rw [AsymProto.distError, aliceElimDist, PMF.sum_bind_mul, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [PMF.sum_bind_mul, ← mul_assoc, mul_comm (k : ℝ), mul_assoc, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PMF.sum_map_mul, PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
        change (P0 x).toReal * errOf i (send x) (prefOf i x) x (x i) =
          (P0 x).toReal * ((k : ℝ) * ((k : ℝ)⁻¹ * errOf i (send x) (prefOf i x) x (x i)))
        field_simp [Nat.cast_ne_zero.mpr hk.ne']
      set target := ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))
      have havg : ∑ q : PrefixIdx k a X, wF q * (P' q).distError ν f ≤
          ∑ q : PrefixIdx k a X, wF q * target := by
        have hsum_w := Finset.sum_le_sum (s := (univ : Finset (PrefixIdx k a X)))
          fun q _ => hweighted q
        rw [Finset.sum_add_distrib, herr_sum] at hsum_w
        rw [← Finset.sum_mul, htotal_w, mul_add]
        linarith [mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg k)]
      by_contra hnot
      push Not at hnot
      have hpos : ∃ q : PrefixIdx k a X, 0 < wF q := by
        by_contra hall
        push Not at hall
        have h0 : ∑ q : PrefixIdx k a X, wF q = 0 :=
          Finset.sum_eq_zero fun q _ => le_antisymm (hall q) ENNReal.toReal_nonneg
        linarith [(Nat.cast_pos (α := ℝ)).mpr hk]
      obtain ⟨q₀, hq₀⟩ := hpos
      have hlt : ∑ q : PrefixIdx k a X, wF q * target <
          ∑ q : PrefixIdx k a X, wF q * (P' q).distError ν f :=
        Finset.sum_lt_sum
          (fun q _ => mul_le_mul_of_nonneg_left (hnot (P' q)).le ENNReal.toReal_nonneg)
          ⟨q₀, mem_univ _, mul_lt_mul_of_pos_left (hnot (P' q₀)) hq₀⟩
      linarith

/-- **MNSW98 Distributional Round Elimination Lemma (Bob speaks first)**: obtained directly by
applying `dist_round_elim_alice_prefix` to `P.swapPlayers` (ignoring Bob's prefix). -/
theorem dist_round_elim_bob {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false) {ε : ℝ}
    (hP : P.distError (bobElimDist k hk ν) (bobElim k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t true,
      P'.distError ν f ≤ ε + Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  let Pswap : AsymProto (Fin k → Y) (PrefixBobInput k Y X) Z b a (t + 1) true :=
    P.swapPlayers.comap id (fun ⟨i, _, x⟩ => (i, x))
  have hPswap : Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
      (aliceElimPrefix k fun y x => f x y) ≤ ε := by
    have hmap : (aliceElimDist k hk (ν.map Prod.swap)).map (fun (y, ⟨i, _, x⟩) => (y, (i, x))) =
        (bobElimDist k hk ν).map Prod.swap := by
      unfold aliceElimDist bobElimDist
      rw [PMF.map_bind, PMF.map_bind]
      have hfst : (ν.map Prod.swap).map Prod.fst = ν.map Prod.snd := by
        rw [PMF.map_comp]
        rfl
      rw [hfst]
      refine congrArg _ (funext fun y => ?_)
      simp_rw [PMF.map_bind, PMF.map_comp]
      rfl
    have heq : Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
        (aliceElimPrefix k fun y x => f x y) = P.distError (bobElimDist k hk ν) (bobElim k f) := by
      have h1 := AsymProto.distError_comap id (fun (⟨i, _, x⟩ : PrefixBobInput k Y X) => (i, x))
        P.swapPlayers (aliceElimDist k hk (ν.map Prod.swap)) (fun y ax => bobElim k f ax y)
      change Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
          (fun y ⟨i, _, x⟩ => bobElim k f (i, x) (id y)) = _
      rw [h1]
      simp only [id_eq]
      rw [hmap, AsymProto.distError_swapPlayers]
    rw [heq]
    exact hP
  obtain ⟨Q, hQ⟩ :=
    dist_round_elim_alice_prefix hk (ν.map Prod.swap) (fun y x => f x y) Pswap hPswap
  refine ⟨Q.swapPlayers, ?_⟩
  have hswap2 : (ν.map Prod.swap).map Prod.swap = ν := by
    rw [PMF.map_comp]
    have hcomp : Prod.swap ∘ Prod.swap = (id : X × Y → X × Y) := funext fun ⟨_, _⟩ => rfl
    rw [hcomp, PMF.map_id]
  have hQswap := AsymProto.distError_swapPlayers Q (ν.map Prod.swap) (fun y x => f x y)
  rw [hswap2] at hQswap
  simpa only [hQswap] using hQ

end Cslib.Communication
