/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointExtension
public import Mathlib.Algebra.Free
import Mathlib.Tactic.DeriveCountable

/-!
# Compact tables with all formal iterated midpoints

In the proof of Lemma 6.4 of [OpenAI2026HamiltonianPermanent], a grid records distances between
all formal iterated midpoints of its vertices. Binary trees over the vertex labels index these
points. Their tables form a compact set at each dimension, including when distances between
unlinked vertices are unspecified. The two half-length identities are closed conditions and
identify the chosen point with the midpoint in every realization.

## Main definitions

* `midpointTermTables` records leaf distances and midpoint identities.
* `pullMidpointTable` substitutes terms for leaves.
* `midpointSliceLabels` pairs the two slices at each retained word.

## Main results

* `isCompact_midpointTermTables` extends compactness to all iterated midpoints.
* `PowerRealizable.nonempty_midpointTermTables` supplies grids for any realizable power.
* `pullMidpointTable_mem_of_linked_slices` averages linked slices.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.4.
-/

deriving instance Countable for FreeMagma

public section

open Filter Topology

namespace Cslib.CAT0

namespace HadamardClass

variable {A : Type*} {M : HadamardClass}

/-- Evaluate a binary tree by taking midpoints in a CAT(0) space. -/
private noncomputable def evalMidpoint {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (f : A → Y) : FreeMagma A → Y
  | .of x => f x
  | .mul p q => mid (evalMidpoint f p) (evalMidpoint f q)

/-- Realizable tables on binary trees whose leaf distances lie in `K` and whose internal
nodes are midpoints of their children. -/
@[expose] def midpointTermTables (M : HadamardClass) (K : Set (A → A → ℝ)) :
    Set (FreeMagma A → FreeMagma A → ℝ) :=
  {t | M.Allowed t ∧ (fun x y => t (.of x) (.of y)) ∈ K ∧
    ∀ p q, t p (p * q) = t p q / 2 ∧ t (p * q) q = t p q / 2}

/-- Substitute a formal midpoint expression for each leaf of a distance table. -/
@[expose] def pullMidpointTable {B : Type*} (σ : A → FreeMagma B)
    (t : FreeMagma B → FreeMagma B → ℝ) (p q : FreeMagma A) : ℝ :=
  t (FreeMagma.lift σ p) (FreeMagma.lift σ q)

/-- Substitution is continuous for coordinatewise convergence of tables. -/
theorem continuous_pullMidpointTable {B : Type*} (σ : A → FreeMagma B) :
    Continuous (pullMidpointTable σ) :=
  continuous_pi fun p => continuous_pi fun q =>
    (continuous_apply (FreeMagma.lift σ q)).comp (continuous_apply (FreeMagma.lift σ p))

/-- Under substitution, realizability and the two midpoint identities are preserved. -/
theorem pullMidpointTable_mem {B : Type*} {K : Set (B → B → ℝ)} {L : Set (A → A → ℝ)}
    {t : FreeMagma B → FreeMagma B → ℝ} (ht : t ∈ M.midpointTermTables K)
    (σ : A → FreeMagma B) (hσ : (fun u v => t (σ u) (σ v)) ∈ L) :
    pullMidpointTable σ t ∈ M.midpointTermTables L := by
  refine ⟨ht.1.comp (FreeMagma.lift σ), hσ, fun p q => ?_⟩
  exact ht.2.2 _ _

/-- Every realized vertex table in `K` extends to a table of formal midpoints. -/
theorem Allowed.exists_midpointTermTable {K : Set (A → A → ℝ)} {d : A → A → ℝ}
    (h : M.Allowed d) (hd : d ∈ K) :
    ∃ t ∈ M.midpointTermTables K, ∀ x y, t (.of x) (.of y) = d x y := by
  obtain ⟨Y, _, f, hY, hf⟩ := h
  have := M.cat0 Y hY
  refine ⟨_, ⟨allowed_dist hY (evalMidpoint f), ?_, fun p q =>
    ⟨dist_mid_left _ _, dist_mid_right _ _⟩⟩, hf⟩
  simpa only [evalMidpoint, hf] using hd

/-- For a compact set of vertex tables on countably many labels, the realizable extensions by
all iterated midpoints are compact in the topology of coordinatewise convergence. -/
theorem isCompact_midpointTermTables [Countable A] (M : HadamardClass)
    {K : Set (A → A → ℝ)} (hK : IsCompact K) : IsCompact (M.midpointTermTables K) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · apply Set.Subsingleton.isCompact
    intro f _ g _
    funext t
    suffices False from this.elim
    induction t with
    | ih1 x => exact hA.false x
    | ih2 _ _ ih _ => exact ih
  obtain ⟨o⟩ := hA
  have closed : IsClosed (M.midpointTermTables K) := by
    apply IsSeqClosed.isClosed
    intro xs t hxs ht
    have ev u v := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht u) v
    refine ⟨allowed_of_tendsto (fun k => (hxs k).1) ev,
      hK.isClosed.mem_of_tendsto (tendsto_pi_nhds.mpr fun x =>
        tendsto_pi_nhds.mpr fun y => ev (.of x) (.of y))
        (Eventually.of_forall fun k => (hxs k).2.1), fun p q => ?_⟩
    have hdiv := (ev p q).div_const 2
    exact ⟨tendsto_nhds_unique (ev p (p * q)) (hdiv.congr fun k => ((hxs k).2.2 p q).1.symm),
      tendsto_nhds_unique (ev (p * q) q) (hdiv.congr fun k => ((hxs k).2.2 p q).2.symm)⟩
  have bound (a : A) : ∃ C : ℝ, ∀ t ∈ K, t o a ≤ C := by
    obtain ⟨C, hC⟩ := (hK.image ((continuous_apply a).comp (continuous_apply o))).bddAbove
    exact ⟨C, fun t ht => hC ⟨t, ht, rfl⟩⟩
  choose C hC using bound
  let R : FreeMagma A → ℝ := FreeMagma.rec C (fun _ _ x y => (x + y) / 2)
  apply (isCompact_Icc (a := 0) (b := fun u v => R u + R v)).of_isClosed_subset closed
  intro t ht
  obtain ⟨Y, _, f, hY, hf⟩ := ht.1
  have := M.cat0 Y hY
  have hm (p q : FreeMagma A) : f (p * q) = mid (f p) (f q) := by
    apply eq_mid_of_dist <;> simp only [hf]
    · exact (ht.2.2 p q).1
    · exact (ht.2.2 p q).2
  have hroot : mid (f (.of o)) (f (.of o)) = f (.of o) := by
    exact (eq_mid_of_dist (by simp) (by simp)).symm
  have rad (p : FreeMagma A) : dist (f (.of o)) (f p) ≤ R p := by
    induction p using FreeMagma.rec with
    | of a => exact (hf _ _).trans_le (hC a _ ht.2.1)
    | mul p q hp hq =>
      change dist (f (.of o)) (f (p * q)) ≤ (R p + R q) / 2
      rw [hm]
      have h := dist_mid_mid_le_add (f (.of o)) (f (.of o)) (f p) (f q)
      rw [hroot] at h
      linarith
  refine ⟨fun u v => hf u v ▸ dist_nonneg, fun u v => ?_⟩
  rw [← hf]
  exact (dist_triangle _ (f (.of o)) _).trans
    (add_le_add (by rw [dist_comm]; exact rad u) (rad v))

/-- A realization of each power supplies a table of all formal midpoint distances. -/
theorem PowerRealizable.nonempty_midpointTermTables {d : A → A → ℝ}
    (h : M.PowerRealizable d) (a b : A) (n : ℕ) :
    (M.midpointTermTables (M.midpointPowerTables d a b n)).Nonempty := by
  obtain ⟨t, ht⟩ := h.nonempty_midpointPowerTables a b n
  obtain ⟨u, hu, _⟩ := ht.1.exists_midpointTermTable ht
  exact ⟨u, hu⟩

/-- Substitute the midpoint of the two slices at block settings `u` and `v` for each
retained word. This map acts on vertex labels before extension to all midpoint terms. -/
@[expose] def midpointSliceLabels {B : Type*} {j : ℕ} (u v : Fin j → B)
    {n : ℕ} (x : Fin n → B) : FreeMagma (Fin (j + n) → B) :=
  FreeMagma.of (Fin.append u x) * FreeMagma.of (Fin.append v x)

/-- The linked-slice averaging map sends admissible midpoint-labelled grids to admissible
grids of the lower dimension. Its continuity follows from `continuous_pullMidpointTable`. -/
theorem pullMidpointTable_mem_of_linked_slices {d : A → A → ℝ} {a b : A}
    {j n : ℕ} {u v : Fin j → Option A} (huv : ∀ i, MidpointLinked a b (u i) (v i))
    {t : FreeMagma (Fin (j + n) → Option A) → FreeMagma (Fin (j + n) → Option A) → ℝ}
    (ht : t ∈ M.midpointTermTables (M.midpointPowerTables d a b (j + n))) :
    pullMidpointTable (midpointSliceLabels u v (n := n)) t ∈
      M.midpointTermTables (M.midpointPowerTables d a b n) := by
  obtain ⟨Y, _, f, hY, hf⟩ := ht.1
  have := M.cat0 Y hY
  let g := fun (s : Fin j → Option A) (x : Fin n → Option A) => f (.of (Fin.append s x))
  have hmid (x : Fin n → Option A) : f (midpointSliceLabels u v x) = mid (g u x) (g v x) := by
    apply eq_mid_of_dist <;> simp only [g, hf, midpointSliceLabels]
    · exact (ht.2.2 _ _).1
    · exact (ht.2.2 _ _).2
  apply pullMidpointTable_mem ht
  refine ⟨ht.1.comp (midpointSliceLabels u v), fun x y hxy => ?_⟩
  have hg (s r : Fin j → Option A) (z w : Fin n → Option A)
      (hs : ∀ i, MidpointLinked a b (s i) (r i)) (hz : ∀ i, MidpointLinked a b (z i) (w i)) :
      dist (g s z) (g r w) ^ 2 = (∑ i, midpointLinkLength d a b (s i) (r i) ^ 2) +
        ∑ i, midpointLinkLength d a b (z i) (w i) ^ 2 := by
    have happ : ∀ i, MidpointLinked a b (Fin.append s z i) (Fin.append r w i) := by
      intro i
      exact Fin.addCases (fun k => by simpa using hs k) (fun k => by simpa using hz k) i
    change dist (f _) (f _) ^ 2 = _
    have htapp := ht.2.1.2 _ _ happ
    dsimp only at htapp
    rw [hf, htapp, powTable, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  change t _ _ = _
  rw [← hf, hmid, hmid, ← Real.sqrt_sq dist_nonneg,
    dist_sq_midpoint_slices_of_linked g hg huv hxy]
  rfl

end HadamardClass

end Cslib.CAT0
