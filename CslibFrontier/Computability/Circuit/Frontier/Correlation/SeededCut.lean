/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
import CslibFrontier.Computability.Circuit.Frontier.Projection
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed circuit cut for seeded quadratic forms

The last `k` inputs of a circuit are visible seed bits. Choose a vertex cut before
conditioning on them. Both the data partition and the crossing wires stay fixed.

## Main results

* `sq_correlation_quadForm_mul_le_of_fixedSuffix` uses the output and the crossing
  trace to partition the data cube into rectangles at an arbitrary vertex cut.
* `abs_correlation_le_of_append_of_average` averages seed-dependent slice errors and
  charges an exceptional set of seeds by its density.
* `abs_correlation_le_of_append_of_averageSecondMoment` averages square-root second-moment
  multipliers by Jensen's inequality.
* `abs_correlation_le_of_seededCut` charges the fraction of seeds with insufficient rank
  at that one cut.
* `abs_correlation_le_of_seededLayout` chooses the cut from a graph layout. If every
  data cut of size r ≤ n has rank at least `ρ` except on at most b seeds, a width-w
  layout gives absolute correlation at most
  `ε + b / 2^k` whenever `ε ≥ 0` and `2^(w+1) ≤ ε² 2^ρ`. The bad seeds may vary
  with the cut. This finite criterion requires a separate rank estimate for the target.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped BigOperators

variable {n k : ℕ} {σ : Signature} (c : Circuit σ (n + k) 1)
  (I : Interpretation σ Bool) (Acc : Set Bool)

/-- Appending the same suffix preserves equality on a full-domain set when the prefixes agree
on its preimage. -/
theorem eqOn_append_right_of_eqOn_preimage {x y : Fin n → Bool} (z : Fin k → Bool)
    {D : Set (Fin (n + k))} (h : EqOn x y (Fin.castAdd k ⁻¹' D)) :
    EqOn (Fin.append x z) (Fin.append y z) D := by
  intro i
  induction i using Fin.addCases with
  | left j => intro hj; simpa only [Fin.append_left] using h (show j ∈ Fin.castAdd k ⁻¹' D from hj)
  | right j => intro; simp only [Fin.append_right]

-- Unread coordinates on the right need not agree. Change the input there before splicing.
private theorem adjust_unread {U ι V E : Type*} {N : Network U ι V E}
    {y u : ι → U} {β : E → U} {L : Set V} (hy : N.Satisfies y β)
    (hu : EqOn u y (N.read \ N.readIn L)) :
    ∃ y', N.Satisfies y' β ∧ EqOn u y' (N.readIn L)ᶜ := by
  classical
  refine ⟨N.read.piecewise y u, fun v => N.constraint_congr v y _ β β
    (fun i hi => (piecewise_eq_of_mem N.read y u ⟨v, mem_univ v, hi⟩).symm)
    (fun _ _ => rfl) (hy v), ?_⟩
  intro i hi
  by_cases h : i ∈ N.read
  · exact (hu ⟨h, hi⟩).trans (piecewise_eq_of_mem N.read y u h).symm
  · exact (piecewise_eq_of_notMem N.read y u h).symm

/-- At any vertex cut, fixing a seed gives a rectangle partition indexed by the
output bit and the crossing trace. Unread bits may lie on either side of the cut. -/
theorem sq_correlation_quadForm_mul_le_of_fixedSuffix (L : Set (Compiler.Vertex c))
    (X : Set (Fin n))
    (hl : Fin.castAdd k ⁻¹' (Compiler.network c I fun _ => Acc).readIn L ⊆ X)
    (hr : Fin.castAdd k ⁻¹' ((Compiler.network c I fun _ => Acc).read \
      (Compiler.network c I fun _ => Acc).readIn L) ⊆ Xᶜ)
    (z : Fin k → Bool) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I (Fin.append x z) 0 ∈ Acc} ^ 2 *
      2 ^ (Q + Qᵀ).cutRank X ≤ 2 * 2 ^ ((Compiler.graph c).edgeCut L).ncard := by
  classical
  let E := (Compiler.graph c).edgeCut L
  let val (x : Fin n → Bool) := c.eval I (Fin.append x z) 0
  let tr (x : Fin n → Bool) (e : Compiler.Edge c) :=
    c.program.trace I (Fin.append x z) e.signal.val
  let msg (x : Fin n → Bool) := (val x, E.domRestrict (tr x))
  refine (sq_correlation_quadForm_mul_le Q _ msg X
    (fun _ _ h => iff_of_eq (congrArg (· ∈ Acc) (congrArg Prod.fst h))) ?_).trans ?_
  · intro x
    let C := {u | msg u = msg x}
    refine ⟨X.domRestrict '' C, Xᶜ.domRestrict '' C, ?_⟩
    ext u
    constructor
    · intro hu
      exact ⟨⟨u, hu, rfl⟩, u, hu, rfl⟩
    rintro ⟨⟨a, ha, hau⟩, b, hb, hbu⟩
    let N := Compiler.network c I fun _ => {val x}
    have hs (v) (hv : v ∈ C) : N.Satisfies (Fin.append v z) (tr v) := by
      apply Compiler.satisfies_iff.mpr
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact congrArg Prod.fst hv, rfl⟩
    have ht : E.domRestrict (tr a) = E.domRestrict (tr b) :=
      congrArg Prod.snd ((show msg a = msg x from ha).trans (show msg b = msg x from hb).symm)
    obtain ⟨_, hb', hu⟩ := adjust_unread (L := L) (hs b hb)
      (eqOn_append_right_of_eqOn_preimage z ((domRestrict_eq_domRestrict_iff.mp hbu.symm).mono hr))
    obtain ⟨γ, hγ, hleft, _⟩ := (hs a ha).splice (L := L) hb'
      (domRestrict_eq_domRestrict_iff.mp ht)
      (eqOn_append_right_of_eqOn_preimage z
        ((domRestrict_eq_domRestrict_iff.mp hau.symm).mono hl)) hu
    obtain ⟨ho, he⟩ := Compiler.satisfies_iff.mp hγ
    refine Prod.ext (ho 0) ?_
    have heq : γ = tr u := he
    rw [heq] at hleft
    exact (domRestrict_eq_domRestrict_iff.mpr
      (hleft.mono (N.edgeCut_subset_touching L))).trans (congrArg Prod.snd ha)
  · have h := ncard_le_card (range msg)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, Nat.card_coe_set_eq] at h
    exact_mod_cast h

/-- Average seed-dependent correlation bounds over the suffix. Outside `B`, the slice at
`z` may cost a nonnegative error `e z` plus the uniform residual `r`. The mean of `e` costs
only `ε`, while the exceptional seeds cost their density. -/
theorem abs_correlation_le_of_append_of_average (S T : Set (Fin (n + k) → Bool))
    (B : Set (Fin k → Bool)) (e : (Fin k → Bool) → ℝ) {ε r : ℝ}
    (he : ∀ z, 0 ≤ e z) (hr : 0 ≤ r) (havg : ∑ z, e z ≤ ε * 2 ^ k)
    (h : ∀ z ∉ B,
      |correlation {x | Fin.append x z ∈ S} {x | Fin.append x z ∈ T}| ≤ e z + r) :
    |correlation S T| ≤ ε + r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let q := fun z : Fin k → Bool =>
    correlation {x | Fin.append x z ∈ S} {x | Fin.append x z ∈ T}
  have hk : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by
    simp [Fintype.card_bool]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ k)
  have hc := correlation_mul_card_slice S T
    ((Equiv.prodComm _ _).trans (Fin.appendEquiv (α := Bool) n k))
  rw [hk] at hc
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity)]
  change correlation S T * 2 ^ k = ∑ z, q z at hc
  have hs : |correlation S T| * 2 ^ k ≤ ∑ z, |q z| := by
    simpa only [← hc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      using Finset.abs_sum_le_sum_abs q Finset.univ
  have hsum : (∑ z, |q z|) ≤
      ∑ z : Fin k → Bool, (e z + r + if z ∈ B then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : z ∈ B
    · simpa only [ite_eq_left hz] using (abs_correlation_le_one _ _).trans
        (show (1 : ℝ) ≤ e z + r + 1 by linarith [he z])
    · simpa only [ite_eq_right hz, add_zero] using h z hz
  refine hs.trans (hsum.trans ?_)
  have hbad : (∑ z : Fin k → Bool, if z ∈ B then (1 : ℝ) else 0) = B.ncard := by
    rw [Finset.sum_boole, ← ncard_coe_finset, Finset.coe_filter_univ]
    rfl
  calc
    ∑ z : Fin k → Bool, (e z + r + if z ∈ B then (1 : ℝ) else 0)
        = (∑ z, e z) + r * 2 ^ k + B.ncard := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, Finset.card_univ, hk, hbad, mul_comm r]
    _ ≤ (ε + r) * 2 ^ k + B.ncard := by
      rw [add_mul]
      linarith
    _ = ε * 2 ^ k + r * 2 ^ k + B.ncard := by ring

/-- Average bounds of the form `a z + √(b z) * r` over seed slices. The linear term averages
to `α`; Jensen bounds the mean square-root term by `√β`, and exceptional seeds still cost only
their density. -/
theorem abs_correlation_le_of_append_of_averageSecondMoment
    (S T : Set (Fin (n + k) → Bool)) (B : Set (Fin k → Bool))
    (a b : (Fin k → Bool) → ℝ) {α β r : ℝ}
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) (hr : 0 ≤ r)
    (hα : (𝔼 z, a z) ≤ α) (hβ : (𝔼 z, b z) ≤ β)
    (h : ∀ z ∉ B,
      |correlation {x | Fin.append x z ∈ S} {x | Fin.append x z ∈ T}| ≤
        a z + √(b z) * r) :
    |correlation S T| ≤
      α + √β * r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let e := fun z => a z + √(b z) * r
  have he (z) : 0 ≤ e z := by
    dsimp only [e]
    exact add_nonneg (ha z) (mul_nonneg (Real.sqrt_nonneg _) hr)
  have hsqrt : (𝔼 z, √(b z)) ≤ √β :=
    (Fintype.expect_sqrt_le_sqrt_expect b hb).trans (Real.sqrt_le_sqrt hβ)
  have heavg : (𝔼 z, e z) ≤ α + √β * r := by
    change Finset.univ.expect (fun z => a z + √(b z) * r) ≤ _
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    exact add_le_add hα (mul_le_mul_of_nonneg_right hsqrt hr)
  have havg : ∑ z, e z ≤ (α + √β * r) * 2 ^ k := by
    rw [Fintype.expect_eq_sum_div_card] at heavg
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] at heavg
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp heavg
  simpa only [e, add_zero] using
    (abs_correlation_le_of_append_of_average S T B e (ε :=
      α + √β * r) (r := 0) he (by norm_num) havg
      (fun z hz => by simpa only [add_zero] using h z hz))

/-- For a uniform seed, a bound `ε` off a set of bad seeds costs at most their density.
The target and circuit may both depend on the seed. -/
private theorem abs_correlation_le_of_append (S T : Set (Fin (n + k) → Bool))
    (B : Set (Fin k → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z ∉ B, |correlation {x | Fin.append x z ∈ S} {x | Fin.append x z ∈ T}| ≤ ε) :
    |correlation S T| ≤ ε + B.ncard / (2 : ℝ) ^ k := by
  simpa only [zero_add] using abs_correlation_le_of_append_of_average S T B (fun _ => 0)
    (ε := 0) (r := ε) (fun _ => le_rfl) hε (by simp)
    (fun z hz => by simpa only [zero_add] using h z hz)

/-- A circuit on the data and seed bits has small correlation if few seeds have low
polar rank at the data cut picked by this circuit. Other cuts may have different bad seeds. -/
theorem abs_correlation_le_of_seededCut (L : Set (Compiler.Vertex c))
    (X : Set (Fin n))
    (hl : Fin.castAdd k ⁻¹' (Compiler.network c I fun _ => Acc).readIn L ⊆ X)
    (hr : Fin.castAdd k ⁻¹' ((Compiler.network c I fun _ => Acc).read \
      (Compiler.network c I fun _ => Acc).readIn L) ⊆ Xᶜ)
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℕ}
    (hgap : 2 * (2 : ℝ) ^ ((Compiler.graph c).edgeCut L).ncard ≤ ε ^ 2 * 2 ^ ρ) :
    |correlation S {u | c.eval I u 0 ∈ Acc}| ≤
      ε + ({z | (Q z + (Q z)ᵀ).cutRank X < ρ}.ncard : ℝ) / 2 ^ k := by
  apply abs_correlation_le_of_append _ _ _ hε
  intro z hz
  have hs : {x | Fin.append x z ∈ S} = {x | BitString.quadForm (Q z) x} :=
    Set.ext fun x => hS x z
  rw [hs]
  apply abs_le_of_sq_le_sq _ hε
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (Q z + (Q z)ᵀ).cutRank X)
  refine (sq_correlation_quadForm_mul_le_of_fixedSuffix c I Acc L X hl hr z (Q z)).trans
    (hgap.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hz))
    (sq_nonneg _)

/-- A single layout prefix suffices. If fewer than `r` data bits are read, use all vertices
and pad the cut with unread data coordinates. For each data
cut of size `r` the polar rank may fall below `ρ` on a different set of at most `b` seeds.
The width bound includes the cost of processing the seed bits. -/
theorem abs_correlation_le_of_seededLayout (π : Layout (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    {r ρ b : ℕ} (hr : r ≤ n)
    (hbad : ∀ X : Set (Fin n), X.ncard = r →
      {z | (Q z + (Q z)ᵀ).cutRank X < ρ}.ncard ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : 2 * (2 : ℝ) ^ (Compiler.graph c).width π ≤ ε ^ 2 * 2 ^ ρ) :
    |correlation S {u | c.eval I u 0 ∈ Acc}| ≤ ε + b / (2 : ℝ) ^ k := by
  let N := Compiler.network c I fun _ => Acc
  let D : Network Bool (Fin n) (Compiler.Vertex c) (Compiler.Edge c) :=
    (N.reindex finSumFinEquiv.symm).hide
  have hsite (v) : (D.readAt v).ncard ≤ 1 := by
    refine (Network.ncard_readAt_hide_le _ v).trans ?_
    rw [Network.ncard_readAt_reindex]
    exact Compiler.ncard_readAt_le I (fun _ => Acc) v
  obtain ⟨L, X, hl, hu, hx, hw⟩ : ∃ L : Set (Compiler.Vertex c), ∃ X : Set (Fin n),
      D.readIn L ⊆ X ∧ D.read \ D.readIn L ⊆ Xᶜ ∧ X.ncard = r ∧
      ((Compiler.graph c).edgeCut L).ncard ≤ (Compiler.graph c).width π := by
    rcases le_total r D.read.ncard with h | h
    · obtain ⟨t, -, ht⟩ := D.exists_ncard_readIn_initial_eq π hsite (k := r) h
      exact ⟨π.initial t, D.readIn (π.initial t), Subset.rfl, fun _ hi => hi.2, ht,
        (Compiler.graph c).ncard_frontier_le_width π t⟩
    · obtain ⟨X, hX, -, hx⟩ := exists_subsuperset_card_eq (subset_univ D.read) h
        (by simpa using hr)
      exact ⟨univ, X, hX, fun _ hi => (hi.2 hi.1).elim, hx, by simp⟩
  have hg := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hw)
    (by norm_num : (0 : ℝ) ≤ 2)).trans hgap
  refine (abs_correlation_le_of_seededCut c I Acc L X hl hu Q S hS hε hg).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hbad X hx)) (by positivity))

end Cslib.Circuits.Frontier
