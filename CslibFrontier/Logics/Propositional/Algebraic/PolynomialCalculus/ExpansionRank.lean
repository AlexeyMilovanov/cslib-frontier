/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.ConnectedSetCount
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The rank of the expansion pseudo-reduction operator

Theorem 5.4 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
bounds the rank of the expansion operator of Definition 5.2
(`Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator`) from below. Let the graph of a clustered
representation be an `(s, c)`-boundary expander with `m` left and `n` right vertices. Suppose that
every right cluster has at least `D` variables and that every monomial with at most one variable
from each cluster is standard modulo the background. Let `κ` bound the degree of the graph on the
left vertices that joins two of them when they have a common right neighbour
(`Cslib.Logic.PL.PC.ClusteredAxioms.leftGraph`). For `1 ≤ k ≤ min(K, n)` put `p = k / n`. If
`4 κ p ^ c < 1`, then the operator on the functions of degree at most `k` has rank at least
`(1 - m p ^ c / (1 - 4 κ p ^ c)) C(n, k) D ^ k`.

A set `A` of right vertices is *`s`-boundary-avoiding* if it contains the boundary of no nonempty
set of at most `s` left vertices; equivalently, its `s`-support is empty. A standard monomial whose
clusters lie in a boundary-avoiding set is fixed by the operator (equation (13)), and choosing one
variable in each cluster of a boundary-avoiding `k`-set gives `D ^ k` such monomials. The `k`-sets
that are not boundary-avoiding contain the boundary of a nonempty set `J` of at most `s` left
vertices, and a smallest such `J` is connected in the left graph. There are at most `m (4 κ) ^ (j -
1)` connected sets of `j` left vertices (`SimpleGraph.card_le_of_forall_connected_induce`), and at
most `C(n, k) p ^ |∂J| ≤ C(n, k) p ^ (c j)` of the `k`-sets contain the boundary of one of them.
Summing the geometric series bounds the number of these `k`-sets by `m p ^ c / (1 - 4 κ p ^ c) C(n,
k)`.

## Main definitions

* `Cslib.Logic.PL.PC.ClusteredAxioms.leftGraph`: the graph on the left vertices.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsBoundaryAvoiding`: `s`-boundary-avoiding sets.

## Main results

* `Cslib.Logic.PL.PC.ClusteredAxioms.le_finrank_range_expansionOperator`: Theorem 5.4.
* `Cslib.Logic.PL.PC.ClusteredAxioms.degree_leftGraph_le`: if the left and right degrees are at
  most `Δ_L` and `Δ_R`, one may take `κ = Δ_L (Δ_R - 1)`.
* `Cslib.Logic.PL.PC.ClusteredAxioms.support_eq_empty_iff`: a set is boundary-avoiding exactly
  when its support is empty.
* `Cslib.Logic.PL.PC.ClusteredAxioms.card_mul_pow_le_finrank`: boundary-avoiding sets give fixed
  monomials.
* `Cslib.Logic.PL.PC.ClusteredAxioms.card_le_of_forall_not_isBoundaryAvoiding`: the union bound.

## Implementation notes

* The report draws the `k`-set `A` uniformly at random and bounds probabilities; here the same
  bounds are counts of `k`-sets.
* The report asks that every right cluster have the same positive size `D` and that `κ ≥ 1`; here
  every cluster has at least `D` variables, and any `κ` bounding the degrees may be used. The
  report's `κ = max(1, Δ_L (Δ_R - 1))` is at least the `κ = Δ_L (Δ_R - 1)` of
  `degree_leftGraph_le`.
* Only the definition of the operator is used, so the bound holds for every `s`, `K` and admissible
  order, without the hypotheses of Lemma 5.3.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 5.2
-/

public section

namespace Cslib.Logic.PL.PC.ClusteredAxioms

open Finset Cslib.BitString Module

variable {𝕜 V L R : Type*} (C : ClusteredAxioms 𝕜 V L R)

/-! ### The graph on the left vertices -/

/-- The graph on the left vertices in which two vertices are adjacent when they have a common
right neighbour. -/
def leftGraph : SimpleGraph L where
  Adj u u' := u ≠ u' ∧ ∃ v ∈ C.nbrs u, v ∈ C.nbrs u'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hv => ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem leftGraph_adj {u u' : L} :
    C.leftGraph.Adj u u' ↔ u ≠ u' ∧ ∃ v ∈ C.nbrs u, v ∈ C.nbrs u' :=
  Iff.rfl

instance [DecidableEq L] [DecidableEq R] : DecidableRel C.leftGraph.Adj := fun _ _ =>
  decidable_of_iff _ C.leftGraph_adj.symm

/-- **Degrees of the left graph** (Theorem 5.4): if every left vertex has at most `Δ_L` right
neighbours and every right vertex at most `Δ_R` left neighbours, the left graph has maximum degree
at most `Δ_L (Δ_R - 1)`. -/
theorem degree_leftGraph_le [Fintype L] [DecidableEq L] [DecidableEq R] {ΔL ΔR : ℕ}
    (hL : ∀ u, #(C.nbrs u) ≤ ΔL) (hR : ∀ v, #({u | v ∈ C.nbrs u} : Finset L) ≤ ΔR) (u : L) :
    C.leftGraph.degree u ≤ ΔL * (ΔR - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc #(C.leftGraph.neighborFinset u)
      ≤ #((C.nbrs u).biUnion fun v => ({u' | v ∈ C.nbrs u'} : Finset L).erase u) := by
        refine card_le_card fun u' hu' => ?_
        obtain ⟨hne, v, hv, hv'⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu'
        exact mem_biUnion.2 ⟨v, hv, mem_erase.2 ⟨hne.symm, mem_filter.2 ⟨mem_univ _, hv'⟩⟩⟩
    _ ≤ ∑ v ∈ C.nbrs u, #(({u' | v ∈ C.nbrs u'} : Finset L).erase u) := card_biUnion_le
    _ ≤ ∑ _v ∈ C.nbrs u, (ΔR - 1) := sum_le_sum fun v hv => by
        rw [card_erase_of_mem (s := ({u' | v ∈ C.nbrs u'} : Finset L)) (a := u)
          (mem_filter.2 ⟨mem_univ _, hv⟩)]
        exact Nat.sub_le_sub_right (hR v) 1
    _ ≤ ΔL * (ΔR - 1) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hL u)

/-! ### Boundary-avoiding sets -/

section Avoiding

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- A set `A` of right vertices is **`s`-boundary-avoiding** if it contains the boundary of no
nonempty set of at most `s` left vertices. -/
@[expose] def IsBoundaryAvoiding (s : ℝ) (A : Finset R) : Prop :=
  ∀ J : Finset L, J.Nonempty → (#J : ℝ) ≤ s → ¬C.boundary J ⊆ A

/-- A set is boundary-avoiding exactly when its support is empty (Section 5.2). -/
theorem support_eq_empty_iff {s : ℝ} {A : Finset R} :
    C.support s A = ∅ ↔ C.IsBoundaryAvoiding s A := by
  rw [← subset_empty, support_subset_iff]
  refine ⟨fun h J hJ hs hA => hJ.ne_empty (subset_empty.1 (h J hs hA)), fun h J hs hA => ?_⟩
  rw [subset_empty]
  by_contra hne
  exact h J (ne_empty_iff_nonempty.1 hne) hs hA

omit [Fintype L] [DecidableEq L] [Fintype R] in
open Classical in
/-- Choosing one variable in each cluster of a set `A` of right vertices, each of at least `D`
variables, gives at least `D ^ |A|` sets of variables with one variable in each cluster of `A`. -/
private theorem pow_le_card_filter_image_eq [Fintype V] {D : ℕ} (hD : ∀ v, D ≤ #(C.vars v))
    (A : Finset R) :
    D ^ #A ≤ #({S : Finset V | S.image C.cluster = A ∧ Set.InjOn C.cluster S} :
      Finset (Finset V)) := by
  have hcl {f : (v : R) → v ∈ A → V} (hf : f ∈ A.pi C.vars) (v : R) (hv : v ∈ A) :
      C.cluster (f v hv) = v :=
    mem_vars.1 (mem_pi.1 hf v hv)
  have himage {f : (v : R) → v ∈ A → V} (hf : f ∈ A.pi C.vars) :
      (A.attach.image fun v => f v.val v.property).image C.cluster = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      obtain ⟨⟨w, hw⟩, -, rfl⟩ := mem_image.1 hi
      rw [hcl hf w hw]
      exact hw
    · intro hv
      exact mem_image.2 ⟨f v hv, mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩, hcl hf v hv⟩
  calc D ^ #A ≤ ∏ v ∈ A, #(C.vars v) := pow_card_le_prod _ _ _ fun v _ => hD v
    _ = #(A.pi C.vars) := (card_pi _ _).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun f => A.attach.image fun v => f v.val v.property)
        (fun f hf => ?_) fun f hf f' hf' h => ?_
      · have hinj : Set.InjOn C.cluster (A.attach.image fun v => f v.val v.property : Set V) := by
          intro i hi i' hi' h
          obtain ⟨⟨w, hw⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 hi)
          obtain ⟨⟨w', hw'⟩, -, rfl⟩ := mem_image.1 (mem_coe.1 hi')
          rw [hcl (mem_coe.1 hf) w hw, hcl (mem_coe.1 hf) w' hw'] at h
          subst h
          rfl
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, himage (mem_coe.1 hf), hinj⟩)
      · funext v hv
        have h' : (A.attach.image fun v => f v.val v.property) =
            A.attach.image fun v => f' v.val v.property := h
        have hmem : f v hv ∈ A.attach.image fun v => f' v.val v.property := by
          rw [← h']
          exact mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
        obtain ⟨⟨w, hw⟩, -, hw'⟩ := mem_image.1 hmem
        have hwv : w = v := by
          rw [← hcl (mem_coe.1 hf') w hw, ← hcl (mem_coe.1 hf) v hv, ← hw']
        subst hwv
        exact hw'.symm

variable [Field 𝕜] [Fintype V] [DecidableEq V] (o : AdmissibleOrder V)

/-- **Equation (13) for boundary-avoiding sets**: a standard monomial whose clusters lie in a
boundary-avoiding set is fixed by the operator. -/
theorem expansionOperator_monomial_eq_self_of_isBoundaryAvoiding {s : ℝ} {K : ℕ}
    {A : Finset R} (hA : C.IsBoundaryAvoiding s A) {S : Finset V} (hSA : S.image C.cluster ⊆ A)
    (hS : #S ≤ K) (hstd : IsStandard o (Ideal.span C.background) S) :
    C.expansionOperator o s K ⟨monomial 𝕜 S, monomial_mem_lowDegree hS⟩ = monomial 𝕜 S := by
  refine expansionOperator_monomial_eq_self hS hstd (subset_empty.1 ?_)
  rw [← (C.support_eq_empty_iff (s := s)).2 hA]
  exact support_mono hSA

/-- **Fixed monomials** (proof of Theorem 5.4). Suppose every right cluster has at least `D`
variables and every monomial with at most one variable in each cluster is standard. Choosing one
variable in each cluster of a boundary-avoiding `k`-set gives `D ^ k` monomials fixed by the
operator, and all of these are linearly independent. So a family `𝒜` of boundary-avoiding `k`-sets
gives rank at least `|𝒜| D ^ k` on the functions of degree at most `k`. -/
theorem card_mul_pow_le_finrank {s : ℝ} {K k D : ℕ} (hkK : k ≤ K) (hD : ∀ v, D ≤ #(C.vars v))
    (hstd : ∀ S : Finset V, Set.InjOn C.cluster S → IsStandard o (Ideal.span C.background) S)
    {𝒜 : Finset (Finset R)} (h𝒜 : ∀ A ∈ 𝒜, #A = k ∧ C.IsBoundaryAvoiding s A) :
    #𝒜 * D ^ k ≤ finrank 𝕜 (LinearMap.range
      (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
  classical
  -- the monomials with one variable in each cluster of a set of `𝒜`
  let 𝒮 : Finset (Finset V) := {S | S.image C.cluster ∈ 𝒜 ∧ Set.InjOn C.cluster S}
  have hfib (A : Finset R) (hA : A ∈ 𝒜) : D ^ k ≤ #{S ∈ 𝒮 | S.image C.cluster = A} := by
    rw [← (h𝒜 A hA).1]
    refine (C.pow_le_card_filter_image_eq hD A).trans (card_le_card fun S hS => ?_)
    obtain ⟨-, himage, hinj⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, himage ▸ hA, hinj⟩, himage⟩
  have hcard : #𝒜 * D ^ k ≤ #𝒮 := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S.image C.cluster) (s := 𝒮) (t := 𝒜)
      fun S hS => (mem_filter.1 (mem_coe.1 hS)).2.1, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfib
  have hinj : Function.Injective (monomial 𝕜 : Finset V → (V → Bool) → 𝕜) := fun S T h =>
    (monomialBasis 𝕜 V).injective (by rwa [monomialBasis_apply, monomialBasis_apply])
  let M : Finset ((V → Bool) → 𝕜) := 𝒮.image (monomial 𝕜)
  have hli : LinearIndepOn 𝕜 id (M : Set ((V → Bool) → 𝕜)) := by
    refine (monomialBasis 𝕜 V).linearIndependent.linearIndepOn_id.mono fun g hg => ?_
    obtain ⟨S, -, rfl⟩ := mem_image.1 (mem_coe.1 hg)
    exact ⟨S, monomialBasis_apply S⟩
  have hspan : Submodule.span 𝕜 (M : Set ((V → Bool) → 𝕜)) ≤
      LinearMap.range (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK)) := by
    refine Submodule.span_le.2 fun g hg => ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_coe.1 hg)
    obtain ⟨-, hS𝒜, hSinj⟩ := mem_filter.1 hS
    have hSk : #S = k := by
      rw [← card_image_of_injOn hSinj]
      exact (h𝒜 _ hS𝒜).1
    exact ⟨⟨monomial 𝕜 S, monomial_mem_lowDegree hSk.le⟩,
      C.expansionOperator_monomial_eq_self_of_isBoundaryAvoiding o (h𝒜 _ hS𝒜).2 subset_rfl
        (hSk.trans_le hkK) (hstd S hSinj)⟩
  calc #𝒜 * D ^ k ≤ #𝒮 := hcard
    _ = #M := (card_image_of_injective _ hinj).symm
    _ = finrank 𝕜 (Submodule.span 𝕜 (M : Set ((V → Bool) → 𝕜))) :=
        (finrank_span_finset_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono hspan

end Avoiding

/-! ### The union bound -/

/-- **Lowering a binomial coefficient**: a `b`-set lies in at most a `(k / n) ^ b` fraction of the
`k`-subsets of an `n`-set. -/
private theorem choose_sub_le {n k b : ℕ} (hb : b ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    ((n - b).choose (k - b) : ℝ) ≤ n.choose k * ((k : ℝ) / n) ^ b := by
  have h₁ := Nat.choose_mul (n := n) (k := k) (s := b) hb
  have h₂ := Nat.choose_mul_pow_le hkn b
  have hnb : 0 < n.choose b := Nat.choose_pos (hb.trans hkn)
  have h : (n - b).choose (k - b) * n ^ b ≤ n.choose k * k ^ b := by
    refine Nat.le_of_mul_le_mul_left ?_ hnb
    calc n.choose b * ((n - b).choose (k - b) * n ^ b) = n.choose k * (k.choose b * n ^ b) := by
          rw [← mul_assoc, ← h₁, mul_assoc]
      _ ≤ n.choose k * (n.choose b * k ^ b) := Nat.mul_le_mul_left _ h₂
      _ = n.choose b * (n.choose k * k ^ b) := by ring
  have hnpos : (0 : ℝ) < (n : ℝ) ^ b := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hnpos]
  exact_mod_cast h

section Union

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [Fintype L] [DecidableEq L] in
/-- **Connected witnesses** (proof of Theorem 5.4): a set that is not boundary-avoiding contains
the boundary of a nonempty set of at most `s` left vertices that is connected in the left graph.
A smallest such set is connected: a part with no neighbours in the rest has a smaller boundary,
inside the boundary of the whole. -/
theorem exists_connected_of_not_isBoundaryAvoiding {s : ℝ} {A : Finset R}
    (hA : ¬C.IsBoundaryAvoiding s A) :
    ∃ J : Finset L, J.Nonempty ∧ (#J : ℝ) ≤ s ∧ (C.leftGraph.induce (J : Set L)).Connected ∧
      C.boundary J ⊆ A := by
  classical
  have hex : ∃ n : ℕ, ∃ J : Finset L, #J = n ∧ J.Nonempty ∧ (#J : ℝ) ≤ s ∧ C.boundary J ⊆ A := by
    simp only [IsBoundaryAvoiding, not_forall, not_not] at hA
    obtain ⟨J, hJ, hJs, hJA⟩ := hA
    exact ⟨#J, J, rfl, hJ, hJs, hJA⟩
  obtain ⟨J, hJcard, hJne, hJs, hJA⟩ := Nat.find_spec hex
  refine ⟨J, hJne, hJs, ?_, hJA⟩
  refine C.leftGraph.connected_induce_of_forall_exists_adj hJne fun P hPJ hP hPne => ?_
  by_contra! hno
  have hsub : C.boundary P ⊆ C.boundary J := by
    intro v hv
    obtain ⟨w, hwP, hwv, huniq⟩ := Bipartite.mem_uniqueNeighbors_iff.1 hv
    refine Bipartite.mem_uniqueNeighbors_iff.2 ⟨w, hPJ hwP, hwv, fun w' hw' hw'v => ?_⟩
    by_cases hw'P : w' ∈ P
    · exact huniq w' hw'P hw'v
    · exact absurd ((C.leftGraph_adj).2 ⟨fun h : w = w' => hw'P (h ▸ hwP), v, adj_iff.1 hwv,
        adj_iff.1 hw'v⟩) (hno w hwP w' hw' hw'P)
  have hlt : #P < #J := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hPJ, hPne⟩)
  have hPs : (#P : ℝ) ≤ s := le_trans (by exact_mod_cast card_le_card hPJ) hJs
  exact absurd (lt_of_lt_of_eq hlt hJcard)
    (not_lt.2 (Nat.find_min' (m := #P) hex ⟨P, rfl, hP, hPs, hsub.trans hJA⟩))

omit [Fintype L] [DecidableEq L] in
/-- On an `(s, c)`-boundary expander, the boundary of a set `J` of at most `s` left vertices lies in
at most `C(n, k) ((k / n) ^ c) ^ |J|` of the `k`-sets of right vertices. -/
private theorem card_filter_boundary_subset_le {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card R) {J : Finset L} (hJs : (#J : ℝ) ≤ s) :
    (#({A ∈ powersetCard k univ | C.boundary J ⊆ A} : Finset (Finset R)) : ℝ) ≤
      (Fintype.card R).choose k * (((k : ℝ) / Fintype.card R) ^ c) ^ #J := by
  have hn : 0 < Fintype.card R := by omega
  have hp0 : (0 : ℝ) < k / Fintype.card R := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hp1 : (k : ℝ) / Fintype.card R ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hkn) (by positivity)
  have hcb : c * #J ≤ #(C.boundary J) := hexp J hJs
  by_cases hb : #(C.boundary J) ≤ k
  · have hpow : ((k : ℝ) / Fintype.card R) ^ #(C.boundary J) ≤
        (((k : ℝ) / Fintype.card R) ^ c) ^ #J := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hcb
    rw [card_powersetCard_filter_subset (subset_univ _) hb, card_univ]
    exact (choose_sub_le hb hkn hn).trans
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  · rw [filter_eq_empty_iff.2 fun A hA hsub =>
        hb ((card_le_card hsub).trans (mem_powersetCard.1 hA).2.le), card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg hp0.le c) _)

/-- **The union bound** (proof of Theorem 5.4). Let `κ` bound the degrees of the left graph, let
`1 ≤ k ≤ n` and `p = k / n`, and suppose `4 κ p ^ c < 1`. Then at most
`m p ^ c / (1 - 4 κ p ^ c) C(n, k)` of the `k`-sets of right vertices are not boundary-avoiding. -/
theorem card_le_of_forall_not_isBoundaryAvoiding {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {k κ : ℕ} (hκ : ∀ u, C.leftGraph.degree u ≤ κ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card R)
    (hp : 4 * κ * ((k : ℝ) / Fintype.card R) ^ c < 1) {𝒜 : Finset (Finset R)}
    (h𝒜 : ∀ A ∈ 𝒜, #A = k ∧ ¬C.IsBoundaryAvoiding s A) :
    (#𝒜 : ℝ) ≤ Fintype.card L * ((k : ℝ) / Fintype.card R) ^ c /
      (1 - 4 * κ * ((k : ℝ) / Fintype.card R) ^ c) * (Fintype.card R).choose k := by
  classical
  have hn : 0 < Fintype.card R := by omega
  have hp0 : (0 : ℝ) < k / Fintype.card R := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  set n := Fintype.card R
  set m := Fintype.card L
  set p : ℝ := k / n with hp_def
  set q : ℝ := p ^ c with hq_def
  have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le c
  -- the nonempty sets of at most `s` left vertices that are connected in the left graph
  let 𝒥 : Finset (Finset L) :=
    {J | J.Nonempty ∧ (#J : ℝ) ≤ s ∧ (C.leftGraph.induce (J : Set L)).Connected}
  -- every set of `𝒜` contains the boundary of a set of `𝒥`
  have hcover : 𝒜 ⊆ 𝒥.biUnion fun J => {A ∈ powersetCard k univ | C.boundary J ⊆ A} := by
    intro A hA
    obtain ⟨J, hJne, hJs, hJc, hJA⟩ := C.exists_connected_of_not_isBoundaryAvoiding (h𝒜 A hA).2
    exact mem_biUnion.2 ⟨J, mem_filter.2 ⟨mem_univ _, hJne, hJs, hJc⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (h𝒜 A hA).1⟩, hJA⟩⟩
  -- the `k`-sets that contain the boundary of a set `J` of `𝒥`
  have hterm (J : Finset L) (hJ : J ∈ 𝒥) :
      (#({A ∈ powersetCard k univ | C.boundary J ⊆ A} : Finset (Finset R)) : ℝ) ≤
        n.choose k * q ^ #J := by
    rw [hq_def, hp_def]
    exact C.card_filter_boundary_subset_le hexp hk hkn (mem_filter.1 hJ).2.2.1
  -- the connected sets of each size
  have hfib (i : ℕ) : (#({J ∈ 𝒥 | #J = i + 1} : Finset (Finset L)) : ℝ) ≤ m * (4 * κ) ^ i := by
    have h := C.leftGraph.card_le_of_forall_connected_induce hκ
      (𝒮 := {J ∈ 𝒥 | #J = i + 1}) fun J hJ =>
        ⟨(mem_filter.1 hJ).2, (mem_filter.1 (mem_filter.1 hJ).1).2.2.2⟩
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have h0 : ({J ∈ 𝒥 | #J = 0} : Finset (Finset L)) = ∅ :=
    filter_eq_empty_iff.2 fun J hJ h => (mem_filter.1 hJ).2.1.ne_empty (card_eq_zero.1 h)
  have hgeom : ∑ i ∈ range m, (4 * κ * q) ^ i ≤ 1 / (1 - 4 * κ * q) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (by positivity) hp
    rwa [← range_eq_Ico, pow_zero] at h
  calc (#𝒜 : ℝ) ≤ ∑ J ∈ 𝒥, (#({A ∈ powersetCard k univ | C.boundary J ⊆ A} :
        Finset (Finset R)) : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ J ∈ 𝒥, (n.choose k * q ^ #J : ℝ) := sum_le_sum hterm
    _ = ∑ j ∈ range (m + 1), ∑ J ∈ 𝒥 with #J = j, (n.choose k * q ^ #J : ℝ) :=
        (sum_fiberwise_of_maps_to
          (fun J _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ J))) _).symm
    _ = ∑ j ∈ range (m + 1), (#({J ∈ 𝒥 | #J = j} : Finset (Finset L)) : ℝ) *
          (n.choose k * q ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range m, (m * (4 * κ) ^ i : ℝ) * (n.choose k * q ^ (i + 1)) := by
        rw [sum_range_succ', h0, card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hfib i) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
    _ = m * q * n.choose k * ∑ i ∈ range m, (4 * κ * q) ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ m * q * n.choose k * (1 / (1 - 4 * κ * q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = m * q / (1 - 4 * κ * q) * n.choose k := by ring

end Union

/-! ### Theorem 5.4 -/

variable [Field 𝕜] [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype R]
  [DecidableEq R] (o : AdmissibleOrder V)

/-- **Theorem 5.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (rank from boundary
expansion). Let the graph be an `(s, c)`-boundary expander with `m` left and `n` right vertices.
Let every right cluster have at least `D` variables, and let every monomial with at most one
variable from each cluster be standard modulo the background. Let `κ` bound the degrees of the
left graph, let `1 ≤ k ≤ min(K, n)` and `p = k / n`, and suppose `4 κ p ^ c < 1`. Then the
expansion operator, defined up to degree `K`, has rank at least
`(1 - m p ^ c / (1 - 4 κ p ^ c)) C(n, k) D ^ k` on the functions of degree at most `k`. -/
theorem le_finrank_range_expansionOperator {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {K k D κ : ℕ} (hD : ∀ v, D ≤ #(C.vars v))
    (hstd : ∀ S : Finset V, Set.InjOn C.cluster S → IsStandard o (Ideal.span C.background) S)
    (hκ : ∀ u, C.leftGraph.degree u ≤ κ) (hk : 1 ≤ k) (hkK : k ≤ K) (hkn : k ≤ Fintype.card R)
    (hp : 4 * κ * ((k : ℝ) / Fintype.card R) ^ c < 1) :
    (1 - Fintype.card L * ((k : ℝ) / Fintype.card R) ^ c /
        (1 - 4 * κ * ((k : ℝ) / Fintype.card R) ^ c)) * (Fintype.card R).choose k * D ^ k ≤
      finrank 𝕜 (LinearMap.range
        (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
  classical
  let 𝒦 : Finset (Finset R) := powersetCard k univ
  have hsplit : #(𝒦.filter (C.IsBoundaryAvoiding s)) + #(𝒦.filter (¬C.IsBoundaryAvoiding s ·)) =
      (Fintype.card R).choose k := by
    rw [card_filter_add_card_filter_not, card_powersetCard, card_univ]
  have hbad := C.card_le_of_forall_not_isBoundaryAvoiding hexp hκ hk hkn hp
    (𝒜 := 𝒦.filter (¬C.IsBoundaryAvoiding s ·)) fun A hA =>
      ⟨(mem_powersetCard.1 (mem_filter.1 hA).1).2, (mem_filter.1 hA).2⟩
  have hgood : ((#(𝒦.filter (C.IsBoundaryAvoiding s)) * D ^ k : ℕ) : ℝ) ≤ finrank 𝕜 (LinearMap.range
      (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
    exact_mod_cast C.card_mul_pow_le_finrank o hkK hD hstd fun A hA =>
      ⟨(mem_powersetCard.1 (mem_filter.1 hA).1).2, (mem_filter.1 hA).2⟩
  have hsplit' : (#(𝒦.filter (C.IsBoundaryAvoiding s)) : ℝ) +
      #(𝒦.filter (¬C.IsBoundaryAvoiding s ·)) = (Fintype.card R).choose k := by
    exact_mod_cast hsplit
  push_cast at hgood
  refine le_trans ?_ hgood
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith

/-! ### Non-vacuity witness: a single clause -/

section RankWitness

/-- The clause `¬x₀ ∨ ¬x₁` as the monomial `x₀ x₁`, with each variable its own right cluster and
the one left vertex adjacent to both. -/
private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  cluster := id
  nbrs _ := univ

private theorem clause_boundary_zero : clause.boundary {0} = univ := by
  ext v
  simp only [boundary, Cslib.Bipartite.mem_uniqueNeighbors_iff,
    adj_iff, mem_singleton, mem_univ, iff_true]
  exact ⟨0, rfl, mem_univ v, fun w' hw' _ => hw'⟩

private theorem clause_expander : clause.IsBoundaryExpander 3 2 := by
  intro J _
  rcases (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0}) J with rfl | rfl
  · simp
  · rw [clause_boundary_zero]
    norm_num

/-- The left graph of one clause has maximum degree at most `2 (1 - 1) = 0`. -/
private theorem clause_degree_le (u : Fin 1) : clause.leftGraph.degree u ≤ 0 :=
  (clause.degree_leftGraph_le (ΔL := 2) (ΔR := 1) (fun _ => by simp [clause])
    (fun _ => (card_le_univ _).trans (by simp)) u).trans (by norm_num)

/-- The cluster of `x₀` is `3`-boundary-avoiding: the clause has both clusters on its boundary. -/
example : clause.IsBoundaryAvoiding 3 {0} := by
  intro J hJ _ hsub
  rcases (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0}) J with rfl | rfl
  · exact not_nonempty_empty hJ
  · rw [clause_boundary_zero] at hsub
    exact absurd (hsub (mem_univ 1)) (by decide)

/-- **Theorem 5.4** with `k = 1`, `D = 1`, `κ = 0`, `m = 1`, `n = 2`, `c = 2`: the rank on the
functions of degree at most `1` is at least `(1 - (1 / 2) ^ 2) C(2, 1) = 3 / 2`, so at least `2`. -/
example : 1 < finrank ℚ (LinearMap.range
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2 ∘ₗ
      Submodule.inclusion (lowDegree_mono (show 1 ≤ 2 by norm_num)))) := by
  have h := clause.le_finrank_range_expansionOperator (AdmissibleOrder.graded (Fin 2))
    clause_expander (K := 2) (k := 1) (D := 1) (κ := 0)
    (fun v => card_pos.2 ⟨v, mem_vars.2 rfl⟩)
    (fun S _ => by
      -- modulo the zero ideal every monomial is standard
      simp only [clause, Ideal.span_empty]
      intro g hg hlead
      rw [Ideal.mem_bot] at hg
      subst hg
      exact hlead.1 (by simp))
    clause_degree_le le_rfl (by norm_num) (by simp) (by simp)
  have h' : (1 : ℝ) < finrank ℚ (LinearMap.range
      (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2 ∘ₗ
        Submodule.inclusion (lowDegree_mono (show 1 ≤ 2 by norm_num)))) := by
    refine lt_of_lt_of_le ?_ h
    norm_num [Real.rpow_two]
  exact_mod_cast h'

end RankWitness

end Cslib.Logic.PL.PC.ClusteredAxioms
