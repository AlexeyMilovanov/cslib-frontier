/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Perturbation
public import CslibFrontier.Foundations.Geometry.Polyhedra.RationalHPolytope
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Stability of chain lower bounds and rationalization to H-polytopes

Transfers a lower bound on the length of low-dimensional active-row chains across small
perturbations of an inequality system, producing a regular `Cslib.Polyhedra.RationalHPolytope`
with an explicit `Objective` inheriting the face-graph distance lower bound:

* `Cslib.Polyhedra.InequalitySystem.Chain`, `Cslib.Polyhedra.InequalitySystem.Cost`,
  `Cslib.Polyhedra.InequalitySystem.lowDim`: chains of points stepping across allowed active row
  sets, objective-separation lower bounds, and direction-dimension bounds.
* `Cslib.Polyhedra.Hirsch.rationalize`: perturbs any compact strictly feasible system with a
  low-dimensional chain cost lower bound into a regular `RationalHPolytope` whose face-graph
  distance obeys the same lower bound on objective-separated vertex pairs.

## Main definitions

* `Cslib.Polyhedra.InequalitySystem.Chain`: chain of body points sharing allowed active row sets.
* `Cslib.Polyhedra.InequalitySystem.Cost`: minimum chain length to span a given objective gap.
* `Cslib.Polyhedra.InequalitySystem.lowDim`: row sets whose direction space has dimension at most
  `moves`.

## Main results

* `Cslib.Polyhedra.Hirsch.rationalize`: rational regularization preserving objective-gap distance
  lower bounds.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Stability` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal perturbation helpers (`manyRows`, `cost_card`, `closed_active`, `closed_chain`,
`stable_cost`, `regularize`, `distance_of_cost`) are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module Filter
open scoped Topology

namespace Cslib.Polyhedra

variable {Space Row : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [Finite Row]

/-- A chain of `len + 1` points in `sys.body` such that each consecutive pair shares an active row
set satisfying `allowed`. -/
def InequalitySystem.Chain (sys : InequalitySystem Space Row) (allowed : Set Row → Prop)
    {len : ℕ} (pts : Fin (len + 1) → Space) : Prop :=
  (∀ idx, pts idx ∈ sys.body) ∧ ∀ idx : Fin len, ∃ rows, allowed rows ∧
    rows ⊆ sys.active (pts idx.castSucc) ∧ rows ⊆ sys.active (pts idx.succ)

/-- Every `allowed`-chain spanning an `obj`-difference of at least `sep` has length at least
`cost`. -/
def InequalitySystem.Cost (sys : InequalitySystem Space Row) (allowed : Set Row → Prop)
    (obj : Space →ₗ[ℝ] ℝ) (sep : ℝ) (cost : ℕ) : Prop :=
  ∀ len (pts : Fin (len + 1) → Space), sys.Chain allowed pts →
    sep ≤ |obj (pts 0) - obj (pts (Fin.last len))| → cost ≤ len

/-- Row sets whose tangent directions have dimension at most `moves`. -/
def InequalitySystem.lowDim (sys : InequalitySystem Space Row) (moves : ℕ) (rows : Set Row) :
    Prop :=
  finrank ℝ (sys.directions rows) ≤ moves

namespace Hirsch

private def manyRows (Space : Type*) [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (moves : ℕ) (rows : Set Row) : Prop :=
  finrank ℝ Space ≤ rows.ncard + moves

private theorem cost_card {sys : InequalitySystem Space Row} (reg : sys.IsRegular)
    {moves : ℕ} {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost : ℕ}
    (hc : sys.Cost (sys.lowDim moves) obj sep cost) :
    sys.Cost (manyRows Space moves) obj sep cost := by
  intro len pts ⟨hp, ha⟩
  refine hc len pts ⟨hp, fun idx => ?_⟩
  obtain ⟨rows, hn, hl, hr⟩ := ha idx
  have hh := reg.rank (hp _) hl
  refine ⟨rows, ?_, hl, hr⟩
  unfold manyRows at hn
  unfold InequalitySystem.lowDim
  omega

omit [FiniteDimensional ℝ Space] [Finite Row] in
private theorem closed_active {Param : Type*} [TopologicalSpace Param]
    {get : Param → Data Space Row} {point : Param → Space}
    (hg : Continuous get) (hp : Continuous point) (rows : Set Row) :
    IsClosed {param | rows ⊆ (get param).sys.active (point param)} := by
  change IsClosed {param | ∀ row ∈ rows, (get param).1 row (point param) = (get param).2 row}
  simp only [ofPred_forall]
  exact isClosed_iInter fun row => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

omit [FiniteDimensional ℝ Space] in
private theorem closed_chain (allowed : Set Row → Prop) (len : ℕ) :
    IsClosed {pair : Data Space Row × (Fin (len + 1) → Space) |
      pair.1.sys.Chain allowed pair.2} := by
  simp only [InequalitySystem.Chain, ofPred_and, ofPred_forall, ofPred_exists]
  refine (isClosed_iInter fun idx => Data.closed_body continuous_fst (by fun_prop)).inter ?_
  refine isClosed_iInter fun idx => isClosed_iUnion_of_finite fun rows => ?_
  exact isClosed_const.inter ((closed_active continuous_fst (by fun_prop) rows).inter
    (closed_active continuous_fst (by fun_prop) rows))

private theorem stable_cost {data : Data Space Row} {allowed : Set Row → Prop} {cost : ℕ}
    {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {first : Space}
    (compact : IsCompact data.sys.body) (hp : data.Strict first)
    (hc : data.sys.Cost allowed obj sep cost) :
    ∀ᶠ other in 𝓝 data, IsCompact other.sys.body ∧ other.sys.Cost allowed obj sep cost := by
  obtain ⟨box, hb, hev⟩ := Data.uniform_compact compact hp
  have hshort : ∀ᶠ other in 𝓝 data, ∀ len : Fin cost,
      ∀ pts ∈ univ.pi (fun _ : Fin (len.val + 1) => box),
        ¬(other.sys.Chain allowed pts ∧
          sep ≤ |obj (pts 0) - obj (pts (Fin.last len.val))|) := by
    apply eventually_all.mpr
    intro len
    apply (isCompact_univ_pi fun _ => hb).eventually_forall_of_forall_eventually
    intro pts _
    have hcont := obj.continuous_of_finiteDimensional
    have hcl : IsClosed {pair : Data Space Row × (Fin (len.val + 1) → Space) |
        sep ≤ |obj (pair.2 0) - obj (pair.2 (Fin.last len.val))|} :=
      isClosed_le continuous_const (by fun_prop)
    apply ((closed_chain allowed len.val).inter hcl).isOpen_compl.mem_nhds
    exact fun hh => len.isLt.not_ge (hc len pts hh.1 hh.2)
  filter_upwards [hev, hshort] with other ho hs
  refine ⟨hb.of_isClosed_subset other.sys.isClosed_body ho, ?_⟩
  intro len pts hh hsep
  by_contra! hn
  exact hs ⟨len, hn⟩ pts (fun idx _ => ho (hh.1 idx)) ⟨hh, hsep⟩

private theorem regularize {data : Data Space Row} {cost moves : ℕ} {obj : Space →ₗ[ℝ] ℝ}
    {sep : ℝ} {first last : Space} (compact : IsCompact data.sys.body) (hf : data.Strict first)
    (hl : data.Strict last) (hc : data.sys.Cost (data.sys.lowDim moves) obj sep cost) :
    ∃ other : Data Space Row, IsCompact other.sys.body ∧ other.Strict first ∧ other.Strict last ∧
      other.sys.Cost (manyRows Space moves) obj sep cost := by
  have he := (stable_cost compact hf hc).and (hf.eventually.and hl.eventually)
  have ht : Tendsto (fun rhs => (data.1, rhs)) (𝓝 data.2) (𝓝 data) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨rhs, ⟨⟨hb, hh⟩, hfirst, hlast⟩, hreg, _⟩ :=
    mem_closure_iff_nhds.mp (Data.dense_regular_rhs data.1 data.2) _ (ht.eventually he)
  exact ⟨(data.1, rhs), hb, hfirst, hlast, cost_card hreg hh⟩

private theorem distance_of_cost (poly : RationalHPolytope) (reg : poly.sys.IsRegular)
    {obj : poly.Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost moves : ℕ} (hm : 1 ≤ moves)
    (hc : poly.sys.Cost (manyRows poly.Space moves) obj sep cost)
    (first last : poly.V) (hs : sep ≤ |obj first.val - obj last.val|) :
    cost ≤ poly.dist moves first last := by
  obtain ⟨walk, he⟩ := (poly.connected reg hm first last).exists_walk_length_eq_dist
  change cost ≤ (faceGraph poly.body moves).dist first last
  rw [← he]
  let pts := fun idx : Fin (walk.length + 1) => (walk.getVert idx.val).val
  refine hc walk.length pts ⟨fun idx => (walk.getVert idx.val).property.1, fun idx => ?_⟩ ?_
  · have ha := ((poly.adj_iff reg).mp (walk.adj_getVert_succ idx.isLt)).2
    exact ⟨_, ha, inter_subset_left, inter_subset_right⟩
  · simpa [pts] using hs

-- mono-type: RationalHPolytope fixes Space, Coord, Row in Type
/-- Perturb a compact, strictly feasible inequality system with a low-dimensional chain lower bound
into a regular `RationalHPolytope` and `Objective` inheriting the face-graph distance lower bound
for every pair of vertices with normalized objective gap at least `sep`. -/
theorem rationalize {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [FiniteDimensional ℝ Space] [Fintype Row]
    {data : Data Space Row} {obj : Space →ₗ[ℝ] ℝ} {sep : ℝ} {cost moves : ℕ}
    {first last : Space} (compact : IsCompact data.sys.body)
    (hf : data.Strict first) (hl : data.Strict last) (hgap : 1 ≤ obj last - obj first)
    (hm : 1 ≤ moves) (hc : data.sys.Cost (data.sys.lowDim moves) obj sep cost) :
    ∃ poly : RationalHPolytope, ∃ objective : poly.Objective, poly.sys.IsRegular ∧
      poly.dimension = finrank ℝ Space ∧ poly.facetCount ≤ Fintype.card Row ∧
      ∀ src dst, sep ≤ objective.gap src dst → cost ≤ poly.dist moves src dst := by
  let basis := Module.finBasis ℝ Space
  obtain ⟨realData, hb, hfirst, hlast, hcost⟩ := regularize compact hf hl hc
  obtain ⟨rat, ⟨⟨hcompact, hc'⟩, hf', hl'⟩, reg, hn, hr⟩ := Data.exists_rational_regular basis
    ((stable_cost hb hfirst hcost).and (hfirst.eventually.and hlast.eventually))
  let poly : RationalHPolytope := {
    Space := Space, Coord := Fin (finrank ℝ Space), Row := Row, basis := basis, sys := rat.sys,
    rationalNormal := hn, rationalRhs := hr, compact := hcompact, nonempty := ⟨first, hf'.mem⟩ }
  obtain ⟨high, hu⟩ := exists_vertex_forall_le hcompact poly.nonempty obj
  obtain ⟨low, hd⟩ := exists_vertex_forall_le hcompact poly.nonempty (-obj)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hd
  have hw : 1 ≤ obj high.val - obj low.val := by linarith [hu _ hl'.mem, hd _ hf'.mem]
  let objective : poly.Objective :=
    ⟨obj, low, high, fun pt hp => ⟨hd pt hp, hu pt hp⟩, by
      change obj low.val < obj high.val
      linarith⟩
  refine ⟨poly, objective, reg, reg.dim_body poly.nonempty, ?_, ?_⟩
  · change (facets rat.sys.body).ncard ≤ _
    rw [reg.ncard_facets]
    simpa using ncard_le_ncard (subset_univ rat.sys.used)
  · intro src dst hsep
    apply distance_of_cost poly reg hm hc' src dst
    exact hsep.trans (div_le_self (abs_nonneg _) hw)

end Hirsch
end Cslib.Polyhedra
