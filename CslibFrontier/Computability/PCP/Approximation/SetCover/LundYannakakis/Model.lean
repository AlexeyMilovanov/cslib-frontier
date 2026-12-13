/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import CslibFrontier.Computability.PCP.Approximation.SetCover.PartitionGadget
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Combinatorial bipartite Set Cover model for Lund–Yannakakis / Feige reductions

Shared combinatorial core underlying both the weighted and unweighted Lund–Yannakakis / Feige
reductions ([LundYannakakis1994]; [Feige1998]) from encoded Label Cover (`Graph (β → γ)`) to Set
Cover:

1. **Label extraction (`exists_labelling_of_list_sets`)**: given candidate label sets
   `L u : Finset β`, `R v : Finset γ` with total degree-weighted size at most `ρ * (2 * m)` and a
   matching `(a, b) ∈ L u × R v` on every edge with `|L u| + |R v| ≤ t`, Markov's inequality and
   uniform random selection produce a deterministic labelling satisfying at least
   `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges.
2. **Vertex degrees & bipartite cover model (`SideInfo`, `BipartiteCoverModel`)**: uniform
   completeness (`BipartiteCoverModel.complete`), coverability (`BipartiteCoverModel.coverable`),
   and soundness (`BipartiteCoverModel.sound_of_isCover`) across arbitrary weighted and unweighted
   encodings of the duplicated bipartite incidence structure.

## Main definitions

* `Cslib.Complexity.SetCoverReduction.leftVertices`,
  `Cslib.Complexity.SetCoverReduction.rightVertices`,
  `Cslib.Complexity.SetCoverReduction.degL`, `Cslib.Complexity.SetCoverReduction.degR`:
  deduplicated endpoint lists and left/right degrees of a Label Cover graph.
* `Cslib.Complexity.SetCoverReduction.SideInfo`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel`: abstract single-side and bipartite
  cover representations shared by the weighted and unweighted reductions.

## Main results

* `Cslib.Complexity.exists_labelling_of_list_sets`: randomized label extraction from small
  candidate label sets.
* `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.coverable`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.complete`,
  `Cslib.Complexity.SetCoverReduction.BipartiteCoverModel.sound_of_isCover`: shared coverability,
  completeness, and soundness theorems for bipartite Set Cover reductions.

## References

* [C. Lund, M. Yannakakis, *On the hardness of approximating minimization
  problems*][LundYannakakis1994]
* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

/-! ### Core Label-Cover label extraction lemma -/

section LabelExtraction

private theorem card_pi_update_eq {U : Type*} [Fintype U] [DecidableEq U]
    {T : U → Type*} [∀ u, Fintype (T u)] [∀ u, DecidableEq (T u)] (u₀ : U) (y₀ : T u₀) :
    Fintype.card {f : ∀ u, T u // f u₀ = y₀} * Fintype.card (T u₀) =
      Fintype.card (∀ u, T u) := by
  classical
  let φ : {f : ∀ u, T u // f u₀ = y₀} × T u₀ ≃ ∀ u, T u :=
    { toFun := fun p => Function.update p.1.val u₀ p.2
      invFun := fun g => (⟨Function.update g u₀ y₀, Function.update_self ..⟩, g u₀)
      left_inv := fun ⟨⟨f, hf⟩, _⟩ => by simp [Function.update_idem, ← hf]
      right_inv := fun g => by simp [Function.update_idem] }
  rw [← Fintype.card_prod, Fintype.card_congr φ]

/-- **Core Lund–Yannakakis label-extraction lemma**: given candidate label sets `L u : Finset β`
and `R v : Finset γ` such that every edge `(u, v)` with `|L u| + |R v| ≤ t` has a matching pair
`(a, b) ∈ L u × R v` and `∑ e, (|L e.src| + |R e.dst|) ≤ ρ * (2 * m)`, some deterministic
labelling satisfies at least `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges of `g`. -/
theorem exists_labelling_of_list_sets {β γ : Type} [DecidableEq γ] [Nonempty β] [Nonempty γ]
    (g : Graph (β → γ)) (L : ℕ → Finset β) (R : ℕ → Finset γ) {t : ℕ} (ht : 0 < t)
    {ρ : ℝ} (hm : 0 < g.edges.length)
    (hmatch : ∀ i : Fin g.edges.length,
      (L (g.edges[i].src)).card + (R (g.edges[i].dst)).card ≤ t →
        ∃ a ∈ L (g.edges[i].src), ∃ b ∈ R (g.edges[i].dst), (g.edges[i].constraint) a = b)
    (hsum : ∑ i : Fin g.edges.length,
      (((L (g.edges[i].src)).card + (R (g.edges[i].dst)).card : ℕ) : ℝ) ≤
        ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  let m := g.edges.length
  let a₀ := Classical.arbitrary β
  let b₀ := Classical.arbitrary γ
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let goodPred (i : Fin m) := (L g.edges[i].src).card + (R g.edges[i].dst).card ≤ t
  let goodEdges := Finset.univ.filter goodPred
  let badEdges := Finset.univ.filter fun i => ¬goodPred i
  have hgood_card : (1 - 2 * ρ / t) * m ≤ goodEdges.card := by
    have hsplit_nat : goodEdges.card + badEdges.card = m :=
      (Finset.card_filter_add_card_filter_not goodPred).trans (by simp [m])
    have hbad_bound : (badEdges.card : ℝ) * t ≤ ρ * (2 * m) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun i hi => by
          exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le (Finset.mem_filter.1 hi).2)).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans hsum)
    have hdiv : (badEdges.card : ℝ) ≤ (2 * ρ / t) * m :=
      calc (badEdges.card : ℝ) ≤ ρ * (2 * m) / t := (le_div_iff₀ ht0).2 hbad_bound
        _ = (2 * ρ / t) * m := by ring
    cast_linarith
  let VL := (g.edges.map Edge.src).toFinset
  let VR := (g.edges.map Edge.dst).toFinset
  let L' (u : ℕ) : Finset β := if (L u).Nonempty then L u else {a₀}
  let R' (v : ℕ) : Finset γ := if (R v).Nonempty then R v else {b₀}
  let Choice := (∀ u : VL, L' u.val) × (∀ v : VR, R' v.val)
  have hne {α : Type} (s : Finset α) (x : α) : (if s.Nonempty then s else {x}).Nonempty :=
    (Classical.em s.Nonempty).elim (fun h => by simp [h]) (fun h => by simp [h])
  have : Nonempty Choice :=
    ⟨fun u => ⟨_, (hne _ a₀).choose_spec⟩, fun v => ⟨_, (hne _ b₀).choose_spec⟩⟩
  let σ_of (c : Choice) (x : ℕ) : β × γ :=
    (if hx : x ∈ VL then (c.1 ⟨x, hx⟩).val else a₀,
     if hy : x ∈ VR then (c.2 ⟨x, hy⟩).val else b₀)
  let sat (c : Choice) (i : Fin m) : Prop := (g.toGraph projectionEval).Satisfies (σ_of c) i
  let hitSet (i : Fin m) := Finset.univ.filter fun c : Choice => sat c i
  have hhit_edge : ∀ i ∈ goodEdges,
      (4 / (t : ℝ) ^ 2) * Fintype.card Choice ≤ (hitSet i).card := by
    intro i hi
    have hle := (Finset.mem_filter.1 hi).2
    obtain ⟨a_star, haL, b_star, hbR, heq⟩ := hmatch i hle
    have hLeq : L' g.edges[i.val].src = L g.edges[i.val].src := ite_eq_left ⟨a_star, haL⟩
    have hReq : R' g.edges[i.val].dst = R g.edges[i.val].dst := ite_eq_left ⟨b_star, hbR⟩
    have hu₀ : g.edges[i.val].src ∈ VL :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.getElem_mem i.isLt, rfl⟩)
    have hv₀ : g.edges[i.val].dst ∈ VR :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.getElem_mem i.isLt, rfl⟩)
    let hitPair := {fL : ∀ u : VL, L' u.val // fL ⟨_, hu₀⟩ = ⟨a_star, hLeq ▸ haL⟩} ×
      {fR : ∀ v : VR, R' v.val // fR ⟨_, hv₀⟩ = ⟨b_star, hReq ▸ hbR⟩}
    have hcard_mul : Fintype.card hitPair *
        ((L' g.edges[i.val].src).card * (R' g.edges[i.val].dst).card) = Fintype.card Choice := by
      simp only [hitPair, Choice, Fintype.card_prod]
      rw [← card_pi_update_eq ⟨_, hu₀⟩ _, ← card_pi_update_eq ⟨_, hv₀⟩ _,
        Fintype.card_coe, Fintype.card_coe]
      ring
    have hsub_hit : Fintype.card hitPair ≤ (hitSet i).card := by
      rw [← Fintype.card_coe (hitSet i)]
      refine Fintype.card_le_of_injective (fun p : hitPair => (⟨(p.1.val, p.2.val), ?_⟩ : hitSet i))
        fun _ _ h => Prod.ext (Subtype.ext (congrArg (fun x => x.val.1) h))
          (Subtype.ext (congrArg (fun x => x.val.2) h))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (g.toGraph projectionEval).Satisfies (σ_of (p.1.val, p.2.val)) i
      rw [satisfies_toGraph_projectionEval_iff, List.get_eq_getElem]
      simpa only [σ_of, hu₀, hv₀, ↓reduceDIte, Fin.getElem_fin,
        congrArg Subtype.val p.1.property, congrArg Subtype.val p.2.property] using heq
    have hnat : 4 * Fintype.card Choice ≤ (hitSet i).card * t ^ 2 := by
      rw [← hcard_mul, mul_left_comm]
      refine Nat.mul_le_mul hsub_hit ?_
      rw [hLeq, hReq, ← mul_assoc]
      exact (_root_.four_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left hle 2)
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos ht0)]
    exact_mod_cast hnat
  have hsum_sat : ∑ _c : Choice, (goodEdges.card : ℝ) * (4 / (t : ℝ) ^ 2) ≤
      ∑ c : Choice, ((Finset.univ.filter fun i : Fin m => sat c i).card : ℝ) := by
    calc ∑ _c : Choice, (goodEdges.card : ℝ) * (4 / (t : ℝ) ^ 2)
        = ∑ _i ∈ goodEdges, (4 / (t : ℝ) ^ 2) * Fintype.card Choice := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ i : Fin m, ((hitSet i).card : ℝ) :=
          (Finset.sum_le_sum hhit_edge).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast
          (by simpa only [hitSet, Finset.card_filter] using Finset.sum_comm :
            ∑ i : Fin m, (hitSet i).card = _)
  obtain ⟨c_star, -, hc_star⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_sat
  have hcompl : ((g.toGraph projectionEval).unsatEdges (σ_of c_star)).card +
      (Finset.univ.filter fun i : Fin m => sat c_star i).card = m :=
    (add_comm _ _).trans ((Finset.card_filter_add_card_filter_not _).trans (by simp [m]))
  have h1 := ConstraintGraph.unsatVal_le (g.toGraph projectionEval) (σ_of c_star)
  rw [ConstraintGraph.unsatFrac, Fintype.card_fin] at h1
  have h1' : (g.toGraph projectionEval).unsatVal * m ≤ _ := (le_div_iff₀ hm0).1 h1
  refine le_of_mul_le_mul_right ?_ hm0
  have h3 := mul_le_mul_of_nonneg_right hgood_card (by positivity : (0 : ℝ) ≤ 4 / (t : ℝ) ^ 2)
  cast_linarith

end LabelExtraction

/-! ### Shared bipartite incidence structure and cover model -/

namespace SetCoverReduction

section Combinatorial

variable {β γ : Type}

/-- Deduplicated list of left endpoints appearing in `g.edges`. -/
@[expose] def leftVertices (g : Graph (β → γ)) : List ℕ :=
  (g.edges.map Edge.src).eraseDupsBy fun a b => decide (a = b)

/-- Deduplicated list of right endpoints appearing in `g.edges`. -/
@[expose] def rightVertices (g : Graph (β → γ)) : List ℕ :=
  (g.edges.map Edge.dst).eraseDupsBy fun a b => decide (a = b)

/-- Left degree of vertex `u` in `g.edges`. -/
@[expose] def degL (g : Graph (β → γ)) (u : ℕ) : ℕ :=
  g.edges.countP fun d => decide (d.src = u)

/-- Right degree of vertex `v` in `g.edges`. -/
@[expose] def degR (g : Graph (β → γ)) (v : ℕ) : ℕ :=
  g.edges.countP fun d => decide (d.dst = v)

/-- Membership characterization for `leftVertices g`. -/
theorem mem_leftVertices {g : Graph (β → γ)} {u : ℕ} :
    u ∈ leftVertices g ↔ ∃ d ∈ g.edges, d.src = u := by
  simp only [leftVertices, List.mem_eraseDupsBy_eq, List.mem_map]

/-- Membership characterization for `rightVertices g`. -/
theorem mem_rightVertices {g : Graph (β → γ)} {v : ℕ} :
    v ∈ rightVertices g ↔ ∃ d ∈ g.edges, d.dst = v := by
  simp only [rightVertices, List.mem_eraseDupsBy_eq, List.mem_map]

private theorem deg_pos_of_mem {g : Graph (β → γ)} {proj : Edge (β → γ) → ℕ} {u : ℕ}
    (hu : ∃ d ∈ g.edges, proj d = u) :
    0 < g.edges.countP (fun d => decide (proj d = u)) :=
  let ⟨d, hd, hdu⟩ := hu
  List.countP_pos_iff.2 ⟨d, hd, decide_eq_true hdu⟩

/-- Every vertex in `leftVertices g` has positive left degree. -/
theorem degL_pos_of_mem {g : Graph (β → γ)} {u : ℕ} (hu : u ∈ leftVertices g) :
    0 < degL g u :=
  deg_pos_of_mem (mem_leftVertices.1 hu)

/-- Every vertex in `rightVertices g` has positive right degree. -/
theorem degR_pos_of_mem {g : Graph (β → γ)} {v : ℕ} (hv : v ∈ rightVertices g) :
    0 < degR g v :=
  deg_pos_of_mem (mem_rightVertices.1 hv)

private theorem sum_map_eq_sum_countP_mul {α : Type*} (l : List α) (proj : α → ℕ)
    (S : Finset ℕ) (hS : ∀ x ∈ l, proj x ∈ S) (f : ℕ → ℕ) :
    (l.map fun x => f (proj x)).sum =
      ∑ u ∈ S, l.countP (fun x => decide (proj x = u)) * f u := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, add_mul, Finset.sum_add_distrib,
      ih fun y hy => hS y (List.mem_cons_of_mem x hy)]
    have : ∑ u ∈ S, (if decide (proj x = u) = true then 1 else 0) * f u = f (proj x) := by
      simp [hS x List.mem_cons_self]
    omega

private theorem sum_over_edges_deg (g : Graph (β → γ)) (proj : Edge (β → γ) → ℕ)
    (V : Finset ℕ) (hV : ∀ d ∈ g.edges, proj d ∈ V) (f : ℕ → ℕ) :
    ∑ i : Fin g.edges.length, f (proj g.edges[i]) =
      ∑ u ∈ V, g.edges.countP (fun d => decide (proj d = u)) * f u := by
  rw [← sum_map_eq_sum_countP_mul g.edges proj V hV f,
    ← List.sum_ofFn (f := fun i : Fin g.edges.length => f (proj g.edges[i]))]
  congr 1
  ext1 i
  by_cases hi : i < g.edges.length <;> simp [hi]

private theorem sum_deg_eq_length (g : Graph (β → γ)) (proj : Edge (β → γ) → ℕ)
    (V : Finset ℕ) (hV : ∀ d ∈ g.edges, proj d ∈ V) :
    ∑ u ∈ V, g.edges.countP (fun d => decide (proj d = u)) = g.edges.length := by
  simpa using (sum_over_edges_deg g proj V hV (fun _ => 1)).symm

private theorem sum_cand_card_le_of_deg_bounds
    (g : Graph (β → γ)) (L : ℕ → Finset β) (R : ℕ → Finset γ) {totL totR tot : ℕ} {ρ : ℝ}
    (hsumL : ∑ u ∈ (leftVertices g).toFinset, degL g u * (L u).card ≤ totL)
    (hsumR : ∑ v ∈ (rightVertices g).toFinset, degR g v * (R v).card ≤ totR)
    (hpart : totL + totR = tot) (htot : (tot : ℝ) ≤ ρ * (2 * g.edges.length)) :
    ∑ i : Fin g.edges.length,
      (((L g.edges[i].src).card + (R g.edges[i].dst).card : ℕ) : ℝ) ≤
        ρ * (2 * g.edges.length) := by
  have hsum_nat : ∑ i : Fin g.edges.length, ((L g.edges[i].src).card + (R g.edges[i].dst).card) ≤
      tot := by
    have hL := sum_over_edges_deg g Edge.src (leftVertices g).toFinset
      (fun d hd => List.mem_toFinset.2 (mem_leftVertices.2 ⟨d, hd, rfl⟩)) (fun u => (L u).card)
    have hR := sum_over_edges_deg g Edge.dst (rightVertices g).toFinset
      (fun d hd => List.mem_toFinset.2 (mem_rightVertices.2 ⟨d, hd, rfl⟩)) (fun v => (R v).card)
    rw [Finset.sum_add_distrib, hL, hR]
    exact (Nat.add_le_add hsumL hsumR).trans hpart.le
  exact le_trans (by exact_mod_cast hsum_nat) htot

/-- Membership characterization for flat-maps filtering `g.edges` by an endpoint projection. -/
theorem mem_edgeFilter_flatMap (g : Graph (β → γ)) (fallback : γ)
    (proj : Edge (β → γ) → ℕ) (u : ℕ) (body : ℕ → Edge (β → γ) → List ℕ) (z : ℕ) :
    z ∈ ((List.range g.edges.length).flatMap fun e =>
        let d := g.edges.getD e ⟨0, 0, fun _ => fallback⟩
        if proj d = u then body e d else []) ↔
      ∃ (e : ℕ) (he : e < g.edges.length), proj (g.edges[e]'he) = u ∧
        z ∈ body e (g.edges[e]'he) := by
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨fun ⟨e, he, hz⟩ => ?_, fun ⟨e, he, h, hz⟩ => ⟨e, he, by
    rw [List.getD_eq_getElem _ _ he]
    simp [h, hz]⟩⟩
  rw [List.getD_eq_getElem _ _ he] at hz
  split_ifs at hz with h
  · exact ⟨e, he, h, hz⟩
  · cases hz

/-- Abstract single-side representation of vertices, copy counts, set weights, and indexed
candidate items for bipartite Set Cover reductions. -/
structure SideInfo (α : Type) where
  /-- Support set of vertices on this side. -/
  V : Finset ℕ
  /-- Vertex degree on this side. -/
  deg : ℕ → ℕ
  /-- Number of vertex copies per vertex (`1` in weighted, `deg` in unweighted). -/
  copies : ℕ → ℕ
  /-- Weight per set belonging to vertex `v` (`deg v` in weighted, `1` in unweighted). -/
  wt : ℕ → ℕ
  /-- Total number of candidate sets on this side. -/
  n : ℕ
  /-- Vertex index attached to candidate index `k : Fin n`. -/
  vertex : Fin n → ℕ
  /-- Copy index attached to candidate index `k : Fin n`. -/
  copy : Fin n → ℕ
  /-- Label attached to candidate index `k : Fin n`. -/
  label : Fin n → α
  /-- Every candidate item belongs to a vertex in `V` with valid copy index. -/
  item_mem : ∀ k : Fin n, vertex k ∈ V ∧ copy k < copies (vertex k)
  /-- Every vertex in `V` has at least one copy. -/
  copies_pos : ∀ v ∈ V, 0 < copies v
  /-- Copies times weight equals vertex degree. -/
  copies_mul_wt : ∀ v ∈ V, copies v * wt v = deg v

/-- Predicate asserting that every `(vertex, copy, label)` triple appears in `S`. -/
@[expose] def SideInfo.HasAll {α : Type} (S : SideInfo α) : Prop :=
  ∀ v ∈ S.V, ∀ r < S.copies v, ∀ a : α,
    ∃ k : Fin S.n, S.vertex k = v ∧ S.copy k = r ∧ S.label k = a

private theorem SideInfo.chooseCover {α : Type} (S : SideInfo α) (hAll : S.HasAll) (lab : ℕ → α) :
    ∃ C : Finset (Fin S.n),
      (∀ v ∈ S.V, ∀ r < S.copies v,
        ∃ k ∈ C, S.vertex k = v ∧ S.copy k = r ∧ S.label k = lab v) ∧
      ∑ k ∈ C, S.wt (S.vertex k) = ∑ v ∈ S.V, S.deg v := by
  classical
  let pick (p : Σ v : ↥S.V, Fin (S.copies v.val)) : Fin S.n :=
    (hAll p.1.val p.1.property p.2.val p.2.isLt (lab p.1.val)).choose
  have hspec (p : Σ v : ↥S.V, Fin (S.copies v.val)) :
      S.vertex (pick p) = p.1.val ∧ S.copy (pick p) = p.2.val ∧ S.label (pick p) = lab p.1.val :=
    (hAll p.1.val p.1.property p.2.val p.2.isLt (lab p.1.val)).choose_spec
  have hinj : Function.Injective pick := by
    rintro ⟨⟨v₁, hv₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨r₂, hr₂⟩⟩ h
    obtain ⟨hv₁', hr₁', -⟩ := hspec ⟨⟨v₁, hv₁⟩, ⟨r₁, hr₁⟩⟩
    obtain ⟨hv₂', hr₂', -⟩ := hspec ⟨⟨v₂, hv₂⟩, ⟨r₂, hr₂⟩⟩
    have hv : v₁ = v₂ := hv₁'.symm.trans ((congrArg S.vertex h).trans hv₂')
    have hr : r₁ = r₂ := hr₁'.symm.trans ((congrArg S.copy h).trans hr₂')
    subst hv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
  refine ⟨Finset.univ.image pick, fun v hv r hr =>
    ⟨pick ⟨⟨v, hv⟩, ⟨r, hr⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hspec _⟩, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (Finset.sum_coe_sort S.V S.deg)
  simp only [(hspec _).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact S.copies_mul_wt v.val v.property

private theorem SideInfo.exists_candOfCover {α : Type} (S : SideInfo α) (Sub : Finset (Fin S.n)) :
    ∃ (cand : ℕ → Finset α) (rStar : ℕ → ℕ),
      (∀ v ∈ S.V, rStar v < S.copies v) ∧
      (∀ k ∈ Sub, ∀ v r, S.vertex k = v → S.copy k = r → r = rStar v → S.label k ∈ cand v) ∧
      ∑ v ∈ S.V, S.deg v * (cand v).card ≤ ∑ k ∈ Sub, S.wt (S.vertex k) := by
  classical
  let rep (v r : ℕ) : Finset α :=
    (Sub.filter fun k => S.vertex k = v ∧ S.copy k = r).image S.label
  have hmin (v : ℕ) (hv : v ∈ S.V) := Finset.exists_min_image (Finset.range (S.copies v))
    (fun r => (rep v r).card) ⟨0, Finset.mem_range.2 (S.copies_pos v hv)⟩
  let rStar (v : ℕ) : ℕ := if hv : v ∈ S.V then (hmin v hv).choose else 0
  let cand (v : ℕ) : Finset α := rep v (rStar v)
  refine ⟨cand, rStar,
    fun v hv => by simpa only [rStar, hv, ↓reduceDIte] using
      Finset.mem_range.1 (hmin v hv).choose_spec.1,
    fun k hk v _ hv hr heq => by
      subst heq
      exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨hk, hv, hr⟩, rfl⟩,
    ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Sub) (t := S.V) (fun k _ => (S.item_mem k).1)]
  refine Finset.sum_le_sum fun v hv => ?_
  calc S.deg v * (cand v).card
      = S.wt v * (S.copies v * (cand v).card) := by
        rw [← S.copies_mul_wt v hv]
        ring
    _ = S.wt v * ∑ _r ∈ Finset.range (S.copies v), (cand v).card := by simp
    _ ≤ S.wt v * ∑ r ∈ Finset.range (S.copies v), (rep v r).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r hr => by
          simpa only [cand, rStar, hv, ↓reduceDIte] using (hmin v hv).choose_spec.2 r hr)
    _ ≤ S.wt v * ∑ r ∈ Finset.range (S.copies v),
          ((Sub.filter fun k => S.vertex k = v).filter fun k => S.copy k = r).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r _ =>
          Finset.card_image_le.trans_eq (congrArg Finset.card (by
            ext k
            simp [Finset.mem_filter, and_assoc])))
    _ = S.wt v * (Sub.filter fun k => S.vertex k = v).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.2]
        intro k hk
        exact Finset.mem_range.2 ((Finset.mem_filter.1 hk).2 ▸ (S.item_mem k).2)
    _ = ∑ k ∈ Sub.filter (fun k => S.vertex k = v), S.wt (S.vertex k) := by
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [mul_one, (Finset.mem_filter.1 hk).2]

/-- Abstract bipartite Set Cover model capturing both the weighted and unweighted Lund–Yannakakis /
Feige reductions over Label Cover graph `g` and partition gadget `G`. -/
structure BipartiteCoverModel {β γ : Type} (g : Graph (β → γ)) (G : PartitionGadget γ) where
  /-- Ground universe list of the set system. -/
  ground : List ℕ
  /-- Total number of candidate sets (`left.n + right.n`). -/
  numSets : ℕ
  /-- Membership predicate `mem z i` (`z` belongs to candidate set `i`). -/
  mem : ℕ → Fin numSets → Prop
  /-- Weight assigned to candidate set `i`. -/
  weight : Fin numSets → ℕ
  /-- Left-side candidate-set descriptor. -/
  left : SideInfo β
  /-- Right-side candidate-set descriptor. -/
  right : SideInfo γ
  /-- Left vertex set matches `leftVertices g`. -/
  hVL : left.V = (leftVertices g).toFinset
  /-- Right vertex set matches `rightVertices g`. -/
  hVR : right.V = (rightVertices g).toFinset
  /-- Left degrees match `degL g`. -/
  hdegL : left.deg = degL g
  /-- Right degrees match `degR g`. -/
  hdegR : right.deg = degR g
  /-- Total number of sets equals `left.n + right.n`. -/
  numSets_eq : numSets = left.n + right.n
  /-- Left candidate set weights match `left.wt`. -/
  weight_left : ∀ k : Fin left.n,
    weight ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩ =
      left.wt (left.vertex k)
  /-- Right candidate set weights match `right.wt`. -/
  weight_right : ∀ k : Fin right.n,
    weight ⟨left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩ =
      right.wt (right.vertex k)
  /-- Every ground element arises from some `(edge, gadget element, copy pair)` covered by matching
  left/right sets. -/
  ground_elim : ∀ z ∈ ground,
    ∃ e : Fin g.edges.length, ∃ x < G.size,
      ∃ r₁ < left.copies g.edges[e].src, ∃ r₂ < right.copies g.edges[e].dst,
        (∀ k : Fin left.n, left.vertex k = g.edges[e].src → left.copy k = r₁ →
          G.mem x (g.edges[e].constraint (left.label k)) = false →
          mem z ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩) ∧
        (∀ k : Fin right.n, right.vertex k = g.edges[e].dst → right.copy k = r₂ →
          G.mem x (right.label k) = true →
          mem z ⟨left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩)
  /-- Every `(edge, gadget element, copy pair)` is realized by a ground element only covered by
  consistent left/right labels. -/
  ground_intro : ∀ (e : Fin g.edges.length) (x : ℕ), x < G.size →
    ∀ r₁ < left.copies g.edges[e].src, ∀ r₂ < right.copies g.edges[e].dst,
      ∃ z ∈ ground,
        (∀ k : Fin left.n,
          mem z ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) numSets_eq.symm⟩ →
          left.vertex k = g.edges[e].src ∧ left.copy k = r₁ ∧
          G.mem x (g.edges[e].constraint (left.label k)) = false) ∧
        (∀ k : Fin right.n,
          mem z ⟨left.n + k.val,
            Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) numSets_eq.symm⟩ →
          right.vertex k = g.edges[e].dst ∧ right.copy k = r₂ ∧
          G.mem x (right.label k) = true)

private def BipartiteCoverModel.idxL {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.left.n) : Fin M.numSets :=
  ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right _ k.isLt) M.numSets_eq.symm⟩

private def BipartiteCoverModel.idxR {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.right.n) : Fin M.numSets :=
  ⟨M.left.n + k.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt _) M.numSets_eq.symm⟩

private def BipartiteCoverModel.idxEquiv {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) : Fin M.left.n ⊕ Fin M.right.n ≃ Fin M.numSets :=
  finSumFinEquiv.trans (finCongr M.numSets_eq.symm)

private theorem BipartiteCoverModel.idxEquiv_inl {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.left.n) :
    M.idxEquiv (Sum.inl k) = M.idxL k :=
  Fin.ext rfl

private theorem BipartiteCoverModel.idxEquiv_inr {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (k : Fin M.right.n) :
    M.idxEquiv (Sum.inr k) = M.idxR k :=
  Fin.ext rfl

private theorem BipartiteCoverModel.src_mem_leftV {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (e : Fin g.edges.length) : g.edges[e].src ∈ M.left.V :=
  M.hVL ▸ List.mem_toFinset.2 (mem_leftVertices.2 ⟨g.edges[e], List.getElem_mem e.isLt, rfl⟩)

private theorem BipartiteCoverModel.dst_mem_rightV {g : Graph (β → γ)} {G : PartitionGadget γ}
    (M : BipartiteCoverModel g G) (e : Fin g.edges.length) : g.edges[e].dst ∈ M.right.V :=
  M.hVR ▸ List.mem_toFinset.2 (mem_rightVertices.2 ⟨g.edges[e], List.getElem_mem e.isLt, rfl⟩)

/-- Coverability of any complete bipartite Set Cover model when `β` is nonempty. -/
theorem BipartiteCoverModel.coverable [Nonempty β]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    (hL : M.left.HasAll) (hR : M.right.HasAll) :
    ∃ C : Finset (Fin M.numSets), ∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i := by
  refine ⟨Finset.univ, fun z hz => ?_⟩
  obtain ⟨e, x, _, r₁, hr₁, r₂, hr₂, hcovL, hcovR⟩ := M.ground_elim z hz
  let a₀ : β := Classical.arbitrary β
  let b := g.edges[e].constraint a₀
  cases hbit : G.mem x b
  · obtain ⟨k, hk1, hk2, hk3⟩ := hL _ (M.src_mem_leftV e) r₁ hr₁ a₀
    exact ⟨M.idxL k, Finset.mem_univ _, hcovL k hk1 hk2 (hk3.symm ▸ hbit)⟩
  · obtain ⟨k, hk1, hk2, hk3⟩ := hR _ (M.dst_mem_rightV e) r₂ hr₂ b
    exact ⟨M.idxR k, Finset.mem_univ _, hcovR k hk1 hk2 (hk3.symm ▸ hbit)⟩

/-- Completeness of a bipartite Set Cover model: a satisfiable Label Cover instance admits a
cover of total weight at most `2 * g.edges.length`. -/
theorem BipartiteCoverModel.complete [DecidableEq γ]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    (hL : M.left.HasAll) (hR : M.right.HasAll)
    (hsat : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal) :
    ∃ C : Finset (Fin M.numSets),
      (∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i) ∧ ∑ i ∈ C, M.weight i ≤ 2 * g.edges.length := by
  classical
  have hSat : (g.toGraph projectionEval).Satisfiable :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).1
      (le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _))
  obtain ⟨ℓ, r, hsat_edge⟩ := (satisfiable_toGraph_projectionEval_iff g).1 hSat
  obtain ⟨CL, hCL_cov, hCL_wt⟩ := M.left.chooseCover hL ℓ
  obtain ⟨CR, hCR_cov, hCR_wt⟩ := M.right.chooseCover hR r
  refine ⟨CL.image M.idxL ∪ CR.image M.idxR, fun z hz => ?_, ?_⟩
  · obtain ⟨e, x, _, r₁, hr₁, r₂, hr₂, hcovL, hcovR⟩ := M.ground_elim z hz
    have hcon := hsat_edge g.edges[e] (List.getElem_mem e.isLt)
    cases hbit : G.mem x (g.edges[e].constraint (ℓ g.edges[e].src))
    · obtain ⟨k, hkCL, hk1, hk2, hk3⟩ := hCL_cov _ (M.src_mem_leftV e) r₁ hr₁
      exact ⟨M.idxL k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkCL),
        hcovL k hk1 hk2 (hk3.symm ▸ hbit)⟩
    · obtain ⟨k, hkCR, hk1, hk2, hk3⟩ := hCR_cov _ (M.dst_mem_rightV e) r₂ hr₂
      exact ⟨M.idxR k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkCR),
        hcovR k hk1 hk2 (hk3.symm ▸ hcon ▸ hbit)⟩
  · have hside {α : Type} (S : SideInfo α) (C : Finset (Fin S.n))
        (idx : Fin S.n → Fin M.numSets) (hinj : Function.Injective idx)
        (hwt : ∀ k, M.weight (idx k) = S.wt (S.vertex k))
        (hCwt : ∑ k ∈ C, S.wt (S.vertex k) = ∑ v ∈ S.V, S.deg v)
        (proj : Edge (β → γ) → ℕ)
        (hdeg : ∀ v, S.deg v = g.edges.countP fun d => decide (proj d = v))
        (hV : ∀ d ∈ g.edges, proj d ∈ S.V) :
        ∑ i ∈ C.image idx, M.weight i = g.edges.length := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      exact (Finset.sum_congr rfl fun k _ => hwt k).trans <| hCwt.trans <| by
        simp only [hdeg]
        exact sum_deg_eq_length g proj S.V hV
    have hwtL := hside M.left CL M.idxL
      (fun _ _ hk => Sum.inl_injective
        (M.idxEquiv.injective (by simpa only [M.idxEquiv_inl] using hk)))
      M.weight_left hCL_wt Edge.src (fun _ => congrFun M.hdegL _) fun d hd =>
        M.hVL ▸ List.mem_toFinset.2 (mem_leftVertices.2 ⟨d, hd, rfl⟩)
    have hwtR := hside M.right CR M.idxR
      (fun _ _ hk => Sum.inr_injective
        (M.idxEquiv.injective (by simpa only [M.idxEquiv_inr] using hk)))
      M.weight_right hCR_wt Edge.dst (fun _ => congrFun M.hdegR _) fun d hd =>
        M.hVR ▸ List.mem_toFinset.2 (mem_rightVertices.2 ⟨d, hd, rfl⟩)
    have := Finset.sum_union_inter (s₁ := CL.image M.idxL) (s₂ := CR.image M.idxR) (f := M.weight)
    omega

/-- Soundness of a bipartite Set Cover model: any cover of weight at most `ρ * (2 * m)` extracts
a Label Cover labelling satisfying at least `(1 - 2 * ρ / t) * (4 / t ^ 2)` of the edges. -/
theorem BipartiteCoverModel.sound_of_isCover [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {g : Graph (β → γ)} {G : PartitionGadget γ} (M : BipartiteCoverModel g G)
    {t : ℕ} (ht : 0 < t) (hsep : G.Separates t) (hm : 0 < g.edges.length) {ρ : ℝ}
    {C : Finset (Fin M.numSets)}
    (hC : ∀ z ∈ M.ground, ∃ i ∈ C, M.mem z i)
    (hwt : ((∑ i ∈ C, M.weight i : ℕ) : ℝ) ≤ ρ * (2 * g.edges.length)) :
    (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  let SubL : Finset (Fin M.left.n) := Finset.univ.filter fun k => M.idxL k ∈ C
  let SubR : Finset (Fin M.right.n) := Finset.univ.filter fun k => M.idxR k ∈ C
  obtain ⟨L, r₁Star, hr₁Star, hL_mem, hsumL⟩ := M.left.exists_candOfCover SubL
  obtain ⟨R, r₂Star, hr₂Star, hR_mem, hsumR⟩ := M.right.exists_candOfCover SubR
  have hpart : (∑ k ∈ SubL, M.left.wt (M.left.vertex k)) +
      (∑ k ∈ SubR, M.right.wt (M.right.vertex k)) = ∑ i ∈ C, M.weight i := by
    have hL : ∑ k ∈ SubL, M.left.wt (M.left.vertex k) = ∑ k ∈ SubL, M.weight (M.idxL k) :=
      Finset.sum_congr rfl fun k _ => (M.weight_left k).symm
    have hR : ∑ k ∈ SubR, M.right.wt (M.right.vertex k) = ∑ k ∈ SubR, M.weight (M.idxR k) :=
      Finset.sum_congr rfl fun k _ => (M.weight_right k).symm
    rw [hL, hR, Finset.sum_filter, Finset.sum_filter]
    conv_rhs =>
      rw [← Finset.univ_inter C, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
        ← Fintype.sum_equiv M.idxEquiv
          (fun s => if M.idxEquiv s ∈ C then M.weight (M.idxEquiv s) else 0)
          (fun i => if i ∈ C then M.weight i else 0) (fun _ => rfl),
        Fintype.sum_sum_type]
    simp only [M.idxEquiv_inl, M.idxEquiv_inr]
  refine exists_labelling_of_list_sets g L R ht hm (fun i hle => ?_)
    (sum_cand_card_le_of_deg_bounds g L R (by rwa [← M.hVL, ← M.hdegL])
      (by rwa [← M.hVR, ← M.hdegR]) hpart hwt)
  refine G.exists_eq_of_covers hsep g.edges[i].constraint _ _ hle fun x hx => ?_
  obtain ⟨z, hz, hbackL, hbackR⟩ := M.ground_intro i x hx
    (r₁Star _) (hr₁Star _ (M.src_mem_leftV i)) (r₂Star _) (hr₂Star _ (M.dst_mem_rightV i))
  obtain ⟨j, hjC, hjz⟩ := hC z hz
  rcases hsum : M.idxEquiv.symm j with k | k
  · have hidx : M.idxL k = j := by
      rw [← M.idxEquiv_inl, ← hsum, M.idxEquiv.apply_symm_apply]
    have hkSub : k ∈ SubL := Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx ▸ hjC⟩
    dsimp only [idxL] at hidx
    left
    obtain ⟨hsrc, hr1, hmem⟩ := hbackL k (hidx ▸ hjz)
    exact ⟨M.left.label k, hL_mem k hkSub _ _ hsrc hr1 rfl, hmem⟩
  · have hidx : M.idxR k = j := by
      rw [← M.idxEquiv_inr, ← hsum, M.idxEquiv.apply_symm_apply]
    have hkSub : k ∈ SubR := Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx ▸ hjC⟩
    dsimp only [idxR] at hidx
    right
    obtain ⟨hdst, hr2, hmem⟩ := hbackR k (hidx ▸ hjz)
    exact ⟨M.right.label k, hR_mem k hkSub _ _ hdst hr2 rfl, hmem⟩

end Combinatorial

end SetCoverReduction

end Cslib.Complexity
