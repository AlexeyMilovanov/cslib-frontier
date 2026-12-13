/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis.Weighted
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis.Unweighted
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificates and constant-factor Set Cover NP-hardness

Polynomial-time computability certificates for `toWeightedSetCoverOf` and `toSetCoverOf`, together
with gap-preserving polynomial-time reductions from `GapLabelCover` and constant-factor
`NP`-hardness (**Milestone 1**) for `GapSetCover c` and `GapWeightedSetCover c` (`c > 1`).

## Main results

* `Cslib.Complexity.SetCoverReduction.computableInPolyTime_toWeightedSetCoverOf`,
  `Cslib.Complexity.SetCoverReduction.computableInPolyTime_toSetCoverOf`: polynomial-time
  computability of the parameterized weighted and unweighted Set Cover reductions.
* `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapWeightedSetCover`,
  `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapSetCover`: gap-preserving polynomial-time
  reductions from `GapLabelCover`.
* `Cslib.Complexity.GapSetCover_npHard`, `Cslib.Complexity.GapWeightedSetCover_npHard`,
  `Cslib.Complexity.P_eq_NP_of_setCover_approx_const`,
  `Cslib.Complexity.P_eq_NP_of_weightedSetCover_approx_const`: constant-factor `NP`-hardness and
  approximation-hardness endpoints.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time certificates -/

namespace SetCoverReduction

section PolyTime

@[local fun_prop]
private theorem computableInPolyTime_leftVertices {β γ : Type} (encC : (β → γ) ↪ List Bool) :
    ComputableInPolyTime (leftVertices (β := β) (γ := γ))
      (Graph.encoding encC) (encList encUnary) := by
  polytime [leftVertices]

@[local fun_prop]
private theorem computableInPolyTime_rightVertices {β γ : Type} (encC : (β → γ) ↪ List Bool) :
    ComputableInPolyTime (rightVertices (β := β) (γ := γ))
      (Graph.encoding encC) (encList encUnary) := by
  polytime [rightVertices]

@[local fun_prop]
private theorem computableInPolyTime_degL {β γ Input : Type} {encIn : Input ↪ List Bool}
    {encC : (β → γ) ↪ List Bool} {g : Input → Graph (β → γ)} {u : Input → ℕ}
    (hg : ComputableInPolyTime g encIn (Graph.encoding encC))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => degL (g x) (u x)) encIn encUnary := by
  polytime [degL]

@[local fun_prop]
private theorem computableInPolyTime_degR {β γ Input : Type} {encIn : Input ↪ List Bool}
    {encC : (β → γ) ↪ List Bool} {g : Input → Graph (β → γ)} {v : Input → ℕ}
    (hg : ComputableInPolyTime g encIn (Graph.encoding encC))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => degR (g x) (v x)) encIn encUnary := by
  polytime [degR]

@[local fun_prop]
private theorem computableInPolyTime_pair_unary {Input : Type} {encIn : Input ↪ List Bool}
    {a b : Input → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => Nat.pair (a x) (b x)) encIn encNat := by
  polytime

private theorem computableInPolyTime_gadgetFilter {β γ Input : Type} [Finite β] [Finite γ]
    {encIn : Input ↪ List Bool} (encC : (β → γ) ↪ List Bool)
    (fallback : γ) (G : PartitionGadget γ) (a : β)
    {g : Input → Graph (β → γ)} {e : Input → ℕ}
    (hg : ComputableInPolyTime g encIn (Graph.encoding encC))
    (he : ComputableInPolyTime e encIn encUnary) :
    ComputableInPolyTime
      (fun q => (List.range G.size).filter fun x =>
        !G.mem x (((g q).edges.getD (e q) ⟨0, 0, fun _ => fallback⟩).constraint a))
      encIn (encList encUnary) :=
  (of_finite (encIn := encC) (encOut := encList encUnary)
    (fun c : β → γ => (List.range G.size).filter fun x => !G.mem x (c a))).comp
      (by fun_prop : ComputableInPolyTime
        (fun q => ((g q).edges.getD (e q) ⟨0, 0, fun _ => fallback⟩).constraint) encIn encC)

/-- Polynomial-time computability of the weighted Set Cover reduction `toWeightedSetCoverOf`. -/
theorem computableInPolyTime_toWeightedSetCoverOf {β γ : Type} [Finite β] [Finite γ]
    (encC : (β → γ) ↪ List Bool) (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) :
    ComputableInPolyTime (toWeightedSetCoverOf bs gs fallback G)
      (Graph.encoding encC) encWeightedSetCover := by
  have hleft (a : β) : ComputableInPolyTime
      (fun p : Graph (β → γ) × ℕ => weightedLeftSet fallback G p.1 p.2 a)
      (encProd (Graph.encoding encC) encUnary) encWeightedSet := by
    refine encWeightedSet_mk_polyTime
      (flatMapWithInput (by polytime) (ite_decide (by fun_prop)
        (mapWithInput (encA := encUnary) ?_ (by polytime)) (const []))) (by polytime)
    exact computableInPolyTime_gadgetFilter encC fallback G a (by fun_prop) (by fun_prop)
  have hright (b : γ) : ComputableInPolyTime
      (fun p : Graph (β → γ) × ℕ => weightedRightSet fallback G p.1 p.2 b)
      (encProd (Graph.encoding encC) encUnary) encWeightedSet := by
    polytime [weightedRightSet]
  have mapFlat {α : Type} (verts : Graph (β → γ) → List ℕ) (ls : List α)
      (f : Graph (β → γ) → ℕ → α → WeightedSet)
      (hv : ComputableInPolyTime verts (Graph.encoding encC) (encList encUnary))
      (hf : ∀ a ∈ ls, ComputableInPolyTime (fun p : Graph (β → γ) × ℕ => f p.1 p.2 a)
        (encProd (Graph.encoding encC) encUnary) encWeightedSet) :
      ComputableInPolyTime
        (fun g => ((verts g).flatMap fun u => ls.map fun a => (u, a)).map fun p => f g p.1 p.2)
        (Graph.encoding encC) (encList encWeightedSet) := by
    have heq : (fun g => ((verts g).flatMap fun u => ls.map fun a => (u, a)).map
          fun p => f g p.1 p.2) = fun g => (verts g).flatMap fun u => ls.map fun a => f g u a := by
      funext g
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    rw [heq]
    exact flatMapWithInput hv (mapConst ls hf)
  have _ := mapFlat leftVertices bs (weightedLeftSet fallback G) (by polytime) fun a _ => hleft a
  have _ := mapFlat rightVertices gs (weightedRightSet fallback G) (by polytime)
    fun b _ => hright b
  polytime [toWeightedSetCoverOf, weightedSetSystemOf, weightedGround]

/-- Polynomial-time computability of the unweighted Set Cover reduction `toSetCoverOf`. -/
theorem computableInPolyTime_toSetCoverOf {β γ : Type} [Finite β] [Finite γ]
    (encC : (β → γ) ↪ List Bool) (bs : List β) (gs : List γ) (fallback : γ)
    (G : PartitionGadget γ) :
    ComputableInPolyTime (toSetCoverOf bs gs fallback G)
      (Graph.encoding encC) encSetCover := by
  have hleft (a : β) : ComputableInPolyTime
      (fun q : (Graph (β → γ) × ℕ) × ℕ => unweightedLeftSet fallback G q.1.1 q.1.2 q.2 a)
      (encProd (encProd (Graph.encoding encC) encUnary) encUnary) (encList encNat) := by
    refine flatMapWithInput (by polytime) (ite_decide (by fun_prop)
      (flatMapWithInput (encA := encUnary) ?_ (by fun_prop)) (const []))
    exact computableInPolyTime_gadgetFilter encC fallback G a (by fun_prop) (by fun_prop)
  have hright (b : γ) : ComputableInPolyTime
      (fun q : (Graph (β → γ) × ℕ) × ℕ => unweightedRightSet fallback G q.1.1 q.1.2 q.2 b)
      (encProd (encProd (Graph.encoding encC) encUnary) encUnary) (encList encNat) := by
    polytime [unweightedRightSet]
  have mapFlat {α : Type} (verts : Graph (β → γ) → List ℕ) (deg : Graph (β → γ) → ℕ → ℕ)
      (ls : List α) (f : Graph (β → γ) → ℕ → ℕ → α → List ℕ)
      (hv : ComputableInPolyTime verts (Graph.encoding encC) (encList encUnary))
      (hd : ComputableInPolyTime (fun p : Graph (β → γ) × ℕ => deg p.1 p.2)
        (encProd (Graph.encoding encC) encUnary) encUnary)
      (hf : ∀ a ∈ ls, ComputableInPolyTime
        (fun q : (Graph (β → γ) × ℕ) × ℕ => f q.1.1 q.1.2 q.2 a)
        (encProd (encProd (Graph.encoding encC) encUnary) encUnary) (encList encNat)) :
      ComputableInPolyTime
        (fun g => ((verts g).flatMap fun u => (List.range (deg g u)).flatMap fun r =>
          ls.map fun a => (u, r, a)).map fun (u, r, a) => f g u r a)
        (Graph.encoding encC) encNatSetList := by
    have heq : (fun g => ((verts g).flatMap fun u => (List.range (deg g u)).flatMap fun r =>
          ls.map fun a => (u, r, a)).map fun (u, r, a) => f g u r a) =
        fun g => (verts g).flatMap fun u => (List.range (deg g u)).flatMap fun r =>
          ls.map fun a => f g u r a := by
      funext g
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    rw [heq]
    exact flatMapWithInput hv (flatMapWithInput (unary_range' hd) (mapConst ls hf))
  have _ := mapFlat leftVertices degL bs (unweightedLeftSet fallback G) (by polytime)
    (by polytime) fun a _ => hleft a
  have _ := mapFlat rightVertices degR gs (unweightedRightSet fallback G) (by polytime)
    (by polytime) fun b _ => hright b
  polytime [toSetCoverOf, setSystemOf, unweightedGround]

end PolyTime

end SetCoverReduction

/-! ### Hardness endpoints: Milestone 1 -/

section Hardness

open SetCoverReduction

private theorem edges_length_pos_of_no_gapLabelCover {β γ : Type} [DecidableEq γ] [Nonempty β]
    [Nonempty γ] {s : ℝ} {g : Graph (β → γ)} (hg : g ∈ (GapLabelCover β γ 1 s).no) :
    0 < g.edges.length := by
  rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
  by_contra h
  have hunsat : (g.toGraph projectionEval).unsatVal = 0 :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).2
      ⟨fun _ => (Classical.arbitrary β, Classical.arbitrary γ),
        fun i => False.elim (h (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩
  linarith

/-- Soundness gap comparison: whenever `4 * r ≤ t`, `1 / t ^ 2 < (1 - 2 * r / t) * (4 / t ^ 2)`. -/
theorem one_div_sq_lt_gap {r : ℝ} {t : ℕ} (ht : 0 < t) (hr : 4 * r ≤ t) :
    1 / (t : ℝ) ^ 2 < (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * r / t := by
    have : 2 * r / t ≤ 1 / 2 := (div_le_div_iff₀ ht0 (by norm_num)).2 (by linarith)
    linarith
  calc 1 / (t : ℝ) ^ 2 < 2 / (t : ℝ) ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos ht0)
    _ = (1 / 2 : ℝ) * (4 / (t : ℝ) ^ 2) := by ring
    _ ≤ (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hhalf (by positivity)

private theorem polyTimeReducible_GapLabelCover_aux
    {β γ : Type} [Finite β] [Nonempty β] [Finite γ] [DecidableEq γ] [Nonempty γ]
    (encC : (β → γ) ↪ List Bool) {Sys Inst : Type} (encInst : Inst ↪ List Bool)
    (mkInst : Sys → ℕ → Inst)
    (optCost : Sys → ℕ) (Coverable : Sys → Prop)
    (GapSys : ℝ → PromiseProblem Inst)
    (hGapYes : ∀ {r X k}, mkInst X k ∈ (GapSys r).yes ↔ Coverable X ∧ optCost X ≤ k)
    (hGapNo : ∀ {r X k},
      mkInst X k ∈ (GapSys r).no ↔ Coverable X ∧ r * k ≤ optCost X ∧ (k : ℝ) < r * k)
    (toSys : List β → List γ → γ → PartitionGadget γ → Graph (β → γ) → Sys)
    (htop : ∀ bs gs fallback G,
      ComputableInPolyTime (fun g => mkInst (toSys bs gs fallback G g) (2 * g.edges.length))
        (Graph.encoding encC) encInst)
    (hcov : ∀ {bs gs} fallback G g, (∀ a, a ∈ bs) → (∀ b, b ∈ gs) →
      Coverable (toSys bs gs fallback G g))
    (hcomplete : ∀ {bs gs} fallback G g, (∀ a, a ∈ bs) → (∀ b, b ∈ gs) →
      1 ≤ 1 - (g.toGraph projectionEval).unsatVal →
      optCost (toSys bs gs fallback G g) ≤ 2 * g.edges.length)
    (hsound : ∀ {bs gs} fallback G {t : ℕ}, 0 < t → G.Separates t →
      ∀ {g : Graph (β → γ)}, 0 < g.edges.length → ∀ {ρ : ℝ},
      (∀ a, a ∈ bs) → (∀ b, b ∈ gs) →
      (optCost (toSys bs gs fallback G g) : ℝ) ≤ ρ * (2 * g.edges.length) →
      (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal)
    {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {r s : ℝ} (hr : 1 < r)
    (hs : s < (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2)) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) encInst
      (GapLabelCover β γ 1 s) (GapSys r) := by
  classical
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hbs (a : β) : a ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ b)
  refine ⟨fun g => mkInst (toSys _ _ (Classical.arbitrary γ) G g) (2 * g.edges.length),
    htop _ _ _ G, fun g hg => hGapYes.2 ⟨hcov _ G g hbs hgs,
      hcomplete _ G g hbs hgs (PromiseProblem.mem_yes_gapMax.1 hg)⟩, fun g hg => ?_⟩
  have hm := edges_length_pos_of_no_gapLabelCover hg
  rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
  refine hGapNo.2 ⟨hcov _ G g hbs hgs, ?_,
    lt_mul_of_one_lt_left (by exact_mod_cast (by omega : 0 < 2 * g.edges.length)) hr⟩
  by_contra hlt
  push Not at hlt
  exact absurd (hsound _ G ht hsep hm hbs hgs (ρ := r) (by cast_linarith)) (by linarith)

/-- **Gap-preserving polynomial-time reduction from `GapLabelCover` to `GapWeightedSetCover`**. -/
theorem polyTimeReducible_GapLabelCover_GapWeightedSetCover
    {β γ : Type} [Finite β] [Nonempty β] [Finite γ] [DecidableEq γ] [Nonempty γ]
    (encC : (β → γ) ↪ List Bool) {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {r s : ℝ} (hr : 1 < r)
    (hs : s < (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2)) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) encWeightedSetCover
      (GapLabelCover β γ 1 s) (GapWeightedSetCover r) :=
  polyTimeReducible_GapLabelCover_aux encC encWeightedSetCover WeightedSetCoverInstance.mk
    WeightedSetSystem.optCoverWeight WeightedSetSystem.Coverable GapWeightedSetCover
    (fun {r X k} => by rw [GapWeightedSetCover, mem_yes_GapWeightedSetCoverFn])
    (fun {r X k} => by rw [GapWeightedSetCover, mem_no_GapWeightedSetCoverFn])
    weightedSetSystemOf (computableInPolyTime_toWeightedSetCoverOf encC)
    (fun fallback G g hbs hgs => weightedSetSystemOf_coverable hbs hgs G g)
    (fun fallback G g hbs hgs => weightedSetSystemOf_complete hbs hgs G g)
    (fun fallback G _ ht hs _ hm _ hbs hgs => weightedSetSystemOf_sound hbs hgs ht hs hm)
    ht hsep hr hs

/-- **Gap-preserving polynomial-time reduction from `GapLabelCover` to `GapSetCover`**. -/
theorem polyTimeReducible_GapLabelCover_GapSetCover
    {β γ : Type} [Finite β] [Nonempty β] [Finite γ] [DecidableEq γ] [Nonempty γ]
    (encC : (β → γ) ↪ List Bool) {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {r s : ℝ} (hr : 1 < r)
    (hs : s < (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2)) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) encSetCover
      (GapLabelCover β γ 1 s) (GapSetCover r) :=
  polyTimeReducible_GapLabelCover_aux encC encSetCover SetCoverInstance.mk
    SetSystem.optCoverSize SetSystem.Coverable GapSetCover
    (fun {r X k} => by rw [GapSetCover, mem_yes_GapSetCoverFn])
    (fun {r X k} => by rw [GapSetCover, mem_no_GapSetCoverFn])
    setSystemOf (computableInPolyTime_toSetCoverOf encC)
    (fun fallback G g hbs hgs => setSystemOf_coverable hbs hgs G g)
    (fun fallback G g hbs hgs => setSystemOf_complete hbs hgs G g)
    (fun fallback G _ ht hs _ hm _ hbs hgs => setSystemOf_sound hbs hgs ht hs hm)
    ht hsep hr hs

/-- **Milestone 1 (unweighted Set Cover):** `GapSetCover c` is `NP`-hard for every constant
`c > 1`, unconditionally from `exists_GapLabelCover_npHard` and `boolCubeGadget`. -/
theorem GapSetCover_npHard {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encSetCover (GapSetCover c) := by
  let t : ℕ := Nat.ceil (4 * c) + 4
  have ht_ge : 4 * c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 4)
  obtain ⟨k, _, hLC⟩ := exists_GapLabelCover_npHard (by positivity : (0 : ℝ) < 1 / t ^ 2)
    ((div_lt_one (by positivity)).2 (by cast_nlinarith [show 4 ≤ t from Nat.le_add_left 4 _]))
  exact hLC.trans <| polyTimeReducible_GapLabelCover_GapSetCover
    (β := Fin k → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
    (γ := Fin k → Bool × (Fin 6 → Bool))
    (encPi (encPi (encProd encBool (encPi encBool))))
    (by positivity) (boolCubeGadget_separates _ t) hc (one_div_sq_lt_gap (by positivity) ht_ge)

/-- **Milestone 1 (weighted Set Cover):** `GapWeightedSetCover c` is `NP`-hard for every
constant `c > 1`. -/
theorem GapWeightedSetCover_npHard {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encWeightedSetCover (GapWeightedSetCover c) :=
  (GapSetCover_npHard hc).trans (polyTimeReducible_GapSetCover_GapWeightedSetCover c)

/-- If `P ≠ NP`, `GapSetCover c` does not lie in `PromiseP` for any `c > 1`. -/
theorem GapSetCover_notMem_PromiseP {c : ℝ} (hc : 1 < c) {α : Type} {enc : α ↪ List Bool}
    (hpne : P enc ≠ NP enc) : GapSetCover c ∉ PromiseP encSetCover :=
  (GapSetCover_npHard hc).notMem_PromiseP hpne

/-- If `P ≠ NP`, `GapWeightedSetCover c` does not lie in `PromiseP` for any `c > 1`. -/
theorem GapWeightedSetCover_notMem_PromiseP {c : ℝ} (hc : 1 < c) {α : Type}
    {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc) :
    GapWeightedSetCover c ∉ PromiseP encWeightedSetCover :=
  (GapWeightedSetCover_npHard hc).notMem_PromiseP hpne

/-- No polynomial-time constant-factor approximation algorithm exists for unweighted Set Cover
unless `P = NP`. -/
theorem P_eq_NP_of_setCover_approx_const {A : SetSystem → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encSetSystem (encList encNat))
    (happrox : minSetCover.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_setCover_approx (GapSetCover_npHard (by linarith : 1 < c + 2)) hc0
    (by linarith : c < c + 2) hA happrox enc

/-- No polynomial-time constant-factor approximation algorithm exists for weighted Set Cover
unless `P = NP`. -/
theorem P_eq_NP_of_weightedSetCover_approx_const {A : WeightedSetSystem → List ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hA : ComputableInPolyTime A encWeightedSetSystem (encList encNat))
    (happrox : minWeightedSetCover.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_weightedSetCover_approx (GapWeightedSetCover_npHard (by linarith : 1 < c + 2)) hc0
    (by linarith : c < c + 2) hA happrox enc

end Hardness

end Cslib.Complexity
