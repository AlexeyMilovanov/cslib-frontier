/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.Routing
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
public import CslibFrontier.Logics.Propositional.Tseitin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded-Fan-In `DMFrege` Substitution and `Count₂` Lower-Bound Transfer

Implements structural `DMFormula` substitution `dmSubst`, depth-2 `DMFrege` derivations of
routed Tseitin clauses from `countTwoHypotheses n`, and the generic `dm_tseitin_lb_of_routing`
transfer of `Count₂(2n + 1)` stretched-exponential lower bounds to any bounded-degree Tseitin
family equipped with a `RoutingSpec`.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-- Structural `DMFormula` substitution. -/
private def dmSubst {α β : Type*} (g : α → DMFormula β) : DMFormula α → DMFormula β
  | .lit v true => g v
  | .lit v false => (g v).neg
  | .or fs => .or (fs.map (dmSubst g))
  | .and fs => .and (fs.map (dmSubst g))

private theorem sum_map_le_mul {α : Type*} (f h : α → ℕ) (M : ℕ) (l : List α)
    (hl : ∀ x ∈ l, f x ≤ M * h x) : (l.map f).sum ≤ M * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have ha := hl a (List.mem_cons_self ..)
    have ht := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    omega

private theorem subSize_dmSubst_le {α β : Type*} (g : α → DMFormula β) (M : ℕ) (hM : 1 ≤ M)
    (hg : ∀ a, (g a).subSize ≤ M) : ∀ f : DMFormula α, (dmSubst g f).subSize ≤ M * f.subSize
  | .lit v true => by simp [dmSubst, hg v]
  | .lit v false => by simp [dmSubst, hg v]
  | .or fs => by
    rw [dmSubst, DMFormula.subSize_or, DMFormula.subSize_or, List.map_map, Nat.mul_add, mul_one]
    have hrec := sum_map_le_mul (DMFormula.subSize ∘ dmSubst g) DMFormula.subSize M fs
      fun x hx => subSize_dmSubst_le g M hM hg x
    omega
  | .and fs => by
    rw [dmSubst, DMFormula.subSize_and, DMFormula.subSize_and, List.map_map, Nat.mul_add, mul_one]
    have hrec := sum_map_le_mul (DMFormula.subSize ∘ dmSubst g) DMFormula.subSize M fs
      fun x hx => subSize_dmSubst_le g M hM hg x
    omega

private theorem listDepth_map_dmSubst_le {α β : Type*} (g : α → DMFormula β) (k : ℕ)
    (fs : List (DMFormula α)) (ih : ∀ x ∈ fs, (dmSubst g x).depth ≤ x.depth + k) :
    ∀ y ∈ fs.map (dmSubst g), y.depth ≤ DMFormula.listDepth fs + k := fun _ hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact (ih x hx).trans (Nat.add_le_add_right (DMFormula.depth_le_listDepth hx) k)

private theorem depth_dmSubst_le {α β : Type*} (g : α → DMFormula β) (k : ℕ)
    (hg : ∀ a, (g a).depth ≤ k) : ∀ f : DMFormula α, (dmSubst g f).depth ≤ f.depth + k
  | .lit v b => by cases b <;> simp [dmSubst, hg v]
  | .or [] => by simp [dmSubst]
  | .or (a :: fs) => by
    rw [dmSubst]
    refine (DMFormula.depth_or_le (listDepth_map_dmSubst_le g k (a :: fs)
      fun x hx => depth_dmSubst_le g k hg x)).trans ?_
    rw [DMFormula.depth_or_cons]
    omega
  | .and [] => by simp [dmSubst]
  | .and (a :: fs) => by
    rw [dmSubst]
    refine (DMFormula.depth_and_le (listDepth_map_dmSubst_le g k (a :: fs)
      fun x hx => depth_dmSubst_le g k hg x)).trans ?_
    rw [DMFormula.depth_and_cons]
    omega

private theorem dmSubst_neg {α β : Type*} (g : α → DMFormula β) :
    ∀ f : DMFormula α, dmSubst g f.neg = (dmSubst g f).neg
  | .lit v b => by cases b <;> simp [dmSubst, DMFormula.neg_lit]
  | .or fs => by
    rw [DMFormula.neg_or, dmSubst, dmSubst, DMFormula.neg_or, List.map_map, List.map_map]
    exact congrArg DMFormula.and (List.map_congr_left fun x _ => dmSubst_neg g x)
  | .and fs => by
    rw [DMFormula.neg_and, dmSubst, dmSubst, DMFormula.neg_and, List.map_map, List.map_map]
    exact congrArg DMFormula.or (List.map_congr_left fun x _ => dmSubst_neg g x)

private theorem dm_depth_and_map_lit_le_one {V : Type*} (ls : List V) (b : Bool) :
    (DMFormula.and (ls.map fun e => DMFormula.lit e b)).depth ≤ 1 :=
  DMFormula.depth_and_le fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

private theorem dmProof_subst {α β : Type*} (g : α → DMFormula β)
    {Γ L : List (DMFormula α)} (h : PHP.DMFrege.IsProof Γ L) :
    PHP.DMFrege.IsProof (Γ.map (dmSubst g)) (L.map (dmSubst g)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hf ih => exact .hyp ih (List.mem_map_of_mem hf)
  | excludedMiddle f _ ih =>
    simpa only [List.map_cons, dmSubst, dmSubst_neg] using .excludedMiddle (dmSubst g f) ih
  | @weaken L₀ fs gs _ hm hsub ih =>
    have hm' : DMFormula.or (fs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst] using List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst] using .weaken ih hm' fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hsub y hy)
  | @orMerge L₀ pre sub post _ hm ih =>
    have hm' : DMFormula.or (pre.map (dmSubst g) ++ [DMFormula.or (sub.map (dmSubst g))] ++
        post.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_append, List.map_singleton] using
        List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst, List.map_append] using .orMerge ih hm'
  | @orUnmerge L₀ pre sub post _ hm ih =>
    have hm' : DMFormula.or (pre.map (dmSubst g) ++ sub.map (dmSubst g) ++
        post.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_append] using List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst, List.map_append, List.map_singleton] using .orUnmerge ih hm'
  | @andIntro L₀ gs fs _ hprem ih =>
    simpa only [List.map_cons, dmSubst] using .andIntro ih fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) (hprem x hx)
  | @cut L₀ fs gs f _ h1 h2 ih =>
    have h1' : DMFormula.or (dmSubst g f :: fs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) h1
    have h2' : DMFormula.or ((dmSubst g f).neg :: gs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_cons, dmSubst_neg] using List.mem_map_of_mem (f := dmSubst g) h2
    simpa only [List.map_cons, dmSubst, List.map_append] using .cut ih h1' h2'

/-- Helper: in `DMFrege`, any formula `.or fs` already present in `L` can be repeated via
`weaken`, allowing cutting any list `Δ` of `.or`-formulas derived in `L`. -/
private theorem dmProof_cut_or_hyps {V : Type*} {Γ Δ M L : List (DMFormula V)}
    (hM : PHP.DMFrege.IsProof Δ M) (hL : PHP.DMFrege.IsProof Γ L)
    (hΔ_or : ∀ δ ∈ Δ, ∃ fs, δ = .or fs) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    PHP.DMFrege.IsProof Γ (M ++ L) :=
  hM.append_of_hyp hL fun ih hsub hf => by
    obtain ⟨fs, hEq⟩ := hΔ_or _ hf
    rw [hEq]
    exact .weaken ih (hEq ▸ hsub _ (hΔ _ hf)) (fun _ h => h)

private theorem dmProof_combine_list {V α : Type*} {Γ : List (DMFormula V)}
    (F : α → DMFormula V) {d B : ℕ} (xs : List α)
    (hxs : ∀ a ∈ xs, ∃ L, PHP.DMFrege.IsProof Γ L ∧ F a ∈ L ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ B) :
    ∃ L, PHP.DMFrege.IsProof Γ L ∧ (∀ a ∈ xs, F a ∈ L) ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ xs.length * B := by
  induction xs with
  | nil =>
    exact ⟨[], .nil, (fun _ h => by cases h), (fun _ h => by cases h),
      by simp [PHP.DMFrege.proofSize]⟩
  | cons a t ih =>
    obtain ⟨La, hLa, hma, hda, hsa⟩ := hxs a (List.mem_cons_self ..)
    obtain ⟨Lt, hLt, hmt, hdt, hst⟩ := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    refine ⟨La ++ Lt, hLa.append hLt, fun x hx => ?_, fun f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact List.mem_append_left _ hma
      · exact List.mem_append_right _ (hmt x hxt)
    · exact (List.mem_append.mp hf).elim (hda f) (hdt f)
    · rw [PHP.DMFrege.proofSize_append, List.length_cons, Nat.add_mul, one_mul]
      omega

private theorem dmProofSize_map_dmSubst_le {α β : Type*} (g : α → DMFormula β) {M : ℕ}
    (hM : 1 ≤ M) (hg : ∀ a, (g a).subSize ≤ M) (L : List (DMFormula α)) :
    PHP.DMFrege.proofSize (L.map (dmSubst g)) ≤ M * PHP.DMFrege.proofSize L := by
  simpa only [PHP.DMFrege.proofSize, List.map_map] using
    sum_map_le_mul (DMFormula.subSize ∘ dmSubst g) DMFormula.subSize M L
      fun f _ => subSize_dmSubst_le g M hM hg f

private theorem sum_map_subSize_lit {V : Type*} (l : List V) (b : Bool) :
    (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e b)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, DMFormula.subSize_lit,
      List.length_cons, ih]
    omega

private theorem subSize_and_map_lit {V : Type*} (l : List V) (b : Bool) :
    (DMFormula.and (l.map fun e => DMFormula.lit e b)).subSize = 1 + l.length := by
  rw [DMFormula.subSize_and, List.map_map, sum_map_subSize_lit]

private theorem sum_map_subSize_and_lit_le {V : Type*} {M : ℕ} (rs : List (List V))
    (hrs : ∀ ls ∈ rs, ls.length ≤ M) :
    (rs.map (DMFormula.subSize ∘ fun ls =>
      DMFormula.and (ls.map fun e => DMFormula.lit e false))).sum ≤ rs.length * (M + 1) := by
  have hle := sum_map_le_mul
    (DMFormula.subSize ∘ fun ls => DMFormula.and (ls.map fun e => DMFormula.lit e false))
    (fun _ => 1) (M + 1) rs fun ls hls => by
      simp only [Function.comp_apply, subSize_and_map_lit, Nat.mul_one]
      have hlM := hrs ls hls
      omega
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, mul_comm (M + 1)] using hle

private theorem dm_weaken_single {V : Type*} {Γ : List (DMFormula V)}
    {fs gs : List (DMFormula V)} (hsrc : PHP.DMFrege.IsProof Γ [.or fs])
    (hsub : ∀ x ∈ fs, x ∈ gs) (hdep_g : (DMFormula.or gs).depth ≤ 1)
    (hdep_f : (DMFormula.or fs).depth ≤ 1) {B : ℕ}
    (hsz : (DMFormula.or gs).subSize + (DMFormula.or fs).subSize ≤ B) :
    ∃ L, PHP.DMFrege.IsProof Γ L ∧ .or gs ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ B := by
  refine ⟨[.or gs, .or fs], .weaken hsrc (List.mem_cons_self ..) hsub,
    List.mem_cons_self .., fun f hf => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    exact hf.elim (fun h => h ▸ hdep_g) (fun h => h ▸ hdep_f)
  · simpa only [PHP.DMFrege.proofSize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] using hsz

/-- Blocked-choice condition for `Count₂(2n + 1)`: either `P ∩ negs ≠ ∅`, or `negs` contains two
distinct incident edges (`atMostOne`), or `P` covers all edges incident to some vertex `u`
(`atLeastOne`). -/
private def CountTwoBlocked {n : ℕ} (P negs : List (CountEdge (2 * n + 1))) : Prop :=
  (∃ a ∈ negs, a ∈ P) ∨
  (∃ a ∈ negs, ∃ b ∈ negs, a ≠ b ∧ ∃ u : Fin (2 * n + 1),
    (a.val.1 = u ∨ a.val.2 = u) ∧ (b.val.1 = u ∨ b.val.2 = u)) ∨
  (∃ u : Fin (2 * n + 1), ∀ (v : Fin (2 * n + 1)) (h : u ≠ v), countEdgeOfNe u v h ∈ P)

private theorem dm_derives_base_clause_atMost {n : ℕ} {P negs : List (CountEdge (2 * n + 1))}
    (htarget_dep : (DMFormula.or (P.map (fun e => .lit e true) ++
      negs.map (fun e => .lit e false))).depth ≤ 1)
    (htarget_sub : (DMFormula.or (P.map (fun e => .lit e true) ++
      negs.map (fun e => .lit e false))).subSize = 1 + P.length + negs.length)
    {a b : CountEdge (2 * n + 1)} (haN : a ∈ negs) (hbN : b ∈ negs) (hab : a ≠ b)
    {u : Fin (2 * n + 1)} (hau : a.val.1 = u ∨ a.val.2 = u) (hbu : b.val.1 = u ∨ b.val.2 = u) :
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false))
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
  intro target
  obtain ⟨v, huv, rfl⟩ := exists_countEdgeOfNe_of_incident a hau
  obtain ⟨w, huw, rfl⟩ := exists_countEdgeOfNe_of_incident b hbu
  have hvw : v ≠ w := fun hEq => hab (by
    subst hEq
    rfl)
  have hpair (v₁ v₂ : Fin (2 * n + 1)) (h₁ : u ≠ v₁) (h₂ : u ≠ v₂) (hlt : v₁ < v₂)
      (hm₁ : countEdgeOfNe u v₁ h₁ ∈ negs) (hm₂ : countEdgeOfNe u v₂ h₂ ∈ negs) :
      ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
        target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
        PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
    have hhyp : DMFormula.or [.lit (countEdgeOfNe u v₁ h₁) false,
        .lit (countEdgeOfNe u v₂ h₂) false] ∈ CountTwo.DMFrege.countTwoHypotheses n :=
      CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inr ⟨u, v₁, v₂, hlt, h₁, h₂, rfl⟩)
    have hdep : (DMFormula.or [.lit (countEdgeOfNe u v₁ h₁) false,
        .lit (countEdgeOfNe u v₂ h₂) false]).depth ≤ 1 :=
      DMFormula.depth_or_le fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp
    refine dm_weaken_single (.hyp .nil hhyp) (fun x hx => ?_) htarget_dep hdep (by
      have h3 : (DMFormula.or [.lit (countEdgeOfNe u v₁ h₁) false,
          .lit (countEdgeOfNe u v₂ h₂) false]).subSize = 3 := by simp
      rw [htarget_sub]
      omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_right _ (List.mem_map_of_mem hm₁)
    · exact List.mem_append_right _ (List.mem_map_of_mem hm₂)
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · exact hpair v w huv huw hlt haN hbN
  · exact hpair w v huw huv hgt hbN haN

private theorem dm_derives_base_clause_atLeast {n : ℕ} {P negs : List (CountEdge (2 * n + 1))}
    (htarget_dep : (DMFormula.or (P.map (fun e => .lit e true) ++
      negs.map (fun e => .lit e false))).depth ≤ 1)
    (htarget_sub : (DMFormula.or (P.map (fun e => .lit e true) ++
      negs.map (fun e => .lit e false))).subSize = 1 + P.length + negs.length)
    (u : Fin (2 * n + 1))
    (huP : ∀ (v : Fin (2 * n + 1)) (h : u ≠ v), countEdgeOfNe u v h ∈ P) :
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false))
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
  intro target
  let al := (List.finRange (2 * n + 1)).filterMap fun v =>
    if h : u ≠ v then some (DMFormula.lit (countEdgeOfNe u v h) true) else none
  have hhyp : DMFormula.or al ∈ CountTwo.DMFrege.countTwoHypotheses n :=
    CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inl ⟨u, rfl⟩)
  have hal_mem : ∀ x ∈ al, ∃ (v : Fin (2 * n + 1)) (h : u ≠ v),
      x = DMFormula.lit (countEdgeOfNe u v h) true := fun x hx => by
    simp only [al, List.mem_filterMap, List.mem_finRange, true_and] at hx
    obtain ⟨v, hv⟩ := hx
    split_ifs at hv with h
    exact ⟨v, h, (Option.some.inj hv).symm⟩
  have hal_dep : (DMFormula.or al).depth ≤ 1 := DMFormula.depth_or_le fun x hx => by
    obtain ⟨_, _, rfl⟩ := hal_mem x hx
    simp
  have hal_sub : (DMFormula.or al).subSize ≤ 1 + (2 * n + 1) := by
    rw [DMFormula.subSize_or]
    have hsum : (al.map DMFormula.subSize).sum ≤ al.length := by
      simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, one_mul] using
        sum_map_le_mul DMFormula.subSize (fun _ => 1) 1 al fun x hx => by
          obtain ⟨_, _, rfl⟩ := hal_mem x hx
          simp
    have hlen : al.length ≤ 2 * n + 1 := (List.length_filterMap_le _ _).trans (by simp)
    omega
  refine dm_weaken_single (.hyp .nil hhyp) (fun x hx => ?_) htarget_dep hal_dep (by
    rw [htarget_sub]
    omega)
  obtain ⟨v, h, rfl⟩ := hal_mem x hx
  exact List.mem_append_left _ (List.mem_map_of_mem (huP v h))

/-- Depth-2 `DMFrege` derivation from `countTwoHypotheses n` of a base literal disjunction
`.or (P.map (.lit · true) ++ negs.map (.lit · false))` whenever `CountTwoBlocked P negs`
holds. -/
private theorem dm_derives_base_clause {n : ℕ} (P negs : List (CountEdge (2 * n + 1)))
    (hcase : CountTwoBlocked P negs) :
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false))
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
  intro target
  have htarget_sub : target.subSize = 1 + P.length + negs.length := by
    simp only [target, DMFormula.subSize_or, List.map_append, List.sum_append, List.map_map,
      sum_map_subSize_lit]
    omega
  have htarget_dep : target.depth ≤ 1 :=
    DMFormula.depth_or_le fun x hx => by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  rcases hcase with ⟨a, haN, haP⟩ | ⟨a, haN, b, hbN, hab, u, hau, hbu⟩ | ⟨u, huP⟩
  · have hdep_em : (DMFormula.or [.lit a true, (DMFormula.lit a true).neg]).depth ≤ 1 :=
      DMFormula.depth_or_le fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp
    refine dm_weaken_single (.excludedMiddle (.lit a true) .nil) (fun x hx => ?_) htarget_dep
      hdep_em (by
        have h3 : (DMFormula.or [.lit a true, (DMFormula.lit a true).neg]).subSize = 3 := by simp
        change target.subSize + _ ≤ _
        omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, DMFormula.neg_lit, Bool.not_true] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem haP)
    · exact List.mem_append_right _ (List.mem_map_of_mem haN)
  · exact dm_derives_base_clause_atMost htarget_dep htarget_sub haN hbN hab hau hbu
  · exact dm_derives_base_clause_atLeast htarget_dep htarget_sub u huP

private theorem dm_depth_clause_side_le_one {V : Type*} (P negs : List V) (Ns : List (List V))
    {x : DMFormula V}
    (hx : x ∈ P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
      Ns.map (fun ls => .and (ls.map (fun e => .lit e false)))) : x.depth ≤ 1 := by
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ls, _, rfl⟩
  · simp
  · simp
  · exact dm_depth_and_map_lit_le_one ls false

private theorem dm_derives_and_or_branch {n : ℕ} (P negs : List (CountEdge (2 * n + 1)))
    (ns : List (CountEdge (2 * n + 1))) (rest : List (List (CountEdge (2 * n + 1)))) {M : ℕ}
    (ih : ∀ negs', (∀ choice, List.Forall₂ (· ∈ ·) choice rest →
        CountTwoBlocked P (negs' ++ choice)) →
      ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
        .or (P.map (fun e => DMFormula.lit e true) ++ negs'.map (fun e => DMFormula.lit e false) ++
          rest.map (fun ls => DMFormula.and (ls.map (fun e => DMFormula.lit e false)))) ∈ L ∧
        (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤ (2 * M + 2) ^ rest.length *
          (4 * (P.length + negs'.length + rest.length * (M + 1) + (2 * n + 1) + 4) + 16))
    (hch : ∀ choice, List.Forall₂ (· ∈ ·) choice (ns :: rest) → CountTwoBlocked P (negs ++ choice))
    (hsub_side : ((P.map (fun e => DMFormula.lit e true) ++
      negs.map (fun e => DMFormula.lit e false) ++
      rest.map (fun ls => DMFormula.and (ls.map (fun e => DMFormula.lit e false)))).map
      DMFormula.subSize).sum ≤
      P.length + negs.length + rest.length * (M + 1)) :
    let side := P.map (fun e => DMFormula.lit e true) ++
      negs.map (fun e => DMFormula.lit e false) ++
      rest.map (fun ls => DMFormula.and (ls.map (fun e => DMFormula.lit e false)))
    ∀ a ∈ ns, ∃ La, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) La ∧
      .or (.lit a false :: side) ∈ La ∧ (∀ f ∈ La, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize La ≤
        (2 * M + 2) ^ rest.length *
          (4 * (P.length + (negs.length + 1) + rest.length * (M + 1) + (2 * n + 1) + 4) + 16) +
        (2 + P.length + negs.length + (rest.length * (M + 1) + 1)) := by
  intro side a ha
  obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := ih (a :: negs) fun ch hch' => by
    have hp : ∀ x, x ∈ (a :: negs) ++ ch ↔ x ∈ negs ++ a :: ch := fun x => by
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hblocked := hch (a :: ch) (.cons ha hch')
    simpa only [CountTwoBlocked, hp] using hblocked
  refine ⟨.or (.lit a false :: side) :: L0, .weaken hL0 hmem0 fun x hx => ?_,
    List.mem_cons_self .., fun f hf => ?_, ?_⟩
  · simp only [side, List.mem_append, List.map_cons, List.mem_cons] at hx ⊢
    tauto
  · refine (List.mem_cons.mp hf).elim (fun h => h ▸ DMFormula.depth_or_le fun x hx =>
      (List.mem_cons.mp hx).elim (fun h' => by
        rw [h']
        simp only [DMFormula.depth_lit, Nat.zero_le])
        (dm_depth_clause_side_le_one P negs rest)) (hdep0 f)
  · simp only [side, PHP.DMFrege.proofSize, List.map_cons, List.sum_cons, List.length_cons,
      DMFormula.subSize_or, DMFormula.subSize_lit] at hsz0 ⊢
    omega

private theorem dm_derives_and_or_size_step {n M nP nNegs nNsLen kLen sLall : ℕ}
    {conjSub targetSub : ℕ} (hk : kLen ≤ M)
    (hconj : conjSub ≤ 2 + nP + nNegs + (nNsLen + 1) * (M + 1))
    (htarget : targetSub ≤ 2 + nP + nNegs + (nNsLen + 1) * (M + 1))
    (hszAll : sLall ≤ kLen * ((2 * M + 2) ^ nNsLen *
      (4 * (nP + (nNegs + 1) + nNsLen * (M + 1) + (2 * n + 1) + 4) + 16) +
      (2 + nP + nNegs + (nNsLen * (M + 1) + 1)))) :
    targetSub + (conjSub + sLall) ≤ (2 * M + 2) ^ (nNsLen + 1) *
      (4 * (nP + nNegs + (nNsLen + 1) * (M + 1) + (2 * n + 1) + 4) + 16) := by
  set K' := 4 * (nP + nNegs + (nNsLen + 1) * (M + 1) + (2 * n + 1) + 4) + 16
  set S0 := 2 + nP + nNegs + (nNsLen + 1) * (M + 1)
  set R := (2 * M + 2) ^ nNsLen * K'
  have hS0_R : S0 ≤ R :=
    (by
      dsimp only [S0, K']
      omega : S0 ≤ K').trans (Nat.le_mul_of_pos_left K' (Nat.one_le_pow _ _ (by omega)))
  have hLall_le : sLall ≤ M * (R + S0) := hszAll.trans (Nat.mul_le_mul hk (by
    have hK : 4 * (nP + (nNegs + 1) + nNsLen * (M + 1) + (2 * n + 1) + 4) + 16 ≤ K' := by
      simp only [K', Nat.add_mul, one_mul]
      omega
    have hS : 2 + nP + nNegs + (nNsLen * (M + 1) + 1) ≤ S0 := by
      simp only [S0, Nat.add_mul, one_mul]
      omega
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hK) hS))
  rw [pow_succ', Nat.mul_assoc]
  have hMR : (M + 2) * S0 ≤ (M + 2) * R := Nat.mul_le_mul_left _ hS0_R
  calc targetSub + (conjSub + sLall)
      ≤ S0 + (S0 + M * (R + S0)) := by omega
    _ = M * R + (M + 2) * S0 := by ring
    _ ≤ M * R + (M + 2) * R := Nat.add_le_add_left hMR _
    _ = (2 * M + 2) * R := by ring

/-- Depth-2 `DMFrege` derivation of `.or (P.map (.lit · true) ++ negs.map (.lit · false) ++
Ns.map (fun ls => .and (ls.map (.lit · false))))` by peeling at most `|Ns|` conjunctions via
`andIntro`. -/
private theorem dm_derives_and_or {n : ℕ} (P : List (CountEdge (2 * n + 1))) :
    ∀ (Ns : List (List (CountEdge (2 * n + 1)))) (negs : List (CountEdge (2 * n + 1)))
      {M : ℕ}, (∀ ls ∈ Ns, ls.length ≤ M) →
      (∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns → CountTwoBlocked P (negs ++ choice)) →
      let target : DMFormula (CountEdge (2 * n + 1)) :=
        .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
          Ns.map (fun ls => .and (ls.map (fun e => .lit e false))))
      ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
        target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤
          (2 * M + 2) ^ Ns.length *
            (4 * (P.length + negs.length + Ns.length * (M + 1) + (2 * n + 1) + 4) + 16) := by
  intro Ns
  induction Ns with
  | nil =>
    intro negs M _ hch
    obtain ⟨L, hL, hmem, hdep, hsz⟩ := dm_derives_base_clause P negs (by
      simpa only [List.append_nil] using hch [] .nil)
    refine ⟨L, hL, by simpa only [List.map_nil, List.append_nil] using hmem,
      fun f hf => (hdep f hf).trans (by decide), ?_⟩
    simp only [List.length_nil, pow_zero, one_mul, zero_mul, add_zero]
    omega
  | cons ns rest ih =>
    intro negs M hM hch
    have hns_len : ns.length ≤ M := hM ns (List.mem_cons_self ..)
    have hrest_M : ∀ ls ∈ rest, ls.length ≤ M := fun ls hls => hM ls (List.mem_cons_of_mem _ hls)
    let side : List (DMFormula (CountEdge (2 * n + 1))) :=
      P.map (.lit · true) ++ negs.map (.lit · false) ++
        rest.map (fun ls => .and (ls.map (.lit · false)))
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (.lit · true) ++ negs.map (.lit · false) ++
        (ns :: rest).map (fun ls => .and (ls.map (.lit · false))))
    have hsub_rest := sum_map_subSize_and_lit_le rest hrest_M
    have hsub_side : (side.map DMFormula.subSize).sum ≤
        P.length + negs.length + rest.length * (M + 1) := by
      simp only [side, List.map_append, List.sum_append, List.map_map, sum_map_subSize_lit]
      omega
    have hbranch := dm_derives_and_or_branch P negs ns rest
      (fun negs' hch' => ih negs' hrest_M hch') hch hsub_side
    obtain ⟨Lall, hLall, hmemAll, hdepAll, hszAll⟩ :=
      dmProof_combine_list (fun a => .or (.lit a false :: side)) ns hbranch
    let conjLine : DMFormula (CountEdge (2 * n + 1)) :=
      .or (.and (ns.map (.lit · false)) :: side)
    have hconj : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (conjLine :: Lall) :=
      .andIntro hLall fun g hg => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        exact hmemAll a ha
    have hfinal : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n)
        (target :: conjLine :: Lall) :=
      .weaken hconj (List.mem_cons_self ..) fun x hx => by
        simp only [List.mem_cons, side, List.mem_append, List.map_cons] at hx ⊢
        tauto
    refine ⟨target :: conjLine :: Lall, hfinal, List.mem_cons_self .., fun f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf1
      · exact DMFormula.depth_or_le fun _ hx => dm_depth_clause_side_le_one P negs (ns :: rest) hx
      · refine (List.mem_cons.mp hf1).elim (fun h => h ▸ DMFormula.depth_or_le fun x hx =>
          (List.mem_cons.mp hx).elim (fun h' => h' ▸ dm_depth_and_map_lit_le_one ns false)
            (dm_depth_clause_side_le_one P negs rest)) (hdepAll f)
    · have hsub_ct : conjLine.subSize ≤ 2 + P.length + negs.length + (rest.length + 1) * (M + 1) ∧
          target.subSize ≤ 2 + P.length + negs.length + (rest.length + 1) * (M + 1) := by
        simp only [conjLine, target, DMFormula.subSize_or, List.map_append, List.sum_append,
          List.map_map, List.map_cons, List.sum_cons, subSize_and_map_lit, sum_map_subSize_lit,
          Nat.add_mul, one_mul]
        omega
      simpa only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons, List.length_cons] using
        dm_derives_and_or_size_step hns_len hsub_ct.1 hsub_ct.2 hszAll

private theorem dm_unmerge_orBlocks_size_step
    {nRest sPre sB sRestFlat sSide sL0 sL1 lineSub : ℕ}
    (hline : lineSub = 1 + sPre + (1 + sB) + sRestFlat + sSide)
    (hsz1 : sL1 ≤ (lineSub + sL0) + nRest * (1 + nRest + (sPre + (1 + sB)) + sRestFlat + sSide)) :
    sL1 ≤ sL0 + (nRest + 1) * (1 + (nRest + 1) + sPre + (sB + sRestFlat) + sSide) := by
  subst hline
  nlinarith only [hsz1]

/-- Unmerge a list of positive `.or` blocks one by one inside a `DMFrege` disjunction, keeping
depth `≤ 2`. -/
private theorem dm_unmerge_orBlocks {V : Type*} {Γ : List (DMFormula V)}
    (side : List (DMFormula V)) (hside_dep : ∀ x ∈ side, x.depth ≤ 1) :
    ∀ (Bs : List (List (DMFormula V))) (pre : List (DMFormula V)),
      (∀ x ∈ pre, x.depth ≤ 1) →
      (∀ B ∈ Bs, ∀ x ∈ B, x.depth = 0) →
      ∀ L₀, PHP.DMFrege.IsProof Γ L₀ →
      .or (pre ++ Bs.flatten ++ side) ∈ L₀ →
      (∀ f ∈ L₀, f.depth ≤ 2) →
      ∃ L, PHP.DMFrege.IsProof Γ L ∧
        .or (pre ++ Bs.map DMFormula.or ++ side) ∈ L ∧
        (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤ PHP.DMFrege.proofSize L₀ +
          Bs.length * (1 + Bs.length + (pre.map DMFormula.subSize).sum +
            (Bs.flatten.map DMFormula.subSize).sum + (side.map DMFormula.subSize).sum) := by
  intro Bs
  induction Bs with
  | nil =>
    intro pre _ _ L₀ hL₀ hmem hdep
    exact ⟨L₀, hL₀, hmem, hdep, by simp⟩
  | cons B rest ih =>
    intro pre hpre_dep hB_dep L₀ hL₀ hmem hdep
    have hB0 : ∀ x ∈ B, x.depth = 0 := hB_dep B (List.mem_cons_self ..)
    have hrest0 : ∀ B' ∈ rest, ∀ x ∈ B', x.depth = 0 :=
      fun B' hB' => hB_dep B' (List.mem_cons_of_mem _ hB')
    have hdep_orB : (DMFormula.or B).depth ≤ 1 :=
      DMFormula.depth_or_le fun x hx => (hB0 x hx).le
    let pre' := pre ++ [.or B]
    have hpre'_dep : ∀ x ∈ pre', x.depth ≤ 1 := fun x hx => by
      rcases List.mem_append.mp hx with hp | hb
      · exact hpre_dep x hp
      · simp only [List.mem_singleton] at hb
        subst hb
        exact hdep_orB
    let line : DMFormula V := .or (pre' ++ rest.flatten ++ side)
    have hstep : PHP.DMFrege.IsProof Γ (line :: L₀) := by
      have hm' : DMFormula.or (pre ++ B ++ (rest.flatten ++ side)) ∈ L₀ := by
        simpa only [List.flatten_cons, List.append_assoc] using hmem
      have hstep' := PHP.DMFrege.IsProof.orUnmerge hL₀ hm'
      simpa only [line, pre', List.append_assoc] using hstep'
    have hdep_line : line.depth ≤ 2 := DMFormula.depth_or_le fun x hx => by
      rcases List.mem_append.mp hx with h1 | hs
      · rcases List.mem_append.mp h1 with hp | hf
        · exact hpre'_dep x hp
        · obtain ⟨B', hB', hxB'⟩ := List.mem_flatten.mp hf
          exact (hrest0 B' hB' x hxB').le.trans (by decide)
      · exact hside_dep x hs
    have hsub_line : line.subSize = 1 + (pre.map DMFormula.subSize).sum +
        (1 + (B.map DMFormula.subSize).sum) + (rest.flatten.map DMFormula.subSize).sum +
        (side.map DMFormula.subSize).sum := by
      simp only [line, pre', DMFormula.subSize_or, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      omega
    obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := ih pre' hpre'_dep hrest0 (line :: L₀) hstep
      (List.mem_cons_self ..) fun f hf =>
        (List.mem_cons.mp hf).elim (fun h => h ▸ hdep_line) (hdep f)
    refine ⟨L1, hL1, ?_, hdep1, ?_⟩
    · simpa only [pre', List.map_cons, List.append_assoc, List.singleton_append] using hmem1
    · have hpre'_sum : (pre'.map DMFormula.subSize).sum =
          (pre.map DMFormula.subSize).sum + (1 + (B.map DMFormula.subSize).sum) := by
        simp [pre', DMFormula.subSize_or]
      have hflat : ((B :: rest).flatten.map DMFormula.subSize).sum =
          (B.map DMFormula.subSize).sum + (rest.flatten.map DMFormula.subSize).sum := by
        simp [List.flatten_cons]
      have hL0_step : PHP.DMFrege.proofSize (line :: L₀) =
          line.subSize + PHP.DMFrege.proofSize L₀ := by
        simp [PHP.DMFrege.proofSize]
      rw [hL0_step, hpre'_sum] at hsz1
      rw [hflat, List.length_cons]
      exact dm_unmerge_orBlocks_size_step hsub_line hsz1

private theorem dm_tseitin_weaken_subset {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    let posE : List E := (c0.filter fun l => l.2).map Prod.fst
    let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
    let Bs : List (List (DMFormula (CountEdge (2 * n + 1)))) :=
      posE.map fun e => (edgeList e).map fun x => .lit x true
    let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
    let side : List (DMFormula (CountEdge (2 * n + 1))) :=
      Ns.map fun ls => .and (ls.map fun x => .lit x false)
    ∀ x ∈ [] ++ Bs.map DMFormula.or ++ side,
      x ∈ (c0.map fun l => DMFormula.lit l.1 l.2).map (dmSubst g) := by
  intro g posE negE Bs Ns side x hx
  rw [List.nil_append] at hx
  rcases List.mem_append.mp hx with hB | hS
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    have hlc : l ∈ c0 := (List.mem_filter.mp hl).1
    have hlt : l.2 = true := (List.mem_filter.mp hl).2
    refine List.mem_map.mpr ⟨.lit l.1 l.2, List.mem_map_of_mem hlc, ?_⟩
    rw [hlt, dmSubst]
  · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hS
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hls
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    have hlc : l ∈ c0 := (List.mem_filter.mp hl).1
    have hlf : l.2 = false := by
      have := (List.mem_filter.mp hl).2
      cases hb : l.2 <;> simp [hb] at this ⊢
    refine List.mem_map.mpr ⟨.lit l.1 l.2, List.mem_map_of_mem hlc, ?_⟩
    rw [hlf, dmSubst]
    simp [g, DMFormula.neg_or, List.map_map]

private theorem depth_dmSubst_ofClause_le_two {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
      (DMFormula.ofClause c0)).depth ≤ 2 := by
  rw [DMFormula.ofClause, dmSubst]
  refine DMFormula.depth_or_le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨e, b⟩, _, rfl⟩ := List.mem_map.mp hy
  cases b
  · rw [dmSubst, DMFormula.depth_neg]
    exact DMFormula.depth_or_le fun z hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      simp
  · rw [dmSubst]
    exact DMFormula.depth_or_le fun z hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      simp

private theorem sum_map_subSize_and_neg {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1) (es : List E) :
    (((es.map edgeList).map (fun ls => DMFormula.and (ls.map fun x => DMFormula.lit x false))).map
      DMFormula.subSize).sum ≤ es.length * (2 * n + 2) := by
  rw [List.map_map]
  simpa only [List.length_map] using sum_map_subSize_and_lit_le (es.map edgeList) fun ls hls => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hls
    exact hlen e

private theorem subSize_dmSubst_ofClause_le {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
        (DMFormula.ofClause c0)).subSize ≤
      1 + c0.length * (2 * n + 2) := by
  rw [DMFormula.ofClause, dmSubst, DMFormula.subSize_or, List.map_map]
  refine Nat.add_le_add_left ?_ 1
  have hmul := sum_map_le_mul
    (fun l : E × Bool =>
      (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
        (DMFormula.lit l.1 l.2)).subSize)
    (fun _ => 1) (2 * n + 2) c0 fun l _ => by
      rcases l with ⟨e, b⟩
      cases b
      · simp only [dmSubst, DMFormula.subSize_neg, DMFormula.subSize_or,
          List.map_map, sum_map_subSize_lit, Nat.mul_one]
        have := hlen e
        omega
      · simp only [dmSubst, DMFormula.subSize_or, List.map_map,
          sum_map_subSize_lit, Nat.mul_one]
        have := hlen e
        omega
  simpa only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_one, mul_comm (2 * n + 2)] using hmul

private theorem dm_tseitin_size_arith {n k nBs nNs nP sL0 sL1 sFlat sSide sGoal : ℕ}
    (hBs_len : nBs ≤ k) (hNs_len : nNs ≤ k) (hP_len : nP ≤ k * (2 * n + 1))
    (hsFlat : sFlat ≤ k * (2 * n + 1)) (hsSide : sSide ≤ k * (2 * n + 2))
    (hsGoal : sGoal ≤ 1 + k * (2 * n + 2))
    (hsz0 : sL0 ≤ (2 * (2 * n + 1) + 2) ^ nNs *
      (4 * (nP + 0 + nNs * (2 * n + 1 + 1) + (2 * n + 1) + 4) + 16))
    (hsz1 : sL1 ≤ sL0 + nBs * (1 + nBs + 0 + sFlat + sSide)) :
    sGoal + sL1 ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  have hpow_le : (2 * (2 * n + 1) + 2) ^ nNs ≤ (4 * n + 4) ^ k := by
    rw [show 2 * (2 * n + 1) + 2 = 4 * n + 4 by ring]
    exact Nat.pow_le_pow_right (by omega) hNs_len
  have hpow1 : 1 ≤ (4 * n + 4) ^ k := Nat.one_le_pow _ _ (by omega)
  have hk_pow : k ≤ (4 * n + 4) ^ k :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) k)
  have hL0' : sL0 ≤ (4 * n + 4) ^ k * (10 * (k + 1) * (2 * n + 2) + 60) := by
    have hNsM : nNs * (2 * n + 1 + 1) ≤ k * (2 * n + 2) := Nat.mul_le_mul_right _ hNs_len
    have hP2 : nP ≤ k * (2 * n + 2) := hP_len.trans (Nat.mul_le_mul_left k (by omega))
    refine hsz0.trans (Nat.mul_le_mul hpow_le ?_)
    nlinarith only [hNsM, hP2]
  have hstep_le : nBs * (1 + nBs + 0 + sFlat + sSide) ≤
      (4 * n + 4) ^ k * (4 * (k + 1) * (2 * n + 2)) := by
    refine Nat.mul_le_mul (hBs_len.trans hk_pow) ?_
    have h1 : sFlat ≤ k * (2 * n + 2) := hsFlat.trans (Nat.mul_le_mul_left k (by omega))
    nlinarith only [hBs_len, h1, hsSide]
  have hgoal_le : sGoal ≤ (4 * n + 4) ^ k * (2 * (k + 1) * (2 * n + 2) + 2) :=
    (by nlinarith only [hsGoal] : sGoal ≤ 2 * (k + 1) * (2 * n + 2) + 2).trans
      (Nat.le_mul_of_pos_left _ hpow1)
  have hcomb : (4 * n + 4) ^ k * (10 * (k + 1) * (2 * n + 2) + 60) +
      (4 * n + 4) ^ k * (4 * (k + 1) * (2 * n + 2)) +
      (4 * n + 4) ^ k * (2 * (k + 1) * (2 * n + 2) + 2) ≤
      (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    have heq : 10 * (k + 1) * (2 * n + 2) + 4 * (k + 1) * (2 * n + 2) +
        2 * (k + 1) * (2 * n + 2) = 16 * (k + 1) * (2 * n + 2) := by ring
    omega
  linarith only [hL0', hstep_le, hgoal_le, hsz1, hcomb]

private theorem flatten_length_le_mul {α : Type*} (M : ℕ) (ls : List (List α))
    (hls : ∀ l ∈ ls, l.length ≤ M) : ls.flatten.length ≤ ls.length * M := by
  induction ls with
  | nil => simp
  | cons l t ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have hl := hls l (List.mem_cons_self ..)
    have ht := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
    omega

private theorem dm_derives_clause_of_choice {E : Type*} {n k : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1)
    (c0 : Clause E) (hc0_len : c0.length ≤ k)
    (hchoice :
      let posE : List E := (c0.filter fun l => l.2).map Prod.fst
      let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
      let P : List (CountEdge (2 * n + 1)) := (posE.map edgeList).flatten
      let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
      ∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns → CountTwoBlocked P ([] ++ choice)) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c0) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  intro g
  let posE : List E := (c0.filter fun l => l.2).map Prod.fst
  let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
  let Bs : List (List (DMFormula (CountEdge (2 * n + 1)))) :=
    posE.map fun e => (edgeList e).map fun x => .lit x true
  let P : List (CountEdge (2 * n + 1)) := (posE.map edgeList).flatten
  let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
  have hneg_k : negE.length ≤ k :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans hc0_len)
  have hpos_k : posE.length ≤ k :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans hc0_len)
  have hNs_len : Ns.length ≤ k := (List.length_map _).trans_le hneg_k
  have hBs_len : Bs.length ≤ k := (List.length_map _).trans_le hpos_k
  have hP_len : P.length ≤ k * (2 * n + 1) := by
    have h2 := flatten_length_le_mul (2 * n + 1) (posE.map edgeList) fun l hl => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hl
      exact hlen e
    rw [List.length_map] at h2
    exact h2.trans (Nat.mul_le_mul_right _ hpos_k)
  obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := dm_derives_and_or P Ns [] (M := 2 * n + 1)
    (fun ls hls => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hls
      exact hlen e) hchoice
  have hP_flat : Bs.flatten = P.map (fun x => DMFormula.lit x true) := by
    simp only [Bs, P, List.map_flatten, List.map_map, Function.comp_def]
  let side := Ns.map (fun ls => DMFormula.and (ls.map fun x => DMFormula.lit x false))
  have hside_dep : ∀ x ∈ side, x.depth ≤ 1 := fun x hx => by
    obtain ⟨ls, _, rfl⟩ := List.mem_map.mp hx
    exact dm_depth_and_map_lit_le_one ls false
  have hmem0' : DMFormula.or ([] ++ Bs.flatten ++ side) ∈ L0 := by
    simpa only [List.nil_append, List.map_nil, List.append_nil, hP_flat] using hmem0
  obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := dm_unmerge_orBlocks side hside_dep Bs []
    (fun _ h => by cases h)
    (fun B hB x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hB
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      simp)
    L0 hL0 hmem0' hdep0
  let goal := dmSubst g (DMFormula.ofClause c0)
  have hfinal : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (goal :: L1) := by
    rw [show goal = dmSubst g (DMFormula.ofClause c0) from rfl, DMFormula.ofClause, dmSubst]
    exact .weaken hL1 hmem1 (dm_tseitin_weaken_subset edgeList c0)
  have hdep_goal : goal.depth ≤ 2 := depth_dmSubst_ofClause_le_two edgeList c0
  refine ⟨goal :: L1, hfinal, List.mem_cons_self ..,
    fun f hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hdep_goal) (hdep1 f), ?_⟩
  have hBs_flat_sub : (Bs.flatten.map DMFormula.subSize).sum ≤ k * (2 * n + 1) := by
    rw [hP_flat, List.map_map, sum_map_subSize_lit]
    exact hP_len
  have hside_sub : (side.map DMFormula.subSize).sum ≤ k * (2 * n + 2) :=
    (sum_map_subSize_and_neg edgeList hlen negE).trans (Nat.mul_le_mul_right _ hneg_k)
  have hgoal_sub : goal.subSize ≤ 1 + k * (2 * n + 2) :=
    (subSize_dmSubst_ofClause_le edgeList hlen c0).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0_len) 1)
  change goal.subSize + PHP.DMFrege.proofSize L1 ≤ _
  simpa only [List.length_nil, List.map_nil, List.sum_nil] using
    dm_tseitin_size_arith hBs_len hNs_len hP_len hBs_flat_sub hside_sub hgoal_sub hsz0 hsz1

private theorem forall2_mem_of_mem {α : Type*} {xs : List α} {ys : List (List α)}
    (h : List.Forall₂ (· ∈ ·) xs ys) {s : List α} (hs : s ∈ ys) : ∃ a ∈ xs, a ∈ s := by
  induction h with
  | nil => cases hs
  | @cons a ls ch rest ha _ ih =>
    rcases List.mem_cons.mp hs with rfl | hm
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨a', ha', ha's⟩ := ih hm
      exact ⟨a', List.mem_cons_of_mem _ ha', ha's⟩

private theorem evalList_eq_of_choice_not_blocked {E V : Type*} [Fintype E]
    [DecidableEq V] {n : ℕ}
    (ends : E → Sym2 V) (edgeList : E → List (CountEdge (2 * n + 1)))
    (v : V) (y : E → Bool) (choice : List (CountEdge (2 * n + 1)))
    (hch : List.Forall₂ (· ∈ ·) choice
      (((Clause.exclude (Multigraph.incidence ends v) y).filter fun l => !l.2).map Prod.fst
        |>.map edgeList))
    (hnoA : ∀ a ∈ choice,
      a ∉ (((Clause.exclude (Multigraph.incidence ends v) y).filter fun l => l.2).map Prod.fst
        |>.map edgeList).flatten) :
    ∀ e ∈ Multigraph.incidence ends v,
      evalList (fun x => decide (x ∈ choice)) (edgeList e) = y e := by
  intro e he
  set c0 := Clause.exclude (Multigraph.incidence ends v) y
  cases hye : y e
  · have hmem_c0 : (e, true) ∈ c0 := Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩
    have hmem_pos : e ∈ (c0.filter fun l => l.2).map Prod.fst :=
      List.mem_map.mpr ⟨(e, true), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
    rw [evalList, Bool.eq_false_iff]
    intro hany
    obtain ⟨a, hae, hsa⟩ := List.any_eq_true.mp hany
    simp only [decide_eq_true_eq] at hsa
    exact hnoA a hsa (List.mem_flatten.mpr ⟨edgeList e, List.mem_map_of_mem hmem_pos, hae⟩)
  · have hmem_c0 : (e, false) ∈ c0 := Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩
    have hmem_neg : e ∈ (c0.filter fun l => !l.2).map Prod.fst :=
      List.mem_map.mpr ⟨(e, false), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
    obtain ⟨a, ha_ch, ha_e⟩ := forall2_mem_of_mem hch (List.mem_map_of_mem hmem_neg)
    exact List.any_eq_true.mpr ⟨a, ha_e, by simp [ha_ch]⟩

/-- Routing specification for transferring `Count₂(2n + 1)` bounded-depth `DMFrege` lower bounds to
a bounded-degree Tseitin CNF family `CNF.tseitinFormula (ends n) (χ n)`. -/
structure RoutingSpec (E V : ℕ → Type) [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] where
  /-- Constant vertex degree bound `k`. -/
  k : ℕ
  /-- Constant quadratic vertex-count factor `vertexConst`. -/
  vertexConst : ℕ
  /-- Multigraph endpoint map at parameter `n`. -/
  ends : ∀ n, E n → Sym2 (V n)
  /-- Vertex parity charge map at parameter `n`. -/
  χ : ∀ n, V n → Bool
  /-- Edge-list assignment routing each Tseitin variable into `CountEdge (2 * n + 1)`. -/
  edgeList : ∀ n, E n → List (CountEdge (2 * n + 1))
  /-- Quadratic bound on vertex count. -/
  hcardV : ∀ n, Fintype.card (V n) ≤ vertexConst * (2 * n + 1) ^ 2
  /-- Constant degree bound `≤ k`. -/
  hdeg : ∀ n v, #(Multigraph.incidence (ends n) v) ≤ k
  /-- Each routed edge list has length at most `2 * n + 1`. -/
  hlen : ∀ n e, (edgeList n e).length ≤ 2 * n + 1
  /-- Diagonal coverage and matching-parity property. -/
  hpar : ∀ n (σ : CountEdge (2 * n + 1) → Bool), IsMatching σ → ∀ v : V n,
    (χ n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (ends n) v, countEdgeOfNe u w h ∈ edgeList n e) ∧
    ((χ n v = true → ∃ e ∈ Multigraph.incidence (ends n) v, evalList σ (edgeList n e) = true) →
      parityOn (Multigraph.incidence (ends n) v) (fun e => evalList σ (edgeList n e)) = χ n v)

/-- Generic depth-2 `DMFrege` derivation of a single substituted Tseitin clause from
`countTwoHypotheses n` for any `RoutingSpec`. -/
private theorem dm_derives_tseitin_clause {E V : ℕ → Type} [∀ n, DecidableEq (E n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) (n : ℕ)
    {c : Clause (E n)} (hc : c ∈ CNF.tseitinFormula (spec.ends n) (spec.χ n)) :
    let g : E n → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((spec.edgeList n e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64) := by
  intro g
  obtain ⟨v, hcv⟩ := CNF.mem_tseitinFormula.mp hc
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hcv
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hA_sub, hA_ne⟩ := hA
  set y : E n → Bool := fun e => decide (e ∈ A)
  set c0 := Clause.exclude (Multigraph.incidence (spec.ends n) v) y
  have hc0_len : c0.length ≤ spec.k := by
    rw [Clause.length_exclude]
    exact spec.hdeg n v
  refine dm_derives_clause_of_choice (spec.edgeList n) (spec.hlen n) c0 hc0_len ?_
  intro posE negE P Ns choice hch
  by_contra hnot
  simp only [CountTwoBlocked, List.nil_append] at hnot
  push Not at hnot
  obtain ⟨hnoA, hnoB, hnoC⟩ := hnot
  let σ : CountEdge (2 * n + 1) → Bool := fun x => decide (x ∈ choice)
  have hatMost : IsMatching σ := by
    intro u e₁ e₂ h1 h2 hne ⟨hs1, hs2⟩
    simp only [σ, decide_eq_true_eq] at hs1 hs2
    rcases h2 with h2 | h2
    · exact (hnoB e₁ hs1 e₂ hs2 hne u h1).1 h2
    · exact (hnoB e₁ hs1 e₂ hs2 hne u h1).2 h2
  have hagree := evalList_eq_of_choice_not_blocked (spec.ends n) (spec.edgeList n) v y choice hch
    fun a ha => hnoA a ha
  obtain ⟨hcov, hpar_v⟩ := spec.hpar n σ hatMost v
  by_cases hχv : spec.χ n v = true
  · by_cases hneg_empty : ∀ e ∈ Multigraph.incidence (spec.ends n) v, y e = false
    · obtain ⟨u, hu⟩ := hcov hχv
      obtain ⟨w, hne_uw, hnotP⟩ := hnoC u
      obtain ⟨e, he_inc, he_mem⟩ := hu w hne_uw
      have hmem_c0 : (e, true) ∈ c0 :=
        Clause.mem_exclude.mpr ⟨he_inc, by simp [hneg_empty e he_inc]⟩
      have hmem_pos : e ∈ posE :=
        List.mem_map.mpr ⟨(e, true), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
      exact hnotP (List.mem_flatten.mpr ⟨spec.edgeList n e, List.mem_map_of_mem hmem_pos, he_mem⟩)
    · push Not at hneg_empty
      obtain ⟨e₀, he₀, hye₀⟩ := hneg_empty
      have hye₀_t : y e₀ = true := by cases h : y e₀ <;> simp_all
      have hev : evalList σ (spec.edgeList n e₀) = true := (hagree e₀ he₀).trans hye₀_t
      have hpar_eq := hpar_v (fun _ => ⟨e₀, he₀, hev⟩)
      rw [parityOn_congr hagree] at hpar_eq
      exact hA_ne hpar_eq
  · have hpar_eq := hpar_v (fun h => absurd h hχv)
    rw [parityOn_congr hagree] at hpar_eq
    exact hA_ne hpar_eq

/-- Arithmetic helper: if `2 ^ (2 * s) ≤ P(n) + M(n) * S` and `P(n) + M(n) < 2 ^ s`, then
`2 ^ s ≤ S`. -/
private theorem two_pow_half_le_of_poly_mul_add {s P M S : ℕ}
    (h1 : 2 ^ (2 * s) ≤ P + M * S) (h2 : P + M < 2 ^ s) : 2 ^ s ≤ S := by
  by_contra hlt
  push Not at hlt
  have hsq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hPT : P ≤ P * 2 ^ s := Nat.le_mul_of_pos_right P hpos
  have hMS : M * S ≤ M * 2 ^ s := Nat.mul_le_mul_left M hlt.le
  have hbound : P + M * S < 2 ^ s * 2 ^ s :=
    calc P + M * S
        ≤ P * 2 ^ s + M * 2 ^ s := Nat.add_le_add hPT hMS
      _ = (P + M) * 2 ^ s := (Nat.add_mul P M (2 ^ s)).symm
      _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_right h2 hpos
  omega

private theorem dm_tseitin_routing_poly_bound {E V : ℕ → Type} [∀ n, DecidableEq (E n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) {d n sLpre : ℕ}
    (hn_c : spec.vertexConst * 16 ^ spec.k * 1000 * (spec.k + 1) + 100 ≤ n) (hn8 : 8 ≤ n)
    (hdom : n ^ ((spec.k + 5) + 2) < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512))
    (hpre_sz : sLpre ≤ (CNF.tseitinFormula (spec.ends n) (spec.χ n)).length *
      ((4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64))) :
    sLpre + (2 * n + 2) < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) := by
  let degP : ℕ := spec.k + 5
  let coeffP : ℕ := spec.vertexConst * 16 ^ spec.k * 1000 * (spec.k + 1) + 100
  have hlen_cnf : (CNF.tseitinFormula (spec.ends n) (spec.χ n)).length ≤
      spec.vertexConst * (2 * n + 1) ^ 2 * 2 ^ spec.k :=
    (CNF.length_tseitinFormula_le (spec.hdeg n)).trans (Nat.mul_le_mul_right _ (spec.hcardV n))
  have h48 : (4 * n + 4) ^ spec.k ≤ 8 ^ spec.k * n ^ spec.k :=
    (Nat.pow_le_pow_left (by omega) spec.k).trans_eq (Nat.mul_pow 8 n spec.k)
  have hpre_bound : sLpre ≤
      spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) * n ^ (spec.k + 3) := by
    calc sLpre
        ≤ (spec.vertexConst * (2 * n + 1) ^ 2 * 2 ^ spec.k) *
            ((4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64)) :=
          hpre_sz.trans (Nat.mul_le_mul_right _ hlen_cnf)
      _ ≤ (spec.vertexConst * (9 * n ^ 2) * 2 ^ spec.k) *
            ((8 ^ spec.k * n ^ spec.k) * (32 * (spec.k + 1) * (3 * n))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith)))
            (Nat.mul_le_mul h48 (by nlinarith))
      _ = spec.vertexConst * (2 * 8) ^ spec.k * 864 * (spec.k + 1) * (n ^ spec.k * n ^ 3) := by
          rw [Nat.mul_pow]
          ring
      _ ≤ spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) * n ^ (spec.k + 3) := by
          rw [← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (by decide)))
  have h2n_le : 2 * n + 2 ≤ 3 * n ^ (spec.k + 3) := by
    have := Nat.le_self_pow (by omega : spec.k + 3 ≠ 0) n
    omega
  have h1' : spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) + 3 ≤ coeffP := by
    dsimp only [coeffP]
    have h9 : 900 * (spec.vertexConst * 16 ^ spec.k * (spec.k + 1)) ≤
        1000 * (spec.vertexConst * 16 ^ spec.k * (spec.k + 1)) :=
      Nat.mul_le_mul_right _ (by decide)
    linarith only [h9]
  have hsum_le : sLpre + (2 * n + 2) ≤ n ^ (degP + 2) :=
    calc sLpre + (2 * n + 2)
        ≤ (spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) + 3) * n ^ (spec.k + 3) := by
          simpa only [Nat.add_mul] using Nat.add_le_add hpre_bound h2n_le
      _ ≤ coeffP * n ^ (spec.k + 3) := Nat.mul_le_mul_right _ h1'
      _ ≤ n * n ^ (spec.k + 3) := Nat.mul_le_mul_right _ hn_c
      _ = n ^ (spec.k + 4) := by rw [← pow_succ']
      _ ≤ n ^ (degP + 2) := Nat.pow_le_pow_right (by omega) (by
          dsimp only [degP]
          omega)
  exact lt_of_le_of_lt hsum_le hdom

/-- Generic `DMFrege` stretched-exponential lower bound transfer from `Count₂(2n + 1)` to any
bounded-degree Tseitin CNF admitting a diagonal L-routing `RoutingSpec`. -/
theorem dm_tseitin_lb_of_routing {E V : ℕ → Type} [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (E n)),
      PHP.DMFrege.IsProof ((CNF.tseitinFormula (spec.ends n) (spec.χ n)).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L := by
  let degP : ℕ := spec.k + 5
  let coeffP : ℕ := spec.vertexConst * 16 ^ spec.k * 1000 * (spec.k + 1) + 100
  obtain ⟨n₁, hn₁, hdom⟩ := Frege.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + 2) (degP + 2)
  refine ⟨max n₁ (max (256 ^ (2 * 4 ^ (d + 2))) (max coeffP 8)), fun n hn L hL hbot hdep => ?_⟩
  obtain ⟨hn1, hn_256, hn_c, hn8⟩ :
      n₁ ≤ n ∧ 256 ^ (2 * 4 ^ (d + 2)) ≤ n ∧ coeffP ≤ n ∧ 8 ≤ n := by
    simpa only [max_le_iff] using hn
  let g : E n → DMFormula (CountEdge (2 * n + 1)) :=
    fun e => .or ((spec.edgeList n e).map fun x => .lit x true)
  have hg_dep : ∀ e, (g e).depth ≤ 1 := fun e =>
    DMFormula.depth_or_le fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp
  have hg_sub : ∀ e, (g e).subSize ≤ 2 * n + 2 := fun e => by
    simp only [g, DMFormula.subSize_or, List.map_map, sum_map_subSize_lit]
    have := spec.hlen n e
    omega
  obtain ⟨Lpre, hLpre, hpre_mem, hpre_dep, hpre_sz⟩ := dmProof_combine_list
    (fun c => dmSubst g (DMFormula.ofClause c)) (CNF.tseitinFormula (spec.ends n) (spec.χ n))
    fun c hc => dm_derives_tseitin_clause spec n hc
  have hcomb : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n)
      (L.map (dmSubst g) ++ Lpre) :=
    dmProof_cut_or_hyps (dmProof_subst g hL) hLpre
      (fun δ hδ => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hδ
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
        exact ⟨_, by rw [DMFormula.ofClause, dmSubst]⟩)
      (fun δ hδ => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hδ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        exact hpre_mem c hc)
  have hbot' : DMFormula.or [] ∈ L.map (dmSubst g) ++ Lpre := by
    have hm := List.mem_map_of_mem (f := dmSubst g) hbot
    rw [dmSubst, List.map_nil] at hm
    exact List.mem_append_left _ hm
  have hdep' : ∀ f ∈ L.map (dmSubst g) ++ Lpre, f.depth ≤ d + 2 := fun f hf => by
    rcases List.mem_append.mp hf with hm | hp
    · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hm
      have := hdep f₀ hf₀
      exact (depth_dmSubst_le g 1 hg_dep f₀).trans (by omega)
    · exact (hpre_dep f hp).trans (by omega)
  have hlb := CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation hcomb hbot' hdep' hn_256
  have hsz_comb : PHP.DMFrege.proofSize (L.map (dmSubst g) ++ Lpre) ≤
      PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L := by
    rw [PHP.DMFrege.proofSize_append]
    have hs := dmProofSize_map_dmSubst_le g (M := 2 * n + 2) (by omega) hg_sub L
    omega
  set s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512
  have h1 : 2 ^ (2 * s) ≤ PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L :=
    (Nat.pow_le_pow_right (by decide) (by
      dsimp only [s]
      omega)).trans (hlb.trans hsz_comb)
  have hpoly := dm_tseitin_routing_poly_bound spec hn_c hn8 (hdom n hn1) hpre_sz
  exact two_pow_half_le_of_poly_mul_add h1 hpoly

end Cslib.Logic.PL.Tseitin
