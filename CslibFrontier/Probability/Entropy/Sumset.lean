/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Submodular
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Madiman's Sumset Entropy Submodularity

Formalizes Madiman's sumset entropy submodularity inequality [Madiman2008] over any finite
additive commutative group:

* `Cslib.Probability.PMF.entropy_add_three_le`: for independent `X ~ p`, `Y ~ q`, `Z ~ r`,
  `H(X + Y + Z) + H(X) ≤ H(X + Y) + H(X + Z)`.
* `Cslib.Probability.PMF.isSubmodular_entropy_sum_pi`: for independent coordinates `Xᵢ ~ p i`,
  the subset-sum entropy `S ↦ H(∑ i ∈ S, Xᵢ)` satisfies `IsSubmodular`.

## Main results

* `Cslib.Probability.PMF.entropy_add_three_le`
* `Cslib.Probability.PMF.isSubmodular_entropy_sum_pi`

## References

* [M. Madiman, *On the Entropy of Sums*][Madiman2008].
-/

public section

open _root_.Finset Cslib.Algorithms.Lean.Submodular
open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

private theorem entropy_add_three_triple {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + y, x + z)) =
      entropy p + entropy q + entropy r := by
  intro ν
  have hXYZ : entropy ν = entropy p + entropy q + entropy r := by
    have hprod : ν = p.bind fun x => (q.bind fun y => r.map (y, ·)).map (x, ·) := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hprod, entropy_prod, entropy_prod]
    ring
  have hinj : Function.Injective
      (fun t : G × G × G => (t.1 + t.2.1 + t.2.2, t.1 + t.2.1, t.1 + t.2.2)) := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hsum, h12, h13⟩
    have hz : z₁ = z₂ := by
      simpa [add_sub_cancel_left] using congrArg₂ (· - ·) hsum h12
    have hy : y₁ = y₂ := by
      have hsub := congrArg₂ (· - ·) hsum h13
      have hx1 : x₁ + y₁ + z₁ - (x₁ + z₁) = y₁ := by abel
      have hx2 : x₂ + y₂ + z₂ - (x₂ + z₂) = y₂ := by abel
      rwa [hx1, hx2] at hsub
    have hx : x₁ = x₂ := by
      simpa [hy, add_sub_cancel_right] using congrArg (· - y₁) h12
    exact Prod.ext hx (Prod.ext hy hz)
  rw [entropy_map_of_injective ν hinj, hXYZ]

private theorem entropy_add_three_pair_left {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + y)) =
      entropy (ν.map fun (x, y, _) => x + y) + entropy r := by
  intro ν
  have hbij : entropy (ν.map fun (x, y, z) => (x + y + z, x + y)) =
      entropy (ν.map fun (x, y, z) => (x + y, z)) := by
    refine entropy_map_eq_of_eq_iff ν _ _ fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, h12⟩
      refine ⟨h12, ?_⟩
      simpa [add_sub_cancel_left] using congrArg₂ (· - ·) hsum h12
    · rintro ⟨h12, rfl⟩
      exact ⟨congrArg (· + z₁) h12, h12⟩
  have hind : ν.map (fun (x, y, z) => (x + y, z)) =
      (ν.map fun (x, y, _) => x + y).bind fun u => r.map (u, ·) := by
    dsimp only [ν]
    pmf_swap
  rw [hbij, hind, entropy_prod]

private theorem entropy_add_three_pair_right {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + z)) =
      entropy (ν.map fun (x, _, z) => x + z) + entropy q := by
  intro ν
  let ν' := p.bind fun x => r.bind fun z => q.map fun y => (x, z, y)
  have h1 : ν.map (fun (x, y, z) => (x + y + z, x + z)) =
      ν'.map (fun (x, z, y) => (x + z + y, x + z)) := by
    dsimp only [ν, ν']
    have hcomm : ((fun (x, y, z) => (x + y + z, x + z)) : G × G × G → G × G) =
        fun (x, y, z) => (x + z + y, x + z) := funext fun ⟨x, y, z⟩ => by
      simp [add_right_comm]
    rw [hcomm]
    pmf_swap
  have h2 : ν.map (fun (x, _, z) => x + z) = ν'.map (fun (x, z, _) => x + z) := by
    dsimp only [ν, ν']
    pmf_swap
  rw [h1, h2]
  exact entropy_add_three_pair_left p r q

/-- **Madiman's sumset entropy submodularity** [Madiman2008] over any finite additive commutative
group: for independent `X ~ p`, `Y ~ q`, `Z ~ r`,
`H(X + Y + Z) + H(X) ≤ H(X + Y) + H(X + Z)`. -/
theorem entropy_add_three_le {G : Type*} [AddCommGroup G] [Finite G] (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => x + y + z) + entropy p ≤
      entropy (ν.map fun (x, y, _) => x + y) + entropy (ν.map fun (x, _, z) => x + z) := by
  intro ν
  have htri := entropy_triple_add_le ν
    (fun (x, y, z) => x + y + z) (fun (x, y, _) => x + y) (fun (x, _, z) => x + z)
  have eABC : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω,
      (fun (x, y, _) => x + y) ω, (fun (x, _, z) => x + z) ω)) =
      fun (x, y, z) => (x + y + z, x + y, x + z) := funext fun ⟨_, _, _⟩ => rfl
  have eAB : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω, (fun (x, y, _) => x + y) ω)) =
      fun (x, y, z) => (x + y + z, x + y) := funext fun ⟨_, _, _⟩ => rfl
  have eAC : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω, (fun (x, _, z) => x + z) ω)) =
      fun (x, y, z) => (x + y + z, x + z) := funext fun ⟨_, _, _⟩ => rfl
  rw [eABC, eAB, eAC] at htri
  have h123 := entropy_add_three_triple p q r
  have hAB := entropy_add_three_pair_left p q r
  have hAC := entropy_add_three_pair_right p q r
  linarith

private theorem pi_map_disjoint_fun {ι α' β' : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) {A B : Finset ι} (hdisj : Disjoint A B)
    (f : (∀ i : ↥A, α i) → α') (g : (∀ i : ↥B, α i) → β') :
    (PMF.pi p).map (fun x => (f (A.restrict x), g (B.restrict x))) =
      ((PMF.pi p).map fun x => f (A.restrict x)).bind fun a =>
        ((PMF.pi p).map fun x => g (B.restrict x)).map (a, ·) := by
  classical
  have hdisj_prod : (PMF.pi p).map (fun x => (A.restrict x, B.restrict x)) =
      ((PMF.pi p).map A.restrict).bind fun a => ((PMF.pi p).map B.restrict).map (a, ·) := by
    let inj : ↥B → {i : ι // i ∉ A} := fun j => ⟨j.val, Finset.disjoint_right.mp hdisj j.property⟩
    have hinj : Function.Injective inj :=
      fun _ _ h => Subtype.ext (congrArg (fun x : {i : ι // i ∉ A} => x.val) h)
    let proj : (∀ i : {i // i ∉ A}, α i) → (∀ j : ↥B, α j) := fun b j => b (inj j)
    have hsplit := congrArg (PMF.map (Prod.map id proj))
      (pi_map_piEquivPiSubtypeProd (· ∈ A) p)
    have hL : ((PMF.pi p).map (Equiv.piEquivPiSubtypeProd (· ∈ A) α)).map (Prod.map id proj) =
        (PMF.pi p).map (fun x => (A.restrict x, B.restrict x)) := by
      rw [PMF.map_comp]
      rfl
    have hproj : (PMF.pi fun i : {i // i ∉ A} => p i.val).map proj =
        PMF.pi fun j : ↥B => p j.val :=
      pi_map_comp_injective (fun i : {i // i ∉ A} => p i.val) hinj
    have hA : (PMF.pi p).map A.restrict =
        @PMF.pi ↥A (Subtype.fintype (· ∈ A)) _ _ (fun i => p i.val) :=
      pi_map_restrict (· ∈ A) p
    have hB : (PMF.pi p).map B.restrict = PMF.pi fun j : ↥B => p j.val := by
      have h' := pi_map_restrict (· ∈ B) p
      have hf : Subtype.fintype (· ∈ B) = Finset.Subtype.fintype B := Subsingleton.elim _ _
      rw [hf] at h'
      exact h'
    rw [hL] at hsplit
    rw [hsplit, hA, hB, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    have hcomp : ((PMF.pi fun i : {i // i ∉ A} => p i.val).map (a, ·)).map (Prod.map id proj) =
        ((PMF.pi fun i : {i // i ∉ A} => p i.val).map proj).map (a, ·) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hcomp, hproj]
  have h1 := congrArg (PMF.map (Prod.map f g)) hdisj_prod
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply] at h1
  simpa only [PMF.bind_map, PMF.map_comp, Function.comp_def] using h1

private theorem pi_map_tri_sum {ι G : Type*} [Fintype ι]
    [AddCommGroup G] [Finite G] (p : ι → PMF G) (A B C : Finset ι)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let qA := (PMF.pi p).map fun x : ι → G => ∑ i ∈ A, x i
    let qB := (PMF.pi p).map fun x : ι → G => ∑ i ∈ B, x i
    let qC := (PMF.pi p).map fun x : ι → G => ∑ i ∈ C, x i
    (PMF.pi p).map (fun x : ι → G => (∑ i ∈ A, x i, ∑ i ∈ B, x i, ∑ i ∈ C, x i)) =
      qA.bind fun a => qB.bind fun b => qC.map fun c => (a, b, c) := by
  classical
  intro qA qB qC
  let fSum (S : Finset ι) (z : ↥S → G) : G := ∑ i : ↥S, z i
  have hfSum (S : Finset ι) (x : ι → G) : fSum S (S.restrict x) = ∑ i ∈ S, x i :=
    Finset.sum_coe_sort S x
  let gBC (z : ↥(B ∪ C) → G) : G × G :=
    (fSum B (fun i => z ⟨i.val, Finset.mem_union_left C i.property⟩),
     fSum C (fun i => z ⟨i.val, Finset.mem_union_right B i.property⟩))
  have h1 := pi_map_disjoint_fun p (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩) (fSum A) gBC
  have h2 := pi_map_disjoint_fun p hBC (fSum B) (fSum C)
  have hEq1 : (fun x : ι → G => (fSum A (A.restrict x), gBC ((B ∪ C).restrict x))) =
      fun x => (∑ i ∈ A, x i, ∑ i ∈ B, x i, ∑ i ∈ C, x i) :=
    funext fun x => Prod.ext (hfSum A x) (Prod.ext (hfSum B x) (hfSum C x))
  have hEqA : (fun x : ι → G => fSum A (A.restrict x)) = fun x => ∑ i ∈ A, x i :=
    funext (hfSum A)
  have hEqBC : (fun x : ι → G => gBC ((B ∪ C).restrict x)) =
      fun x => (fSum B (B.restrict x), fSum C (C.restrict x)) := rfl
  have hEqB : (fun x : ι → G => fSum B (B.restrict x)) = fun x => ∑ i ∈ B, x i :=
    funext (hfSum B)
  have hEqC : (fun x : ι → G => fSum C (C.restrict x)) = fun x => ∑ i ∈ C, x i :=
    funext (hfSum C)
  rw [hEq1, hEqA, hEqBC, h2, hEqB, hEqC] at h1
  rw [h1]
  pmf_swap

/-- **Madiman's sumset submodularity on `Finset ι`** [Madiman2008] (for `𝔽₂ⁿ` and finite abelian
groups): for independent `Xᵢ ~ p i`, the subset-sum entropy `S ↦ H(∑ i ∈ S, Xᵢ)` is submodular. -/
theorem isSubmodular_entropy_sum_pi {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [Finite G] (p : ι → PMF G) :
    IsSubmodular (fun S : Finset ι => entropy ((PMF.pi p).map fun x => ∑ i ∈ S, x i)) := by
  intro S T
  let qC := (PMF.pi p).map fun x : ι → G => ∑ i ∈ S ∩ T, x i
  let qA := (PMF.pi p).map fun x : ι → G => ∑ i ∈ S \ T, x i
  let qB := (PMF.pi p).map fun x : ι → G => ∑ i ∈ T \ S, x i
  have htri := entropy_add_three_le qC qA qB
  have hdisj1 : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hdisj2 : Disjoint (S ∩ T) (T \ S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hdisj3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hlaw : (PMF.pi p).map (fun x : ι → G =>
      (∑ i ∈ S ∩ T, x i, ∑ i ∈ S \ T, x i, ∑ i ∈ T \ S, x i)) =
      qC.bind fun c => qA.bind fun a => qB.map fun b => (c, a, b) :=
    pi_map_tri_sum p (S ∩ T) (S \ T) (T \ S) hdisj1 hdisj2 hdisj3
  have hsum_S (x : ι → G) : (∑ i ∈ S ∩ T, x i) + (∑ i ∈ S \ T, x i) = ∑ i ∈ S, x i := by
    rw [← Finset.sum_union hdisj1, Finset.union_comm, Finset.sdiff_union_inter]
  have hsum_T (x : ι → G) : (∑ i ∈ S ∩ T, x i) + (∑ i ∈ T \ S, x i) = ∑ i ∈ T, x i := by
    rw [← Finset.sum_union hdisj2, Finset.union_comm, Finset.inter_comm S T,
      Finset.sdiff_union_inter]
  have hsum_union (x : ι → G) :
      (∑ i ∈ S ∩ T, x i) + (∑ i ∈ S \ T, x i) + (∑ i ∈ T \ S, x i) = ∑ i ∈ S ∪ T, x i := by
    rw [hsum_S, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have hmap_sum (f : G × G × G → G) (S' : Finset ι)
      (hf : ∀ x : ι → G,
        f (∑ i ∈ S ∩ T, x i, ∑ i ∈ S \ T, x i, ∑ i ∈ T \ S, x i) = ∑ i ∈ S', x i) :
      (qC.bind fun c => qA.bind fun a => qB.map fun b => (c, a, b)).map f =
        (PMF.pi p).map fun x => ∑ i ∈ S', x i := by
    rw [← hlaw, PMF.map_comp]
    exact congrArg (PMF.pi p).map (funext hf)
  dsimp only at htri
  rw [hmap_sum (fun (c, a, b) => c + a + b) (S ∪ T) hsum_union,
    hmap_sum (fun (c, a, _) => c + a) S hsum_S,
    hmap_sum (fun (c, _, b) => c + b) T hsum_T] at htri
  exact htri

end Cslib.Probability.PMF
