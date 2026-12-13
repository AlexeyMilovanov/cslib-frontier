/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Localization complexity of Boolean distributions

For a law on a finite set of bits, fix all marginals of order at most `k`. The law is
`IsKLocal` if it maximizes Shannon entropy in this fiber. Equivalently, one can specify any
sufficient collection of such scopes. Adding the remaining scopes only shrinks the fiber,
and the family of all scopes is finite.

## Main definitions

* `Cslib.BitString.SameMarginals` compares full marginal tables, including their zeros.
* `Cslib.BitString.IsKLocal` uses Shannon entropy in bits.
* `Cslib.BitString.LocalLift` packages a local joint law with its visible marginal.
* `Cslib.BitString.localizationComplexity` is the hidden bit minimum `Lₖ(P)`. Joint laws may
  have zeros and hidden bits may interact. The value is infinite if no lift exists.

## Main results

* `localizationComplexity_le_iff` recovers an actual lift from any finite upper bound.
* `localizationComplexity_eq_zero_iff` characterizes zero cost.
* `localizationComplexity_antitone` compares interaction orders.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], lines 392–426 of `main.tex`,
  definitions of marginal model, local distribution and localization complexity.
  The manuscript writes `LCₖ` and defines the minimum for `k ≥ 2`. We also allow smaller orders.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι κ : Type*} {k m : ℕ} {p q : PMF (ι → Bool)}

/-- Equality in law after observing any set of at most `k` coordinates. -/
@[expose] def SameMarginals (k : ℕ) (p q : PMF (ι → Bool)) : Prop :=
  ∀ s : Set ι, s.encard ≤ k → p.map s.domRestrict = q.map s.domRestrict

/-- A statistic of at most `k` bits has the same law under both distributions. -/
theorem SameMarginals.map_eq {β : Type*} (h : SameMarginals k p q)
    {s : Set ι} (hs : s.encard ≤ k) {f : (ι → Bool) → β} (hf : DependsOn f s) :
    p.map f = q.map f := by
  let : Nonempty β := ⟨f fun _ => false⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  rw [← PMF.map_comp, ← PMF.map_comp, h s hs]

/-- Pulling back the coordinates, even with repetitions, preserves marginal agreement. -/
theorem SameMarginals.comp (h : SameMarginals k p q) (u : κ → ι) :
    SameMarginals k (p.map fun x => x ∘ u) (q.map fun x => x ∘ u) := by
  intro s hs
  rw [PMF.map_comp, PMF.map_comp]
  apply h.map_eq ((Set.encard_image_le u s).trans hs)
  exact fun _ _ hxy => funext fun i => hxy (u i) ⟨i, i.property, rfl⟩

/-- Local marginals determine the expectation of every local real score. -/
theorem SameMarginals.sum_eq [Fintype ι] [DecidableEq ι] (h : SameMarginals k p q)
    {s : Set ι} (hs : s.encard ≤ k) {f : (ι → Bool) → ℝ} (hf : DependsOn f s) :
    ∑ x, (p x).toReal * f x = ∑ x, (q x).toReal * f x := by
  classical
  let := Fintype.ofFinite s
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  simp only [Function.comp_apply]
  rw [← sum_map_mul p s.domRestrict g, ← sum_map_mul q s.domRestrict g, h s hs]

/-- Every supported pattern on at most `k` sites occurs in the other law. -/
theorem SameMarginals.exists_eqOn (h : SameMarginals k p q) {s : Set ι} (hs : s.encard ≤ k)
    {x : ι → Bool} (hx : x ∈ q.support) : ∃ y ∈ p.support, Set.EqOn y x s := by
  have hm : s.domRestrict x ∈ (p.map s.domRestrict).support := by
    rw [h s hs, PMF.support_map]
    exact ⟨x, hx, rfl⟩
  rw [PMF.support_map] at hm
  obtain ⟨y, hy, he⟩ := hm
  exact ⟨y, hy, fun i hi => congrFun he ⟨i, hi⟩⟩

variable [Finite ι]

/-- `p` maximizes entropy among laws with its marginals up to order `k`. -/
@[expose] def IsKLocal (k : ℕ) (p : PMF (ι → Bool)) : Prop :=
  ∀ q, SameMarginals k p q → entropy q ≤ entropy p

/-- A larger order imposes more constraints on competitors. -/
theorem IsKLocal.mono (hp : IsKLocal k p) (hkm : k ≤ m) : IsKLocal m p :=
  fun q h => hp q fun s hs => h s (hs.trans (Nat.cast_le.mpr hkm))

/-- Observing the full assignment determines the law. -/
theorem isKLocal_of_card_le (hk : Nat.card ι ≤ k) (p : PMF (ι → Bool)) : IsKLocal k p := by
  intro q h
  have he := h.map_eq (s := Set.univ) (by
    rw [← Set.coe_ncard_eq_encard, Set.ncard_univ]
    exact Nat.cast_le.mpr hk) (dependsOn_univ id)
  rw [PMF.map_id, PMF.map_id] at he
  exact (congrArg entropy he).ge

-- A fixed bit is local at order one. At order zero a fair bit beats it.
private example : ¬ IsKLocal 0 (PMF.pure (fun _ : Unit => true)) := by
  intro hp
  have h := hp (uniformOfFintype (Unit → Bool)) (by
    intro s hs
    have he : s = ∅ := Set.encard_eq_zero.mp (by simpa using hs)
    subst s
    have hconst : (∅ : Set Unit).domRestrict (π := fun _ => Bool) =
        Function.const (Unit → Bool) (fun _ => false) := by
      funext x i
      exact i.property.elim
    rw [hconst, PMF.map_const, PMF.map_const])
  have h' : (1 : ℝ) ≤ 0 := by simpa using h
  exact one_pos.not_ge h'

/-- Locality is invariant under renaming coordinates. -/
theorem IsKLocal.reindex [Finite κ] (hp : IsKLocal k p) (e : κ ≃ ι) :
    IsKLocal k (p.map fun x => x ∘ e) := by
  intro q h
  have h' := h.comp e.symm
  rw [PMF.map_comp, show (fun x : κ → Bool => x ∘ e.symm) ∘
      (fun x : ι → Bool => x ∘ e) = id from
    funext fun x => funext fun i => congrArg x (e.apply_symm_apply i), PMF.map_id] at h'
  have hle := hp _ h'
  have hq : Function.Injective (fun x : κ → Bool => x ∘ e.symm) :=
    (e.arrowCongr (Equiv.refl Bool)).injective
  have hp' : Function.Injective (fun x : ι → Bool => x ∘ e) :=
    (e.symm.arrowCongr (Equiv.refl Bool)).injective
  rwa [entropy_map_of_injective q hq, ← entropy_map_of_injective p hp'] at hle

/-- A local joint law extending `p`. The index type `H` names the hidden bits.
A visible word can have many extensions, and hidden bits may interact. -/
structure LocalLift (k : ℕ) (p : PMF (ι → Bool)) (H : Type*) [Finite H] where
  /-- The joint law on visible and hidden bits. -/
  joint : PMF ((ι ⊕ H) → Bool)
  /-- The entire joint law maximizes entropy for its small marginals. -/
  isKLocal : IsKLocal k joint
  /-- Forgetting the hidden coordinates recovers the prescribed law. -/
  marginal : joint.map (fun z => z ∘ Sum.inl) = p

/-- Minimum number of hidden bits in a local lift of `p`, or `⊤` if no lift exists. -/
noncomputable def localizationComplexity (k : ℕ) (p : PMF (ι → Bool)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : LocalLift k p (Fin m)), (m : ℕ∞)

/-- To prove a lower bound, prove it for the size of every lift.
This also handles an empty family of lifts. -/
theorem le_localizationComplexity_iff {c : ℕ∞} :
    c ≤ localizationComplexity k p ↔ ∀ m : ℕ, LocalLift k p (Fin m) → c ≤ m := by
  unfold localizationComplexity
  simp only [le_iInf_iff]

/-- A finite budget is feasible exactly when some lift uses at most that many bits. -/
theorem localizationComplexity_le_iff :
    localizationComplexity k p ≤ m ↔ ∃ l ≤ m, ∃ q : PMF ((ι ⊕ Fin l) → Bool),
      IsKLocal k q ∧ q.map (fun x => x ∘ Sum.inl) = p := by
  unfold localizationComplexity
  simp only [ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨l, L, hl⟩
    exact ⟨l, hl, L.joint, L.isKLocal, L.marginal⟩
  · rintro ⟨l, hl, q, hq, he⟩
    exact ⟨l, ⟨q, hq, he⟩, hl⟩

/-- A joint law with arbitrary finite hidden wire names gives a bound by their cardinality. -/
theorem IsKLocal.localizationComplexity_map_inl_le {H : Type*} [Finite H]
    {r : PMF ((ι ⊕ H) → Bool)} (hr : IsKLocal k r) :
    localizationComplexity k (r.map fun x => x ∘ Sum.inl) ≤ (Nat.card H : ℕ∞) := by
  let e := Equiv.sumCongr (Equiv.refl ι) (Finite.equivFin H).symm
  refine localizationComplexity_le_iff.mpr ⟨_, le_rfl, _, hr.reindex e, ?_⟩
  rw [PMF.map_comp]
  rfl

/-- No hidden bits are needed exactly for local laws. -/
theorem localizationComplexity_eq_zero_iff : localizationComplexity k p = 0 ↔ IsKLocal k p := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero (R := ℕ∞), localizationComplexity_le_iff]
  constructor
  · rintro ⟨l, hl, q, hq, rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero hl
    exact hq.reindex (Equiv.sumEmpty ι (Fin 0)).symm
  · intro hp
    refine ⟨0, le_rfl, _, hp.reindex (Equiv.sumEmpty ι (Fin 0)), ?_⟩
    rw [PMF.map_comp]
    exact PMF.map_id p

/-- Increasing the allowed interaction order cannot increase the hidden bit minimum. -/
theorem localizationComplexity_antitone (p : PMF (ι → Bool)) :
    Antitone (fun k => localizationComplexity k p) := by
  intro a b hab
  refine le_localizationComplexity_iff.mpr fun l L => ?_
  exact localizationComplexity_le_iff.mpr
    ⟨l, le_rfl, L.joint, L.isKLocal.mono hab, L.marginal⟩

end Cslib.BitString
