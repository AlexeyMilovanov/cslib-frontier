/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning

/-!
# Conditioning on a deterministic observation

Observe `f ω` for an outcome drawn from a discrete law `ν`. For an observation of positive
probability, `mem_support_conditionalSnd_map_iff` identifies the surviving outcomes and
`conditionalSnd_map_prodMk_apply` gives their renormalized weights. For all observations
(including null events via the conditional fallback), `bind_pure_eq_bind_conditionalSnd_map`
resamples `ω` from the conditional law.
-/

public section

namespace Cslib.Probability.PMF

variable {Ω β : Type*}

/-- The first marginal of the observation-outcome pair `(f ω, ω)` is the observation law
`ν.map f`. -/
theorem map_fst_map_prodMk (ν : PMF Ω) (f : Ω → β) :
    (ν.map fun ω => (f ω, ω)).map Prod.fst = ν.map f := by
  rw [PMF.map_comp]
  rfl

/-- At a possible observation, the conditional support is the corresponding fiber
of the original support. -/
theorem mem_support_conditionalSnd_map_iff (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) (ω : Ω) :
    ω ∈ (conditionalSnd (ν.map fun ω => (f ω, ω)) c).support ↔ ω ∈ ν.support ∧ f ω = c := by
  rw [mem_support_conditionalSnd_iff _ _ (by rwa [map_fst_map_prodMk]), PMF.mem_support_map_iff]
  constructor
  · rintro ⟨_, hx, rfl, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hf⟩
    exact ⟨ω, hx, Prod.ext hf rfl⟩

/-- Conditioning on `f = c` keeps only outcomes with `f ω = c`. -/
theorem eq_of_mem_support_conditionalSnd_map (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) {ω : Ω}
    (hω : ω ∈ (conditionalSnd (ν.map fun ω => (f ω, ω)) c).support) : f ω = c :=
  ((mem_support_conditionalSnd_map_iff ν f hc ω).mp hω).2

/-- Conditioning on `f = c` restricts to `f ω = c` and renormalizes. -/
theorem conditionalSnd_map_prodMk_apply [DecidableEq β] (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) (ω : Ω) :
    conditionalSnd (ν.map fun ω => (f ω, ω)) c ω =
      (if f ω = c then ν ω else 0) / ν.map f c := by
  have hc' : c ∈ ((ν.map fun ω => (f ω, ω)).map Prod.fst).support := by rwa [map_fst_map_prodMk]
  rw [conditionalSnd_apply _ _ hc', map_fst_map_prodMk, PMF.map_apply]
  congr 1
  rw [tsum_eq_single ω fun ω' hω' => by simp [Ne.symm hω']]
  simp only [Prod.mk.injEq, eq_self, and_true, eq_comm (a := c) (b := f ω)]

/-- Resampling an observation `f ω` through `conditionalSnd` reconstructs any joint function
`g (f ω) ω` with no finiteness assumptions. -/
theorem bind_pure_eq_bind_conditionalSnd_map {γ : Type*} (ν : PMF Ω) (f : Ω → β)
    (g : β → Ω → γ) :
    ν.bind (fun ω => PMF.pure (g (f ω) ω)) =
      (ν.map f).bind fun c => (conditionalSnd (ν.map fun ω => (f ω, ω)) c).map (g c) := by
  have h := congrArg (PMF.map fun p : β × Ω => g p.1 p.2)
    (bind_conditionalSnd (ν.map fun ω => (f ω, ω)))
  rw [map_fst_map_prodMk, PMF.map_bind] at h
  simp only [PMF.map_comp, Function.comp_def] at h ⊢
  exact h.symm

/-- Pushing an observable `g` through the posterior on `Ω` given `f = c` agrees with conditioning
the joint law of `(f, g)` on `f = c` at every value `c` (including null observations via the
marginal fallback). -/
theorem map_conditionalSnd_eq {α : Type*} (p : PMF Ω) (f : Ω → β) (g : Ω → α) (c : β) :
    (conditionalSnd (p.map fun ω => (f ω, ω)) c).map g =
      conditionalSnd (p.map fun ω => (f ω, g ω)) c := by
  by_cases hc : c ∈ (p.map f).support
  · have hpair : (p.map fun ω => (f ω, g ω)) =
        (p.map f).bind fun c' =>
          ((conditionalSnd (p.map fun ω => (f ω, ω)) c').map g).map (c', ·) := by
      have hmap := congrArg (PMF.map (Prod.map id g))
        (bind_conditionalSnd (p.map fun ω => (f ω, ω)))
      simpa [map_fst_map_prodMk, PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap.symm
    rw [hpair, conditionalSnd_bind_pair _ _ c hc]
  · have h1 : c ∉ ((p.map fun ω => (f ω, ω)).bind fun pair => PMF.pure pair.1).support := by
      have hfst : (p.map fun ω => (f ω, ω)).bind (fun pair => PMF.pure pair.1) = p.map f :=
        map_fst_map_prodMk p f
      rwa [hfst]
    have h2 : c ∉ ((p.map fun ω => (f ω, g ω)).bind fun pair => PMF.pure pair.1).support := by
      have hfst : (p.map fun ω => (f ω, g ω)).bind (fun pair => PMF.pure pair.1) = p.map f := by
        change (p.map fun ω => (f ω, g ω)).map Prod.fst = p.map f
        rw [PMF.map_comp]
        rfl
      rwa [hfst]
    simp only [conditionalSnd, h1, h2, dite_false, PMF.map_comp]
    rfl

end Cslib.Probability.PMF
