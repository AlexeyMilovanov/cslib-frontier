/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.FiniteTables

/-!
# Intersections of decreasing families of Hadamard classes

In the proof of Theorem 6.1 of [OpenAI2026HamiltonianPermanent], a finite table common to
a chain of subclasses occurs in a member of their intersection. Take the pointed ultralimit of
its realizations along the tails towards smaller classes. To index the ultrafilter by a small
type, use the systems of allowed finite tables that occur along the chain.
-/

public section

open Filter Topology Set

namespace Cslib.CAT0.HadamardClass

instance : PartialOrder HadamardClass where
  le C D := ∀ ⦃Y : Type⦄ [MetricSpace Y], C.Mem Y → D.Mem Y
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ h k := fun _ _ hY => k (h hY)
  le_antisymm C D h k := by
    have hm : @C.Mem = @D.Mem := by
      funext Y m
      exact propext ⟨@h Y m, @k Y m⟩
    cases C
    cases D
    cases hm
    rfl

/-- Allowed tables are monotone under inclusion of classes. -/
theorem Allowed.mono {C D : HadamardClass} (hCD : C ≤ D) {A : Type*} {d : A → A → ℝ}
    (hd : C.Allowed d) : D.Allowed d := by
  obtain ⟨Y, _, f, hY, hf⟩ := hd
  exact ⟨Y, _, f, hCD hY, hf⟩

/-- The intersection of a nonempty collection of Hadamard classes. -/
@[expose] def intersection (F : Set HadamardClass) (hne : F.Nonempty) : HadamardClass where
  Mem Y := ∀ C ∈ F, C.Mem Y
  cat0 Y _ hY := hne.choose.cat0 Y (hY _ hne.choose_spec)
  rescale Y _ c _ hY C hC := C.rescale Y c (hY C hC)
  convex Y _ S hY hc hm C hC := C.convex Y S (hY C hC) hc hm
  ultralimit X _ o hX C hC := C.ultralimit X o (fun k => hX k C hC)

theorem intersection_le {F : Set HadamardClass} (hne : F.Nonempty) {C : HadamardClass}
    (hC : C ∈ F) : intersection F hne ≤ C := fun _ _ hY => hY C hC

theorem isometryInvariant_intersection {F : Set HadamardClass} (hne : F.Nonempty)
    (h : ∀ C ∈ F, IsometryInvariant C) : (intersection F hne).IsometryInvariant := by
  intro X Y _ _ e hY C hC
  exact h C hC e (hY C hC)

theorem closedUnderUltralimits_intersection {F : Set HadamardClass} (hne : F.Nonempty)
    (h : ∀ C ∈ F, ClosedUnderUltralimits C) : (intersection F hne).ClosedUnderUltralimits := by
  intro I ω X _ o hX C hC
  exact h C hC ω X o (fun k => hX k C hC)

private def tables (C : HadamardClass) (n : ℕ) : Set (Fin n → Fin n → ℝ) := {d | C.Allowed d}

private theorem tables_mono {C D : HadamardClass} (hCD : C ≤ D) : tables C ≤ tables D :=
  fun _ _ h => h.mono hCD

/-- Common tables in a nonempty downward directed family are realized in its intersection. -/
theorem allowed_intersection_of_directed
    {F : Set HadamardClass} (hne : F.Nonempty) (hdir : DirectedOn (· ≥ ·) F)
    (hi : ∀ C ∈ F, IsometryInvariant C)
    (hcl : ∀ C ∈ F, ClosedUnderUltralimits C) {A : Type*} {d : A → A → ℝ}
    (hd : ∀ C ∈ F, C.Allowed d) : (intersection F hne).Allowed d := by
  classical
  obtain ⟨M, hM⟩ := hne
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨Empty, inferInstance, isEmptyElim, ?_, fun a => isEmptyElim a⟩
    intro D hD
    obtain ⟨Y, _, _, hY, _⟩ := hd D hD
    have he := D.convex Y ∅ hY isClosed_empty (fun _ h => h.elim)
    exact hi D hD ⟨Equiv.equivOfIsEmpty _ _, fun a => isEmptyElim a⟩ he
  let S := tables '' F
  have src (s : S) : ∃ C ∈ F, tables C = s.val := s.property
  choose C hC htab using src
  have : Nonempty S := ⟨⟨tables M, M, hM, rfl⟩⟩
  have : IsDirected S (· ≥ ·) := ⟨fun u v => by
    obtain ⟨D, hD, hDu, hDv⟩ := hdir _ (hC u) _ (hC v)
    refine ⟨⟨tables D, D, hD, rfl⟩, ?_, ?_⟩
    · change tables D ≤ u.val
      exact (htab u) ▸ tables_mono hDu
    · change tables D ≤ v.val
      exact (htab v) ▸ tables_mono hDv⟩
  let ω := Ultrafilter.of (atBot : Filter S)
  choose R hR hRM hRC using fun s => hdir _ hM _ (hC s)
  choose Y met f hY hf using fun s => hd (R s) (hR s)
  let a : A := Classical.choice inferInstance
  let o (s : S) := f s a
  let g (x : A) : Ultralimit.Seq ω o :=
    ⟨fun s => f s x, d a x, fun s => (hf s a x).le⟩
  let Z := Ultralimit ω o
  have hZ : M.Mem Z := hcl M hM ω Y o (fun s => hRM s (hY s))
  let := M.cat0 Z hZ
  refine ⟨Z, inferInstance, fun x => Ultralimit.mk (g x), ?_, fun x y => ?_⟩
  · intro D hD
    apply ((mem_iff_finite_tables (hi D hD) (hcl D hD) Z).mpr)
    intro n w
    apply table_mem_of_ultralimit ω o D.isClosed_allowed _ w
    let v : S := ⟨tables D, D, hD, rfl⟩
    filter_upwards [Ultrafilter.of_le (atBot : Filter S) (eventually_le_atBot v)] with u huv
    intro p
    have leTab : tables (C u) ≤ tables D := (htab u).symm ▸ huv
    exact leTab n (allowed_dist (hRC u (hY u)) p)
  · apply tendsto_nhds_unique (Ultralimit.tendsto_dist_mk (g x) (g y))
    exact tendsto_const_nhds.congr (fun s => (hf s x y).symm)

end Cslib.CAT0.HadamardClass
