/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.FiniteChoice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Normalize

/-!
# Realizing wire prices by compatible spectral points

A pseudometric is a wire price if every finite distance table is approximated by
scaled wire exponents. The approximating points need not agree on overlaps.
`SpectralSpace.nonempty_iff_isPrice` shows that these approximations suffice for a
single system with compatible prices at every placement. The converse follows
from the exact wire prices in any spectral space.

The construction combines normalization on supports with ultralimits, as in
[OpenAI2026EuclideanSpectrum, prices.tex, lines 76–116 and 152–164].
The equivalence is an auxiliary result using the library’s pseudometric and finite-table
formulations.
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset Filter
open scoped Topology

variable {K : Type*} [Field K]

section Finite

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (F : SpectralPoint K X)

private theorem pull_unit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X)
    (he : F.unitExponent z ≠ 0) (q : ℕ) :
    (F.pull z) (unit K I q) = (q : ℝ) ^ F.unitExponent z := by
  rcases q with _ | q
  · rw [(F.pull z).toUpperFunctional.eq_zero (t := unit K I 0)
      (fun x => Fin.elim0 (x (Classical.arbitrary I)))]
    simp [he]
  exact F.apply_push_unit z (Nat.succ_pos _)

private theorem push_eq_one_of_zero_exponent {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) (he : F.unitExponent z = 0) (T : PartyTensor K I) {y : ∀ i, T.Index i}
    (hy : T.entry y ≠ 0) : F (push z T) = 1 := by
  refine le_antisymm ?_ (F.toUpperFunctional.one_le (push_entry_ne_zero z hy))
  rcases isEmpty_or_nonempty I with hI | hI
  · let o := Classical.arbitrary X
    rw [Subsingleton.elim z (fun _ => o)]
    exact F.toUpperFunctional.push_const_le _ _
  have : Nonempty (∀ i, T.Index i) := ⟨y⟩
  have hh := F.monotone (push_le_push z (le_unit_card T))
  rwa [F.apply_push_unit z (Fintype.card_pos (α := ∀ i, T.Index i)), he, Real.rpow_zero] at hh

/-- Normalize one finite spectral point separately on each occupied set of sites. -/
private theorem nonempty_of_wireExponent [PseudoMetricSpace X]
    (hd : ∀ x y, F.wireExponent x y = dist x y) : Nonempty (SpectralSpace K X) := by
  classical
  let d (A : Finset X) := F.unitExponent (fun v : A => v.val)
  have hdz {I : Type} [Fintype I] [DecidableEq I] (z : I → X) :
      d (univ.image z) = F.unitExponent z := by
    apply F.unitExponent_congr_range
    ext
    simp
  let p {I : Type} [Fintype I] [DecidableEq I] (z : I → X) : SpectralPoint K I :=
    if h : Nonempty I ∧ 0 < F.unitExponent z then
      have := h.1
      (F.pull z).normalize _ h.2 (pull_unit F z h.2.ne')
    else SpectralPoint.support K I
  have h0 {I : Type} [Fintype I] [DecidableEq I] [IsEmpty I] (z : I → X) :
      F.unitExponent z = 0 := by
    rw [Subsingleton.elim z (fun _ => Classical.arbitrary X), F.unitExponent_const]
  have hp {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (T : PartyTensor K I)
      {v : ∀ i, T.Index i} (hv : T.entry v ≠ 0) :
      d (univ.image z) * Real.log (p z T) = Real.log (F (push z T)) := by
    rw [hdz]
    rcases (F.unitExponent_nonneg z).eq_or_lt with h | h
    · rw [← h, zero_mul, push_eq_one_of_zero_exponent F z h.symm T hv, Real.log_one]
    have hn : Nonempty I := by
      by_contra! hz
      exact h.ne' (h0 z)
    have hp' : p z T = (F (push z T)) ^ (F.unitExponent z)⁻¹ := by
      simp only [p, dite_eq_left (And.intro hn h), SpectralPoint.normalize_apply,
        SpectralPoint.pull_apply]
    have hpos := zero_lt_one.trans_le (F.toUpperFunctional.one_le (push_entry_ne_zero z hv))
    rw [hp', Real.log_rpow hpos]
    field_simp [h.ne']
  refine ⟨{ point := p
            delta := d
            delta_nonneg := fun A => F.unitExponent_nonneg _
            delta_empty := by simp [d, h0]
            delta_pair := fun x y => ?_
            point_unit := fun {I} _ _ hI z hp n _ => ?_
            price_push := fun z π T y hy => ?_ }⟩
  · change F.unitExponent _ = _
    rw [F.unitExponent_pair, hd]
  · rw [hdz] at hp
    simp only [p, dite_eq_left (And.intro hI hp), SpectralPoint.normalize_unit]
  · rw [hp z _ (push_entry_ne_zero π hy), hp (z ∘ π) T hy,
      F.congr (antisymmRel_push_push z π T)]

end Finite

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- Finite wire-price approximations are equivalent to a globally compatible
spectral system over the same field. -/
theorem nonempty_iff_isPrice :
    Nonempty (SpectralSpace K X) ↔ IsPrice K (dist : X → X → ℝ) := by
  refine ⟨fun ⟨S⟩ => S.toPricedSpace_hasExactWirePrices.isPrice_dist, fun h => ?_⟩
  apply nonempty_of_finite
  intro A hA
  refine ⟨A, le_rfl, ?_⟩
  let e := Fintype.equivFin A
  let J := Fin (Fintype.card A)
  have : Nonempty J := hA.to_subtype.map e
  obtain ⟨d, hd, hlim⟩ := mem_closure_iff_seq_limit.mp (h.mem (Subtype.val ∘ e.symm))
  choose F c _ hrepr using fun n => (mem_priceCone_iff _ _).mp (hd n)
  let m (n : ℕ) : PseudoMetricSpace J :=
    { dist := (F n).wireExponent
      dist_self := (F n).wireExponent_self
      dist_comm := (F n).wireExponent_comm
      dist_triangle := (F n).wireExponent_triangle }
  have hs (n : ℕ) : Nonempty (@SpectralSpace K _ J (m n) _) := by
    let := m n
    exact nonempty_of_wireExponent (F n) (fun _ _ => rfl)
  refine ⟨(@exists_of_rescaled_family K _ A _ _ ℕ (fun _ => J) m (fun _ => inferInstance)
    (fun n => (hs n).some) (Ultrafilter.of atTop) (fun _ => e) c ?_).choose⟩
  intro x y
  apply Filter.Tendsto.mono_left _ (Ultrafilter.of_le _)
  simpa only [hrepr, Function.comp_apply, Equiv.symm_apply_apply] using!
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim (e x)) (e y)

end Cslib.PartyTensor.SpectralSpace
