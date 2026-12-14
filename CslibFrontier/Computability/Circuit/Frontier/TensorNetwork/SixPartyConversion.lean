/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyBaseEquations
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyGrid
public import Mathlib.Algebra.MvPolynomial.Eval
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthCover

/-!
# Six-party conversion with a fixed family of integral equations

One finite grid of base directions, one tensor power, and one collection of polynomial
equations suffice for every demand width. Over any ring satisfying the equations, repeat
the selected base identity and retain only payloads inside the squared-energy budget.
Both physical absorption layouts are available on every retained payload.

## Main definitions

* `BaseShape.equation` imposes the local contraction identity over the integers.
* `admitsWidths` tests a payload using rational arithmetic.

## Main results

* `exists_uniform_grouped_conversion` proves the six-party algebraic identity and budget.
  General motifs and bit-complexity estimates are outside this result.

## References

* [OpenAI2026EuclideanSpectrum], “Conversion of a fixed motif”, `build/compressor.tex`
  lines 43–54, 96–132 and 214–225 at `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset Filter

/-- A finite list of supply width vectors for one base demand. -/
structure BaseShape where
  /-- Number of summands in the base identity. -/
  count : ℕ
  /-- Supply width for each edge in each summand. -/
  width : Fin count → Supply → ℕ

namespace BaseShape

/-- A uniform coordinate bound for the public rectangular payload index. -/
@[expose] def bound (S : BaseShape) : ℕ := univ.sup fun k => univ.sup (S.width k)

/-- The rectangular payload index accommodates each supply width. -/
theorem width_le (S : BaseShape) (k : Fin S.count) (e : Supply) :
    S.width k e ≤ S.bound :=
  (le_sup (s := univ) (f := S.width k) (mem_univ e)).trans
    (le_sup (f := fun j => univ.sup (S.width j)) (mem_univ k))

/-- The integral polynomial imposing the base identity at one demand assignment.
Its variables are the exact local matrix entries. -/
@[expose] noncomputable def equation (S : BaseShape) (b : Demand → ℕ) (x : TargetFields b) :
    MvPolynomial (EntryIndex S.width b) ℤ :=
  demandKernel b x - ∑ k, contract (S.width k) (fun p y => MvPolynomial.X ⟨k, p, y, x p⟩)

theorem eval_equation_eq_zero_iff {R : Type*} [CommRing R] (S : BaseShape)
    (b : Demand → ℕ) (x : TargetFields b) (s : EntryIndex S.width b → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) s (S.equation b x) = 0 ↔
      demandKernel b x = ∑ k, contract (S.width k) (fun p y => s ⟨k, p, y, x p⟩) := by
  classical
  change MvPolynomial.eval₂Hom (Int.castRingHom R) s _ = 0 ↔ _
  simp only [equation, map_sub, map_sum, contract, map_prod, MvPolynomial.eval₂Hom_X']
  unfold demandKernel
  split_ifs <;> simp only [map_one, map_zero, sub_eq_zero]

end BaseShape

private theorem energy_of_sequence {m u : ℕ} (w : Fin m → Supply → ℕ)
    (seq : Fin u → Fin m) {E : ℝ} (he : ∀ k, supplyEnergy (w k) ≤ E) :
    supplyEnergy (payloadWidth w seq) ≤ (u : ℝ) ^ 2 * E := by
  have h := WireWidthCover.sum_width_energy (q := fun e => (supplyMass e : ℝ))
    (fun e => by exact_mod_cast supplyMass_pos e) (fun i e => (w (seq i) e : ℝ))
    (fun _ => 1) (fun _ => zero_le_one) (fun i => he (seq i))
  simpa [supplyEnergy, payloadWidth] using h

/-- Discard every grouped payload outside the energy budget. A nonzero grouped contraction
has an actual selector sequence, so a bound proved for the sequences suffices. -/
private theorem grouped_budget {R : Type*} [CommRing R] {u n : ℕ} (S : BaseShape)
    (old base : Demand → ℕ) (scalar : EntryIndex S.width base → R) (limit : ℝ)
    (hN : S.count ≤ 2 ^ n)
    (hbase : ∀ x, MvPolynomial.eval₂ (Int.castRingHom R) scalar (S.equation base x) = 0)
    (hfit : ∀ d, old d ≤ u * base d)
    (hcost : ∀ seq : Fin u → Fin S.count,
      supplyEnergy (fun e => u * n + payloadWidth S.width seq e) ≤ limit)
    (x : TargetFields old) (layout : PayloadVector u S.bound → Bool) :
    demandKernel old x = ∑ v ∈ univ.filter
        (fun v : PayloadVector u S.bound => supplyEnergy (fun e => u * n + (v e).val) ≤ limit),
      absorb (layout v) (fun e => u * n + (v e).val)
        (packedLocalMap (s := n) S.width base (fun e => (v e).val) scalar
          (targetSlices (u := u) old base x)) := by
  classical
  rw [demandKernel_eq_grouped_absorption old base x hfit S.width S.width_le hN scalar layout
    (fun y => (S.eval_equation_eq_zero_iff _ _ _).mp (hbase y))]
  symm
  apply sum_subset (filter_subset _ _)
  intro v hv hout
  rw [mem_filter] at hout
  rw [absorb_selectors _ _ _ _ hN]
  apply sum_eq_zero
  intro y _
  exact (hout ⟨hv, by simpa only [y.1.property] using hcost y.1.val⟩).elim

/-- Test the grouped public payload by exact rational arithmetic on its eight widths. -/
@[expose] def admitsWidths (rate : ℚ) (A : ℕ) (old : Demand → ℕ) (w : Supply → ℕ) : Bool :=
  decide (∑ e, (w e : ℚ) ^ 2 / supplyMass e ≤
    rate * (3 * (old .ab : ℚ) ^ 2 + (old .cd : ℚ) ^ 2) + A)

theorem admitsWidths_iff (rate : ℚ) (A : ℕ) (old : Demand → ℕ) (w : Supply → ℕ) :
    admitsWidths rate A old w = true ↔ supplyEnergy w ≤ (rate : ℝ) * demandEnergy old + A := by
  rw [admitsWidths, decide_eq_true_eq]
  unfold supplyEnergy demandEnergy
  norm_cast

open scoped Classical in
/-- Six-party step toward “Conversion of a fixed motif” [OpenAI2026EuclideanSpectrum].
Here `H` is the paper’s `H′` and `31 / 16` is its `H`.

Every six-party demand has an exact grouped conversion inside the squared-energy budget
`H * demandEnergy old + A`. The grid, scalar equations, common base power and additive
constant are fixed before the demand. The equations have a solution over `K`. Any solution
over a commutative ring gives the displayed identity in that ring. -/
theorem exists_uniform_grouped_conversion (K : Type) [Field K] {H : ℝ} (hH : 31 / 16 < H) :
    ∃ (B n : ℕ) (shape : (Demand → Fin (B + 1)) → BaseShape) (rate : ℚ) (A : ℕ),
      0 < B ∧ 0 < n ∧ (31 / 16 : ℝ) < rate ∧ (rate : ℝ) < H ∧
      (∀ z, (shape z).count ≤ 2 ^ n ∧
        ∃ s : EntryIndex (shape z).width (fun e => n * (z e).val) → K,
          ∀ x, MvPolynomial.eval₂ (Int.castRingHom K) s
            ((shape z).equation (fun e => n * (z e).val) x) = 0) ∧
      ∀ old : Demand → ℕ, let u := gridCopies old B n
        ∃ z : Demand → Fin (B + 1), (∀ e, (z e).val = gridDirection old B n e) ∧
          (∀ d, old d ≤ u * (n * (z d).val)) ∧
          ∀ (R : Type*) [CommRing R] (scalar : EntryIndex (shape z).width
            (fun e => n * (z e).val) → R),
          (∀ x, MvPolynomial.eval₂ (Int.castRingHom R) scalar
            ((shape z).equation (fun e => n * (z e).val) x) = 0) →
          ∀ (x : TargetFields old) (layout : PayloadVector u (shape z).bound → Bool),
            demandKernel old x = ∑ v ∈ univ.filter
                (fun v : PayloadVector u (shape z).bound =>
                  admitsWidths rate A old (fun e => u * n + (v e).val)),
              absorb (layout v) (fun e => u * n + (v e).val)
                (packedLocalMap (s := n) (shape z).width (fun e => n * (z e).val)
                  (fun e => (v e).val) scalar
                  (targetSlices (u := u) old (fun e => n * (z e).val) x)) := by
  classical
  obtain ⟨rate, hr, hrH⟩ := exists_rat_btwn hH
  obtain ⟨h, hh, hhH⟩ := exists_between hr
  obtain ⟨C, _, hbase⟩ := eventually_exists_base_equations (K := K) hh
  obtain ⟨B, hB, hgrid⟩ := exists_grid_of_energy_slack (C := C) hhH
  let directions := univ.image (fun z : Demand → Fin (B + 1) => fun e => (z e).val)
  obtain ⟨n, hn, hf⟩ := ((eventually_ge_atTop 1).and (hbase directions 1 zero_lt_one)).exists
  have hdir (z : Demand → Fin (B + 1)) : (fun e => (z e).val) ∈ directions :=
    mem_image.mpr ⟨z, mem_univ _, rfl⟩
  choose m w s hm hw hs using fun z => hf _ (hdir z)
  let shape (z : Demand → Fin (B + 1)) : BaseShape := ⟨m z, w z⟩
  have hcount (z) : (shape z).count ≤ 2 ^ n := by
    have he : (m z : ℝ) ≤ (2 : ℝ) ^ n := by simpa using hm z
    exact_mod_cast he
  obtain ⟨A, _, ha⟩ := hgrid n hn
  refine ⟨B, n, shape, rate, ⌈A⌉₊, hB, hn, hr, hrH, fun z => ⟨hcount z, s z, fun x =>
    ((shape z).eval_equation_eq_zero_iff _ _ _).mpr (hs z x)⟩, fun old => ?_⟩
  let u := gridCopies old B n
  obtain ⟨hz, hfits, hbudget⟩ := ha old
  let z (e : Demand) : Fin (B + 1) := ⟨gridDirection old B n e, Nat.lt_succ_of_le (hz e)⟩
  let base (e : Demand) := n * (z e).val
  refine ⟨z, fun _ => rfl, hfits, fun R _ scalar hsolve x layout => ?_⟩
  simp only [admitsWidths_iff]
  apply grouped_budget (shape z) old base scalar _ (hcount z) hsolve hfits _ x layout
  intro seq
  refine (hbudget _ ?_).trans (add_le_add le_rfl (Nat.le_ceil A))
  have he := energy_of_sequence (w z) seq (hw z)
  change _ ≤ ((u * n : ℕ) : ℝ) ^ 2 * (h * demandEnergy (fun e => (z e).val) + C)
  simpa only [Nat.cast_mul, mul_pow, mul_assoc, demandEnergy] using he

end Cslib.Circuits.Frontier.SixPartyLayout
