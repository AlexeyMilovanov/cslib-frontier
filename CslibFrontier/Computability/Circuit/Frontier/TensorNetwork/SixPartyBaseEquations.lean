/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyCover
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireCoverEntries

/-!
# Local tables for the six-party base equations

The spectral cover for a powered demand gives a finite collection of scalar tables on the
actual bit strings of each party. Parallel copies of a wire are packed into one wire before
expanding each local restriction as a sum over one label per supply edge.

## Main results

`eventually_exists_base_equations` realizes all demands in a finite menu at every
sufficiently large power, with simultaneous width and energy bounds.

## References

The base identity in “Conversion of a fixed motif” in [OpenAI2026EuclideanSpectrum]
(24 November 2026, `compressor.tex`, lines 80–100).
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset PartyTensor Cslib.Circuits.Arithmetic.Separation.Prices

variable {K : Type} [Field K]

private theorem width_at_end (b : Demand → ℕ) (e : Demand) (j : Fin 2) :
    targetWidth b (![demandSrc e, demandTgt e] j) = b e := by
  cases e <;> fin_cases j <;> rfl

private def targetLeg (b : Demand → ℕ) (p : Party) (x : BitString (targetWidth b p)) :
    WireEnds demandSrc demandTgt b p := fun e j =>
  cast (congrArg BitString (j.property ▸ width_at_end b e j.val)) x

private theorem target_entry (b : Demand → ℕ) (x : TargetFields b) :
    wireKernel (K := K) demandSrc demandTgt b (fun p => targetLeg b p (x p)) =
      demandKernel b x := by
  classical
  rw [wireKernel, show (univ : Finset Demand) = {.ab, .cd} by decide]
  rw [prod_insert (by decide : Demand.ab ∉ ({Demand.cd} : Finset Demand)), prod_singleton]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, demandKernel]
  congr 1

open Filter in
/-- On any finite family of demand directions, one power suffices simultaneously for the
physical base equations. Each matrix entry has a literal bit-string index, and the same
tables work for every target assignment. The term count and packed widths obey the spectral
cover bounds. -/
theorem eventually_exists_base_equations {H : ℝ} (hH : 31 / 16 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (directions : Finset (Demand → ℕ)) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ b ∈ directions,
        ∃ (m : ℕ) (w : Fin m → Supply → ℕ)
          (scalar : EntryIndex w (fun e => n * b e) → K),
          (m : ℝ) ≤ 2 ^ (ε * n) ∧
          (∀ k, ∑ e, (w k e : ℝ) ^ 2 / (supplyMass e : ℝ) ≤
            (n : ℝ) ^ 2 * (H * (3 * (b .ab : ℝ) ^ 2 + (b .cd : ℝ) ^ 2) + C)) ∧
          ∀ x, demandKernel (fun e => n * b e) x =
            ∑ k, contract (w k) (fun p y => scalar ⟨k, p, y, x p⟩) := by
  classical
  obtain ⟨C, hC, hcov⟩ := exists_supply_cover (K := K) hH
  refine ⟨C, hC, fun directions ε hε => (eventually_all_finset _).mpr fun b _ => ?_⟩
  obtain ⟨W, _, hW⟩ := hcov b
  obtain ⟨N, hN⟩ := hW ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨m, v, hm, _, hw, hc⟩ := hN n hn
  let target (e : Demand) := n * b e
  obtain ⟨L, hL⟩ := exists_entries_of_width_cover demandSrc demandTgt supplySrc supplyTgt target _
    (pack_width_cover demandSrc demandTgt supplySrc supplyTgt b (fun w : W => w.val) v hc)
  refine ⟨m, (fun i e => ∑ w : W, v i w * w.val e),
    fun t => L t.selector t.party (targetLeg target t.party t.output) t.source,
    hm, fun k => ?_, fun x => ?_⟩
  · simpa only [Nat.cast_sum, Nat.cast_mul] using hw k
  · rw [← target_entry]
    exact hL _

end Cslib.Circuits.Frontier.SixPartyLayout
