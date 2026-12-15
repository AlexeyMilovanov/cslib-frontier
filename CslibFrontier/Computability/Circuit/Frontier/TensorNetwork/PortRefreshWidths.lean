/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.FiniteWireTables
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthCover
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthRounding

/-!
# Integral supply widths for refreshing the port degree

The refresh motif uses two copies of the ordered port pairs for demand and the directed
rotation-map arcs for supply. Dividing all masses by the old arc mass assigns
`|V| / d₀` to each supply arc. The Poincaré bound gives the energy coefficient
`2 γ d₀ / |D|`, independent of the port order. Self-pairs may be assigned zero width.

`tieSrc` and `tieDst` give the endpoints.
`eventually_exists_refresh_cover` packs a finite family of demands over one coefficient
field for each sufficiently large power, preserving the selector and energy bounds.
See “Restoring the degree” in [OpenAI2026EuclideanSpectrum].
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh

open Finset PartyTensor WireWidthCover

variable {K V D : Type} [Field K] [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- Source port of an internal demand in either dense tie layer. -/
@[expose] def tieSrc {V : Type*} : Fin 2 × V × V → V
  | (_, src, _) => src

/-- Destination port of an internal demand in either dense tie layer. -/
@[expose] def tieDst {V : Type*} : Fin 2 × V × V → V
  | (_, _, dst) => dst

private theorem port_energy {G : RotationMap V D} {γ : ℝ} (hG : G.HasWirePoincareBound K γ)
    {I : Type} [Fintype I] [DecidableEq I] (F : SpectralPoint K I) (f : V → I)
    {d₀ : ℕ} (hd : 0 < d₀) :
    (∑ a : Fin 2 × V × V, F.wireExponent (f a.2.1) (f a.2.2) ^ 2) ≤
      (2 * γ * d₀ / Fintype.card D) * ∑ a : V × D,
        ((Fintype.card V : ℝ) / d₀) * F.wireExponent (f a.1) (f (G.rot a).1) ^ 2 := by
  have h := hG I F f
  let all := ∑ i, ∑ j, F.wireExponent (f i) (f j) ^ 2
  let edges := ∑ a : V × D, F.wireExponent (f a.1) (f (G.rot a).1) ^ 2
  have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < (d₀ : ℝ) := by exact_mod_cast hd
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, Fintype.card_prod, Nat.cast_mul] at h
  change all / Fintype.card V / Fintype.card V ≤ γ * (edges / (_ * _)) at h
  have h' := (div_le_iff₀ hV).mp ((div_le_iff₀ hV).mp h)
  rw [← mul_sum]
  conv_lhs => simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  change all + all ≤ (2 * γ * d₀ / Fintype.card D) * ((Fintype.card V : ℝ) / d₀ * edges)
  calc
    _ ≤ 2 * (γ * (edges / (Fintype.card V * Fintype.card D)) * Fintype.card V * Fintype.card V) :=
      by linarith only [h']
    _ = _ := by field_simp

/-- For each wire spectral point the two dense layers of internal port ties admit integral
widths on the actual directed expander arcs. The leading coefficient is independent of
the number of ports when the Poincaré constant and both degrees are fixed. -/
private theorem exists_refresh_widths {G : RotationMap V D} {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : G.HasWirePoincareBound K γ) {d₀ : ℕ} (hd : 0 < d₀) {H : ℝ}
    (hH : 2 * γ * d₀ / Fintype.card D < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Fin 2 × V × V → ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (F : SpectralPoint K I) (f : V → I), ∃ w : V × D → ℕ,
      (∑ a, (b a : ℝ) * F.wireExponent (f (tieSrc a)) (f (tieDst a))) ≤
        ∑ a, (w a : ℝ) * F.wireExponent (f a.1) (f (G.rot a).1) ∧
      ∑ a, (w a : ℝ) ^ 2 / ((Fintype.card V : ℝ) / d₀) ≤ H * (∑ a, (b a : ℝ) ^ 2) + C := by
  have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  let q (_ : V × D) := (Fintype.card V : ℝ) / d₀
  have hq (a) : 0 < q a := by dsimp [q]; positivity
  -- An intermediate coefficient makes the rounding step positive even when γ is zero.
  obtain ⟨g, hg, hgH⟩ := exists_between hH
  have hg₀ : 0 < g := lt_of_le_of_lt (by positivity) hg
  obtain ⟨C, hC, hr⟩ := exists_integer_widths_of_price_sq_le q hq hg₀ hgH
  refine ⟨C, hC, fun b I _ _ F f => ?_⟩
  refine hr _ _ _ (fun a => F.wireExponent_nonneg _ _) (sum_nonneg fun _ _ => sq_nonneg _) ?_
  exact (sum_mul_sq_le_sq_mul_sq univ (fun a => (b a : ℝ))
    (fun a => F.wireExponent (f a.2.1) (f a.2.2))).trans
    (mul_le_mul_of_nonneg_left ((port_energy hG F f hd).trans
      (mul_le_mul_of_nonneg_right hg.le (sum_nonneg fun _ _ => by positivity)))
      (sum_nonneg fun _ _ => sq_nonneg _))

open Filter in
/-- Every sufficiently large power realizes every demand in the given finite family
over one common coefficient field. The field index may depend on the power and family.
The term and energy bounds hold for each demand separately. -/
theorem eventually_exists_refresh_cover [DecidableEq V] [DecidableEq D] (𝒯 : TableFields K)
    {G : RotationMap V D} {γ : ℝ} (hγ : 0 ≤ γ) (hG : G.HasWirePoincareBound K γ)
    {d₀ : ℕ} (hd : 0 < d₀) {H : ℝ} (hH : 2 * γ * d₀ / Fintype.card D < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Type} [Finite J] (b : J → Fin 2 × V × V → ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (m : J → ℕ) (w : (j : J) → Fin (m j) → V × D → ℕ),
        0 < d ∧ (∀ j, (m j : ℝ) ≤ 2 ^ (ε * n)) ∧
        (∀ j k, ∑ a, (w j k a : ℝ) ^ 2 / ((Fintype.card V : ℝ) / d₀) ≤
          (n : ℝ) ^ 2 * (H * (∑ a, (b j a : ℝ) ^ 2) + C)) ∧
        ∀ j, (binaryWireProduct (𝒯.carrier d) tieSrc tieDst (fun a => n * b j a)).CoveredBy
          (fun k => binaryWireProduct _ Prod.fst (fun a => (G.rot a).1) (w j k)) := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_refresh_widths hγ hG hd hH
  refine ⟨C, hC, fun {J} _ b ε hε => ?_⟩
  let q (_ : V × D) := (Fintype.card V : ℝ) / d₀
  have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq (a) : 0 < q a := by dsimp [q]; positivity
  choose W _ hW using fun j => exists_width_cover tieSrc tieDst Prod.fst
    (fun a => (G.rot a).1) (b j) q hq (fun F => hc (b j) V F id)
  choose N hN using fun j => hW j ε hε
  filter_upwards [eventually_all.mpr fun j => eventually_ge_atTop (N j)] with n hn
  choose m v hm _ hv hcov using fun j => hN j n (hn j)
  let w (j : J) (k : Fin (m j)) (a : V × D) := ∑ t : W j, v j k t * t.val a
  obtain ⟨d, hd, hdcover⟩ := (𝒯.wire_covers_iff (b := fun j a => n * b j a) (w := w)).mp
    (fun j => pack_width_cover _ _ _ _ (b j) (fun t : W j => t.val) (v j) (hcov j))
  refine ⟨d, m, w, hd, hm, fun j k => ?_, hdcover⟩
  simpa only [w, Nat.cast_sum, Nat.cast_mul] using hv j k

end Cslib.Circuits.Frontier.PortRefresh
