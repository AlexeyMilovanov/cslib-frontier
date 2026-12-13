/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FiniteWireTables
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Law
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthCover
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthRounding

/-!
# Integral supply widths for refreshing the port degree

The refresh motif uses two copies of the ordered port pairs for demand and the directed
rotation-map arcs for supply. Dividing all masses by the old arc mass assigns
`|V| / d₀` to each supply arc. The Poincaré bound gives the energy coefficient
`2 γ d₀ / |D|`, independent of the port order. Self-pairs may be assigned zero width.

`tieSrc` and `tieDst` give the endpoints.
`eventually_exists_refresh_cover` packs the rounded widths for a finite menu of demands.
`eventually_exists_refresh_tables` realizes all the covers in one coefficient field
for each sufficiently large power. The same tables satisfy the selector and energy bounds.
See “Restoring the degree” in [OpenAI2026EuclideanSpectrum].
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh

open Finset PartyTensor WireWidthCover Circuits.Arithmetic.Separation.Prices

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
/-- Every sufficiently large powered demand in a fixed finite menu of port widths is an
exact sum of local restrictions from integral widths on the expander arcs. The power and
bound on the selector length work for all the directions simultaneously. -/
theorem eventually_exists_refresh_cover [DecidableEq V] [DecidableEq D] {G : RotationMap V D}
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : G.HasWirePoincareBound K γ) {d₀ : ℕ} (hd : 0 < d₀)
    {H : ℝ} (hH : 2 * γ * d₀ / Fintype.card D < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (directions : Finset (Fin 2 × V × V → ℕ)) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ b ∈ directions, ∃ (m : ℕ) (w : Fin m → V × D → ℕ),
        (m : ℝ) ≤ 2 ^ (ε * n) ∧
        (∀ k, ∑ a, (w k a : ℝ) ^ 2 / ((Fintype.card V : ℝ) / d₀) ≤
          (n : ℝ) ^ 2 * (H * (∑ a, (b a : ℝ) ^ 2) + C)) ∧
        (binaryWireProduct K tieSrc tieDst
          (fun a => n * b a)).CoveredBy
          (fun k => binaryWireProduct K Prod.fst (fun a => (G.rot a).1) (w k)) := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_refresh_widths hγ hG hd hH
  refine ⟨C, hC, fun dirs ε hε => (eventually_all_finset dirs).mpr fun b _ => ?_⟩
  let q (_ : V × D) := (Fintype.card V : ℝ) / d₀
  have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq (a) : 0 < q a := by dsimp [q]; positivity
  obtain ⟨W, _, hw⟩ := exists_width_cover tieSrc tieDst Prod.fst
    (fun a => (G.rot a).1) b q hq (fun F => hc b V F id)
  obtain ⟨N, hN⟩ := hw ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨m, v, hm, _, hv, hcov⟩ := hN n hn
  refine ⟨m, _, hm, fun k => ?_, pack_width_cover _ _ _ _ b (fun w : W => w.val) v hcov⟩
  simpa only [Nat.cast_sum, Nat.cast_mul] using hv k

/-- A spectral port graph over the ambient field yields physical
base identities over a common coefficient field for all the selected directions.
The field index may depend on the fixed base power and directions. -/
theorem eventually_exists_refresh_tables [DecidableEq V] [DecidableEq D] (𝒯 : TableFields K)
    {G : RotationMap V D}
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : G.HasWirePoincareBound K γ)
    {d₀ : ℕ} (hd : 0 < d₀) {H : ℝ} (hH : 2 * γ * d₀ / Fintype.card D < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (dirs : Finset (Fin 2 × V × V → ℕ)) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∃ (d : ℕ) (m : dirs → ℕ) (w : (b : dirs) → Fin (m b) → V × D → ℕ),
        0 < d ∧ (∀ b, (m b : ℝ) ≤ 2 ^ (ε * n)) ∧
        (∀ b k, ∑ a, (w b k a : ℝ) ^ 2 / ((Fintype.card V : ℝ) / d₀) ≤
          (n : ℝ) ^ 2 * (H * (∑ a, (b.val a : ℝ) ^ 2) + C)) ∧
        ∃ L : (b : dirs) → (k : Fin (m b)) → (v : V) →
            WireEnds tieSrc tieDst
              (fun a => n * b.val a) v →
            ((e : {e : V × D // e.1 = v ∨ (G.rot e).1 = v}) → BitString (w b k e.val)) →
              𝒯.carrier d,
          ∀ b x, wireKernel tieSrc tieDst
            (fun a => n * b.val a) x =
            ∑ k, ∑ y : (a : V × D) → BitString (w b k a),
              ∏ v, L b k v (x v) (fun e => y e.val) := by
  classical
  obtain ⟨C, hC, hc⟩ := eventually_exists_refresh_cover hγ hG hd hH
  refine ⟨C, hC, fun dirs ε hε => (hc dirs ε hε).mono fun n hn => ?_⟩
  choose m w hm hw hcov using fun b : dirs => hn b.val b.property
  obtain ⟨d, hd, L, hL⟩ := exists_finite_wire_tables 𝒯 tieSrc
    tieDst Prod.fst (fun a => (G.rot a).1) (fun (b : dirs) a => n * b.val a) w hcov
  exact ⟨d, m, w, hd, hm, hw, L, hL⟩

end Cslib.Circuits.Frontier.PortRefresh
