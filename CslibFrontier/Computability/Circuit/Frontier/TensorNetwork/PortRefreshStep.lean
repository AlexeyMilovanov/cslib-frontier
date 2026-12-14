/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshKernel

/-!
# Exact degree refresh and energy for a family of port blocks

Use one fixed coefficient field and table family for the entire refresh. A term chooses an
admitted internal payload independently in every block. All terms satisfy the same
energy bound, and summing their physical port contractions restores the old wires.

## Main definitions

* `Admitted` indexes the payloads that pass the rational energy test.
* `RefreshExpands` states the contraction identity and the bound for every plan.
* `HasBinaryRefreshStep` requires one menu of tables for all plans.

## Main results

* `exists_binary_step` combines the local expansions into a single refresh step.
* `energy_at_arc_mass` rescales the energy estimate by the number of positions.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap

variable {X K : Type*} {D : Type} [Fintype X] {n : ℕ} (P : BundlePlan X n)
variable [Fintype D] [DecidableEq D] {G : RotationMap (Fin n) D} [CommSemiring K]

open scoped Classical in
private theorem expand_blocks (T : X → Type) [∀ x, Fintype (T x)]
    (L : (x : X) → T x → ((v : Fin n) → WireEnds tieSrc tieDst (P.blockWidth x) v) → K)
    (h : ∀ x y, wireKernel tieSrc tieDst (P.blockWidth x) y = ∑ t, L x t y)
    (out : P.OutFields) (inc : P.InFields) :
    (∏ e, ∏ j, tie (R := K) (out e ((P.arrival e).symm j)) (inc e j)) =
      ∑ t : (x : X) → T x, ∑ z : P.Bundles, ∏ x, L x (t x) (P.blockEnds out inc z x) := by
  classical
  rw [← P.contract_dense_ties out inc]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => Fintype.prod_sum (fun x t => L x t (P.blockEnds out inc z x))

/-- One compact payload index drawn from the public rational admission test. -/
abbrev Admitted (old : RefreshTie (Fin n) → ℕ) (d₀ : ℕ) (rate : ℚ) (A u s B : ℕ) :=
  {p : Fin n × D → Fin (u * B + 1) //
    admitsRefresh d₀ rate A old (fun e => u * s + (p e).val)}

/-- The uniform physical widths of internal arcs at one selected payload. -/
@[expose] def Admitted.arcWidth {old : RefreshTie (Fin n) → ℕ} {d₀ : ℕ} {rate : ℚ} {A u s B : ℕ}
    (v : Admitted (D := D) old d₀ rate A u s B) (e : Fin n × D) : ℕ := u * s + (v.val e).val

omit [DecidableEq D] in
private theorem normalized_energy {d₀ : ℕ} (hd : 0 < d₀) (hn : 0 < n) (rate : ℚ) (A : ℕ)
    (w : X → Fin n × D → ℕ)
    (hw : ∀ x, admitsRefresh d₀ rate A (P.blockWidth x) (w x)) :
    (∑ e, ((∑ j, P.width e j : ℕ) : ℝ) ^ 2 / ((n : ℝ) / d₀)) +
      (∑ x, ∑ e, (w x e : ℝ) ^ 2 / ((n : ℝ) / d₀)) ≤
      (d₀ + 2 * (rate : ℝ)) * (∑ e, ∑ j, (P.width e j : ℝ) ^ 2) + Fintype.card X * A := by
  have he := external_energy_le P.width (p := 1) zero_lt_one hn hd
  simp only [mul_one, div_one] at he
  have hi := sum_le_sum (s := univ) fun x _ => (admitsRefresh_iff _ _ _ _ _).mp (hw x)
  rw [sum_add_distrib, ← mul_sum, P.dense_energy] at hi
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at hi
  linarith only [hi, he]

omit [DecidableEq D] in
/-- With `card X * n` positions, rescaling by the actual old and new arc masses gives
the quadratic additive term of the degree refresh. Both sides vanish for an empty port set. -/
theorem energy_at_arc_mass {d₀ : ℕ} (hd : 0 < d₀) (rate : ℚ) (A : ℕ)
    (w : X → Fin n × D → ℕ)
    (hw : ∀ x, admitsRefresh d₀ rate A (P.blockWidth x) (w x)) :
    let positions : ℝ := Fintype.card X * (n : ℝ)
    positions * d₀ *
        ((∑ e, ((∑ j, P.width e j : ℕ) : ℝ) ^ 2) + ∑ x, ∑ e, (w x e : ℝ) ^ 2) ≤
      (d₀ + 2 * (rate : ℝ)) * (positions * n * ∑ e, ∑ j, (P.width e j : ℝ) ^ 2) +
        A * positions ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  dsimp only
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d₀ : ℝ) := by exact_mod_cast hd
  have h := P.normalized_energy hd hn rate A w hw
  simp only [← sum_div, ← add_div] at h
  have h' := (div_le_iff₀ (div_pos hn' hd')).mp h
  have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ (Fintype.card X : ℝ) * n * d₀ by positivity)
  convert h'' using 1
  field_simp

open scoped Classical in
/-- The physical refresh identity and its energy estimate, for all plans over the
specified coefficient field and fixed tables. -/
@[expose] def RefreshExpands (G : RotationMap (Fin n) D) (i₀ : D) (d₀ B s : ℕ)
    (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K) (rate : ℚ) (A : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] (P : BundlePlan X n),
    let M (x : X) := univ.sup (P.blockWidth x)
    let u (x : X) := WireEnergyGrid.copies (M x) B s
    ∃ z : X → RefreshTie (Fin n) → Fin (B + 1),
      (∀ x a, (z x a).val = WireEnergyGrid.direction (P.blockWidth x a) (M x) B s) ∧
      (∀ x a, P.blockWidth x a ≤ ∑ _ : Fin (u x), s * (z x a).val) ∧
      let T (x : X) := Admitted (D := D) (P.blockWidth x) d₀ rate A (u x) s (S (z x)).bound
      (∀ out inc, (∏ e, ∏ j, tie (R := K) (out e ((P.arrival e).symm j))
          (inc e j)) = ∑ t : (x : X) → T x, ∑ b : P.Bundles,
          ∏ x, (S (z x)).grouped i₀ (P.blockWidth x) (u x) s (P.blockEnds out inc b x)
            (fun e => ((t x).val e).val)) ∧
      ∀ t : (x : X) → T x,
        (∑ e, ((∑ j, P.width e j : ℕ) : ℝ) ^ 2 / ((n : ℝ) / d₀)) +
          (∑ x, ∑ e, ((t x).arcWidth e : ℝ) ^ 2 / ((n : ℝ) / d₀)) ≤
        (d₀ + 2 * (rate : ℝ)) * (∑ e, ∑ j, (P.width e j : ℝ) ^ 2) + Fintype.card X * A

/-- A single coefficient field and family of physical tables for all blocks on this port graph. -/
@[expose] def HasBinaryRefreshStep {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (G : RotationMap (Fin n) D) (i₀ : D) (γ H : ℝ) (d₀ : ℕ) : Prop :=
    ∃ (B s d : ℕ) (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
        RefreshTable G (fun a => s * (z a).val) (𝒯.carrier d)) (rate : ℚ) (A : ℕ),
      0 < B ∧ 0 < s ∧ 0 < d ∧ 2 * γ * d₀ / Fintype.card D < rate ∧ (rate : ℝ) < H ∧
      (∀ z, (S z).count ≤ 2 ^ s ∧ (S z).Represents) ∧
      RefreshExpands G i₀ d₀ B s S rate A

/-- One fixed menu works in all blocks and for arbitrarily many choices of old widths.
The normalized additive energy is the number of blocks times `A`. The leading
coefficient is the restored degree plus twice the internal conversion rate. -/
theorem exists_binary_step {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (conn : G.toSimpleGraph.Connected) (i₀ : D) {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : G.HasWirePoincareBound 𝕜 γ)
    {d₀ : ℕ} (hd : 0 < d₀) {H : ℝ} (hH : 2 * γ * d₀ / Fintype.card D < H) :
    HasBinaryRefreshStep 𝒯 G i₀ γ H d₀ := by
  classical
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr conn.nonempty
  obtain ⟨B, s, d, S, rate, A, hB, hs, hd', hr, hrH, hBase, convertAll⟩ :=
    exists_uniform_binary_refresh 𝒯 conn i₀ hγ hG hd hH
  refine ⟨B, s, d, S, rate, A, hB, hs, hd', hr, hrH, hBase, fun X _ P => ?_⟩
  let u (x : X) := WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s
  choose z hz fits hsum using fun x : X => convertAll (P.blockWidth x)
  let T (x : X) := Admitted (D := D) (P.blockWidth x) d₀ rate A (u x) s (S (z x)).bound
  refine ⟨z, hz, fits, ⟨?_, fun t =>
    P.normalized_energy hd hn rate A (fun x => (t x).arcWidth) (fun x => (t x).property)⟩⟩
  intro out inc
  apply P.expand_blocks T (fun x t y => (S (z x)).grouped i₀ (P.blockWidth x) (u x) s
    y (fun e => (t.val e).val)) _ out inc
  intro x y
  rw [hsum]
  exact sum_subtype _ (fun _ => by simp [u])
    (fun p : Fin n × D → Fin (u x * (S (z x)).bound + 1) =>
      (S (z x)).grouped i₀ (P.blockWidth x) (u x) s y (fun e => (p e).val))

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
