/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Bound
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Offset
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Pivot
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Quotient
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Search
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Recovering a witness with bounded additional size

Choose at most `N` independent columns of the witness input map. For every prefix
test on those columns, normalize the remaining witness space anew. Thus even near
the end of the search, when most bits have been fixed, the sum of normalized
dimensions is still at most `N`. Compute the ordinary offset once before the
whole search. Lifting back to the original witness space uses wiring and at most
one constant, regardless of how many witness bits were removed.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.exists_witness_le_of_products`: recover a valid
  witness for an ordered product program with a computed offset.
* `Cslib.Circuits.Boolean.WitnessProjection.exists_decision_witness_le_of_products`: output
  both the existential decision bit and a witness, sharing the ordinary offset circuit.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString

local notation "F" => ZMod 2

variable {n m r N k : ℕ}

private theorem complexity_lift_le (L : (Fin r → F) → (Fin m → F))
    (hl : ∀ i, (∀ v, L v i = 0) ∨ ∃ j, ∀ v, L v i = v j) :
    complexity interpretation (fun v : Fin r → Bool =>
      fun i => bitEquiv (L (fun j => bitVal F (v j)) i)) ≤ 1 := by
  let f := fun i (v : Fin r → Bool) => bitEquiv (L (fun j => bitVal F (v j)) i)
  have h : Synthesis interpretation (inputs r) (Set.range f) 1 := by
    have hw : Synthesis interpretation (inputs r) (inputs r) 0 :=
      Synthesis.of_subset Set.Subset.rfl
    refine (hw.union (Synthesis.const false)).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    rcases hl i with hz | ⟨j, hj⟩
    · right
      exact funext fun v => by simp [f, hz, Bool.zero_eq_false]
    · left
      refine ⟨j, funext fun v => ?_⟩
      simp [f, hj, ← bitEquiv_symm_apply]
  exact complexity_le_iff.mpr h.exists_circuit_outputs

/-- Re-normalize after restricting some witness bits. The ordinary dimension `n`
may now include computed witness bits in addition to the original offset. -/
private theorem complexity_restricted_le (P : ProductProgram (Fin N → F) k) (hN : N ≤ 2 * k + 1)
    (hn : n ≤ N + N) (a : (Fin n → F) × (Fin r → F) →ᵃ[F] (Fin N → F)) :
    let t := (3679 * k + 5461) / 5462
    complexity interpretation (single fun x : Fin n → Bool =>
      decide (∃ v, P.eval (a ((fun i => bitVal F (x i)), v)) = 1)) ≤
      N * ((N + N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t) := by
  intro t
  let M := a.linear.comp (LinearMap.inr F (Fin n → F) (Fin r → F))
  obtain ⟨s, D, hd, q, b, hb⟩ := exists_normalization M
  let g := q.toAffineMap.comp (a.comp (LinearMap.inl F (Fin n → F) (Fin r → F)).toAffineMap)
  let Q (x : Fin n → Bool) (j : Fin D) := bitEquiv (g (fun i => bitVal F (x i)) j)
  let R (z : Fin D → Bool) := decide (∃ v, P.eval (b ((fun i => bitVal F (z i)), v)) = 1)
  have hQ : complexity interpretation Q ≤ N * ((N + N + 1) * 7) :=
    (complexity_affineVector_le (fun j : Fin D => (LinearMap.proj j).toAffineMap.comp g)).trans
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.add_le_add hn le_rfl)))
  have hb' (z) : (∃ v, P.eval (z + M v) = 1) ↔ ∃ v, P.eval (b (q z, v)) = 1 :=
    ⟨fun ⟨v, hv⟩ => let ⟨u, hu⟩ := (hb z _).mp ⟨v, rfl⟩; ⟨u, hu.symm ▸ hv⟩,
     fun ⟨u, hu⟩ => let ⟨v, hv⟩ := (hb z _).mpr ⟨u, rfl⟩; ⟨v, hv.symm ▸ hu⟩⟩
  have he : (single fun x : Fin n → Bool =>
      decide (∃ v, P.eval (a ((fun i => bitVal F (x i)), v)) = 1)) = single R ∘ Q := by
    funext x i
    let w := fun j => bitVal F (x j)
    have hq : (fun i => bitVal F (Q x i)) = q (a (w, 0)) :=
      funext fun j => by rw [← bitEquiv_symm_apply]; exact bitEquiv.symm_apply_apply _
    have ha (v : Fin r → F) : a (w, v) = a (w, 0) + M v := by
      simpa [vadd_eq_add, M, add_comm] using a.map_vadd (w, 0) (0, v)
    apply Bool.eq_iff_iff.mpr
    simp only [single, Function.comp_apply, R, decide_eq_true_eq, hq, ← hb']
    exact exists_congr fun v => by rw [show a (_, v) = _ from ha v]
  rw [he]
  refine (complexity_comp_le (I := interpretation) Q (single R)).trans (Nat.add_le_add hQ ?_)
  exact (P.complexity_project_le_of_total b.toAffineMap (hd.trans_le hN)).trans
    (projectionCost_mono (by omega) (by omega))

/-- Return a satisfying assignment whenever the projected verifier accepts. The
ordinary offset circuit `g` is run once. At most `N` compressed tests and one
constant suffice for all original witness outputs together. -/
theorem exists_witness_le_of_products (f : BooleanFunction (n + m))
    (g : (Fin n → Bool) → Fin N → Bool) (P : ProductProgram (Fin N → F) k)
    (M : (Fin m → F) →ₗ[F] (Fin N → F)) (hN : N ≤ 2 * k + 1)
    (hf : ∀ x y, f (Fin.append x y) =
      decide (P.eval ((fun i => bitVal F (g x i)) + M (fun j => bitVal F (y j))) = 1)) :
    let t := (3679 * k + 5461) / 5462
    ∃ w : (Fin n → Bool) → Fin m → Bool,
      complexity interpretation w ≤ complexity interpretation g +
        (N * (N * ((N + N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t)) + 1) ∧
      ∀ x, existsGuess (p := m) f x = true → f (Fin.append x (w x)) = true := by
  intro t
  obtain ⟨r, hr, B, L, hl, hL, hB⟩ := exists_pivots M
  let a := (LinearMap.fst F (Fin N → F) (Fin r → F) +
    B.comp (LinearMap.snd F (Fin N → F) (Fin r → F))).toAffineMap
  let c := N * ((N + N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t)
  obtain ⟨v, hv, hit⟩ := exists_search_le_of_affine P.eval (c := c) a
    (fun _ _ h _ b => complexity_restricted_le P hN (by omega) b)
  let lift := fun u : Fin r → Bool => fun i => bitEquiv (L (fun j => bitVal F (u j)) i)
  refine ⟨(lift ∘ v) ∘ g, ?_, fun x hx => ?_⟩
  · refine (complexity_comp_le (I := interpretation) g (lift ∘ v)).trans (Nat.add_le_add le_rfl ?_)
    exact (complexity_comp_le (I := interpretation) v lift).trans
      (Nat.add_le_add (hv.trans (Nat.mul_le_mul_right _ hr)) (complexity_lift_le L hl))
  · obtain ⟨y, hy⟩ := of_decide_eq_true hx
    rw [hf, decide_eq_true_eq] at hy ⊢
    obtain ⟨u, hu⟩ := hB (fun j => bitVal F (y j))
    have h := hit (g x) ⟨u, by rw [← hu] at hy; exact hy⟩
    have hlift : (fun j => bitVal F (lift (v (g x)) j)) =
        L (fun j => bitVal F (v (g x) j)) :=
      funext fun j => by rw [← bitEquiv_symm_apply]; exact bitEquiv.symm_apply_apply _
    simp only [Function.comp_apply, hlift, hL]
    exact h

/-- Compute the decision bit followed by a witness, sharing the ordinary offset
between decision and search. The witness outputs are unrestricted on a no-instance. -/
theorem exists_decision_witness_le_of_products (f : BooleanFunction (n + m))
    (g : (Fin n → Bool) → Fin N → Bool) (P : ProductProgram (Fin N → F) k)
    (M : (Fin m → F) →ₗ[F] (Fin N → F)) (hN : N ≤ 2 * k + 1)
    (hf : ∀ x y, f (Fin.append x y) =
      decide (P.eval ((fun i => bitVal F (g x i)) + M (fun j => bitVal F (y j))) = 1)) :
    let t := (3679 * k + 5461) / 5462
    let c := projectionCost N N k t (15 * 2 ^ t)
    ∃ w : (Fin n → Bool) → Fin m → Bool,
      complexity interpretation (fun x => Fin.append (single (existsGuess (p := m) f) x) (w x)) ≤
        complexity interpretation g + (N * ((N + 1) * 7) + c +
          (N * (N * ((N + N + 1) * 7) + c) + 1)) ∧
      ∀ x, existsGuess (p := m) f x = true → f (Fin.append x (w x)) = true := by
  intro t c
  let V (z : Fin (N + m) → Bool) :=
    decide (P.eval ((fun i => bitVal F (z (Fin.castAdd m i))) +
      M (fun j => bitVal F (z (Fin.natAdd N j)))) = 1)
  have hV (x y) : V (Fin.append x y) =
      decide (P.eval ((fun i => bitVal F (x i)) + M (fun j => bitVal F (y j))) = 1) := by
    simp only [V, Fin.append_left, Fin.append_right]
  have he (x y) : f (Fin.append x y) = V (Fin.append (g x) y) := (hf x y).trans (hV _ _).symm
  have hd : existsGuess (p := m) f = existsGuess (p := m) V ∘ g := by
    funext x
    simp only [existsGuess, Function.comp_apply, he]
  have hdec := complexity_existsGuess_le_of_products V id P M hN hV
  obtain ⟨w, hw, hit⟩ := exists_witness_le_of_products V id P M hN hV
  have hid : complexity interpretation (id : (Fin N → Bool) → Fin N → Bool) = 0 :=
    complexity_wiring id
  simp only [hid, zero_add] at hdec hw
  refine ⟨w ∘ g, ?_, fun x hx => ?_⟩
  · rw [hd]
    exact (complexity_comp_le (I := interpretation) g
      (fun z => Fin.append (single (existsGuess (p := m) V) z) (w z))).trans
        (Nat.add_le_add le_rfl ((complexity_append_le _ _).trans (Nat.add_le_add hdec hw)))
  · rw [hd] at hx
    rw [he]
    exact hit _ hx

end Cslib.Circuits.Boolean.WitnessProjection
