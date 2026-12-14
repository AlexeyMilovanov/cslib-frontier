/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Cslib.Foundations.Data.BitString
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Recovering a witness from affine projection tests

At each step, test whether a witness with first bit one exists. Use the answer both as
an output bit and as an ordinary input in the search for the remaining bits. Moving a
bit from the witness to the ordinary input is a linear change of variables. Fixing the
bit to one in the test is an affine restriction.

## Main results

* `exists_search_le_of_affine` recovers a witness using one decision circuit per bit.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString

local notation "F" => ZMod 2

variable {n r : ℕ}

private theorem complexity_cons_le (b : BooleanFunction n) (f : (Fin n → Bool) → Fin r → Bool) :
    complexity interpretation (fun x => Fin.cons (b x) (f x)) ≤
      complexity interpretation (single b) + complexity interpretation f := by
  have h := complexity_comp_le (I := interpretation)
    (fun x => Fin.append (single b x) (f x))
    (fun y => y ∘ Fin.cast (Nat.add_comm r 1))
  simp only [complexity_wiring, Nat.add_zero] at h
  have he : (fun y : Fin (1 + r) → Bool => y ∘ Fin.cast (Nat.add_comm r 1)) ∘
      (fun x => Fin.append (single b x) (f x)) = fun x => Fin.cons (b x) (f x) := by
    funext x i
    simp [Fin.append_left_eq_cons]
  rw [he] at h
  exact h.trans (complexity_append_le _ _)

private theorem exists_cons_decide {P : (Fin (r + 1) → F) → Prop}
    [Decidable (∃ v, P (Fin.cons (1 : F) v))] (h : ∃ v, P v) :
    ∃ v, P (Fin.cons (bitVal F (decide (∃ w, P (Fin.cons (1 : F) w)))) v) := by
  by_cases h₁ : ∃ v, P (Fin.cons (1 : F) v)
  · rw [decide_eq_true h₁, bitVal_true]
    exact h₁
  · rw [decide_eq_false h₁, bitVal_false]
    obtain ⟨t, v, hv⟩ := Fin.exists_fin_succ_pi.mp h
    rcases ZMod.eq_zero_or_one t with rfl | rfl
    · exact ⟨v, hv⟩
    · exact False.elim (h₁ ⟨v, hv⟩)

/-- If testing for a witness costs at most `c` gates under affine changes of variables with
strictly fewer witness bits, recovering all `r` witness bits costs at most `r * c` gates.
On inputs admitting no witness the circuit's output is unrestricted. -/
theorem exists_search_le_of_affine {X : Type*} [AddCommGroup X] [Module F X]
    (V : X → F) {c : ℕ} (a : (Fin n → F) × (Fin r → F) →ᵃ[F] X)
    (h : ∀ m d : ℕ, m + d < n + r → d < r →
      ∀ b : (Fin m → F) × (Fin d → F) →ᵃ[F] X,
        complexity interpretation (single fun x : Fin m → Bool =>
          decide (∃ v, V (b ((fun i => bitVal F (x i)), v)) = 1)) ≤ c) :
    ∃ w : (Fin n → Bool) → Fin r → Bool, complexity interpretation w ≤ r * c ∧
      ∀ x, (∃ v, V (a ((fun i => bitVal F (x i)), v)) = 1) →
        V (a ((fun i => bitVal F (x i)), fun j => bitVal F (w x j))) = 1 := by
  induction r generalizing n with
  | zero =>
    refine ⟨fun x => x ∘ (Fin.elim0 : Fin 0 → Fin n), by simp, ?_⟩
    rintro x ⟨v, hv⟩
    rwa [Subsingleton.elim (fun j : Fin 0 => bitVal F ((x ∘ Fin.elim0) j)) v]
  | succ r ih =>
    -- Test the branch where the first bit is one.
    let put : (Fin r → F) →ᵃ[F] (Fin (r + 1) → F) :=
      (Fin.consLinearEquiv F (fun _ : Fin (r + 1) => F)).toLinearMap.toAffineMap.comp
        ((AffineMap.const F _ (1 : F)).prod (AffineMap.id F _))
    let first : BooleanFunction n := fun x =>
      decide (∃ v, V (a ((fun i => bitVal F (x i)), Fin.cons (1 : F) v)) = 1)
    have hfirst : complexity interpretation (single first) ≤ c :=
      h n r (by omega) (by omega) (a.comp ((AffineMap.id F _).prodMap put))
    -- Treat the answer as an additional input to the search for the tail.
    let tail : (Fin (n + 1) → F) × (Fin r → F) →ₗ[F] (Fin n → F) :=
      (LinearMap.funLeft F F (Fin.succ : Fin n → Fin (n + 1))).comp (LinearMap.fst F _ _)
    let head : (Fin (n + 1) → F) × (Fin r → F) →ₗ[F] F :=
      (LinearMap.proj 0).comp (LinearMap.fst F _ _)
    let b := a.comp (tail.prod (head.vecCons (LinearMap.snd F _ _))).toAffineMap
    let input (x : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons (first x) x
    have hb (x : Fin n → Bool) (v : Fin r → F) :
        b ((fun i => bitVal F (input x i)), v) =
          a ((fun i => bitVal F (x i)), Fin.cons (bitVal F (first x)) v) := by
      change a ((fun j => bitVal F (input x j.succ)), Fin.cons (bitVal F (input x 0)) v) = _
      simp only [input, Fin.cons_succ, Fin.cons_zero]
    obtain ⟨w, hw, valid⟩ := ih b (fun m d hmd hd => h m d (by omega) (by omega))
    let out (x : Fin (n + 1) → Bool) : Fin (r + 1) → Bool := Fin.cons (x 0) (w x)
    refine ⟨out ∘ input, ?_, ?_⟩
    · refine (complexity_comp_le input out).trans ((Nat.add_le_add
        (complexity_cons_le first id) (complexity_cons_le (fun x => x 0) w)).trans ?_)
      have hid : complexity interpretation (id : (Fin n → Bool) → Fin n → Bool) = 0 :=
        complexity_wiring id
      rw [hid, complexity_single_proj, Nat.succ_mul]
      omega
    · intro x hx
      have hy : ∃ v, V (a ((fun i => bitVal F (x i)),
          Fin.cons (bitVal F (first x)) v)) = 1 := exists_cons_decide hx
      have hz := valid (input x) (by simpa only [hb] using hy)
      rw [hb] at hz
      change V (a (_, bitVal F ∘ Fin.cons ((input x) 0) (w (input x)))) = 1
      rw [Fin.comp_cons]
      exact hz

end Cslib.Circuits.Boolean.WitnessProjection
