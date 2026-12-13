/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Coarsening
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
import Mathlib.Tactic.Ring

/-!
# Joint replacements with partially occupied batches

Merging vertices into a single tensor keeps every old wire and multiplies the old tables in
each fiber. A shared verifier for a product of tables can therefore implement one whole group,
even when old wires connect vertices within a group. Unused slots of the verifier are fixed to
an input of weight one.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

private def atPort {R I V E : Type*} [Finite I] [Finite V] [Finite E]
    (N : OpenBitNetwork R I V E) : (E ⊕ E) ⊕ I → V := Sum.elim (Sum.elim N.src N.tgt) N.site

section Group

variable {R I V W E : Type*} [Finite I] [Fintype V] [Finite W] [Finite E] [CommSemiring R]
  (N : OpenBitNetwork R I V E) (g : V → W)

private theorem atPort_group (p : (E ⊕ E) ⊕ I) : (N.group g).atPort p = g (N.atPort p) := by
  rcases p with (e | e) | i <;> rfl

/-- The legs of a group are the disjoint union of its old members' legs. In particular a wire
between two different members contributes two distinct legs at the grouped vertex. -/
def groupPorts (w : W) : (N.group g).Port w ≃ Σ v : {v // g v = w}, N.Port v.val where
  toFun p := ⟨⟨N.atPort p.val, (N.atPort_group g p.val).symm.trans p.prop⟩, ⟨p.val, rfl⟩⟩
  invFun p := ⟨p.2.val, (N.atPort_group g p.2.val).trans ((congrArg g p.2.prop).trans p.1.prop)⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨v, hv⟩, ⟨p, hp⟩⟩; cases hp; rfl

end Group

section Batch

variable {R I O C G E L : Type} [Finite I] [Fintype O] [Fintype C] [Fintype G] [Finite E]
  [CommSemiring R] (N : OpenBitNetwork R I (O ⊕ C) E) (batch : C → G)

private def callMembers (b : G) : {v : O ⊕ C // Sum.map id batch v = .inr b} ≃
    {c // batch c = b} where
  toFun | ⟨.inl _, h⟩ => nomatch h | ⟨.inr c, h⟩ => ⟨c, Sum.inr.inj h⟩
  invFun c := ⟨.inr c.val, congrArg Sum.inr c.prop⟩
  left_inv := by
    rintro ⟨o | c, h⟩
    · cases h
    · rfl
  right_inv _ := rfl

private def ordinaryPorts (o : O) : (N.group (Sum.map id batch)).Port (.inl o) ≃
    N.Port (.inl o) := Equiv.subtypeEquivRight fun p => by
  change (N.group (Sum.map id batch)).atPort p = Sum.inl o ↔ N.atPort p = Sum.inl o
  rw [atPort_group]
  rcases N.atPort p with o | c <;> simp

private def batchPorts (ports : ∀ c, N.Port (.inr c) ≃ L) (b : G) :
    (N.group (Sum.map id batch)).Port (.inr b) ≃ {c // batch c = b} × L :=
  let inside : ∀ v : {v : O ⊕ C // Sum.map id batch v = .inr b}, N.Port v.val ≃ L :=
    fun | ⟨.inl _, h⟩ => nomatch h | ⟨.inr c, _⟩ => ports c
  (N.groupPorts (Sum.map id batch) (.inr b)).trans ((Equiv.sigmaCongrRight inside).trans
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr (callMembers batch b) (Equiv.refl L))))

/-- Joint substitution for any partition of the calls. The injection gives each call a distinct
slot within its own batch. Empty slots are pinned to `accepted`; even the final partial batch
uses just one copy of the verifier's interior. -/
theorem exists_replace_call_batches {I O C G E L U H T : Type} [Finite I] [Fintype O] [Fintype C]
    [Finite G] [Fintype E] [DecidableEq E] [Finite L] [Fintype U] [Fintype H] [DecidableEq H]
    [Fintype T] (N : OpenBitNetwork R I (O ⊕ C) E) (D : OpenBitNetwork R (T × L) U H)
    (batch : C → G) (slot : ∀ b, {c // batch c = b} ↪ T) (ports : ∀ c, N.Port (.inr c) ≃ L)
    (table : (L → Bool) → R) (accepted : L → Bool) (ha : table accepted = 1)
    (ho : ∀ o, Nat.card (N.Port (.inl o)) ≤ 3) (hd : D.Trivalent)
    (hD : ∀ x, D.contraction x = ∏ t, table (fun l => x (t, l)))
    (h : ∀ c (α : E → Bool) (x : I → Bool), N.tensor (.inr c) α x =
      table (fun j => Sum.elim (Sum.elim α α) x ((ports c).symm j).val)) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R I W F), M.Trivalent ∧
      M.volume = Nat.card O + Nat.card E + Nat.card I + Nat.card G * (Nat.card U + Nat.card H) ∧
      ∀ x, M.contraction x = N.contraction x := by
  classical
  let := Fintype.ofFinite G
  choose B _ ht _ hB using fun b => D.exists_pin_batch hd (slot b) table accepted hD
  let g := Sum.map (id : O → O) batch
  obtain ⟨W, F, iW, iF, dF, M, hM, hsize, heval⟩ := exists_replace_call_family (N.group g) B
    (N.batchPorts batch ports) (fun o => (Nat.card_congr (N.ordinaryPorts batch o)).le.trans (ho o))
    ht (fun b α x => by
      rw [hB]
      simp only [ha, one_pow, one_mul, group]
      symm
      let : DecidablePred (fun v : O ⊕ C => Sum.map id batch v = .inr b) :=
        fun _ => Classical.propDecidable _
      refine Fintype.prod_equiv (callMembers batch b) _ _ ?_
      rintro ⟨o | c, hp⟩
      · cases hp
      · exact h c α x)
  exact ⟨W, F, iW, iF, dF, M, hM, hsize, fun x => (heval x).trans (N.contraction_group g x)⟩

/-- Use the fewest batches of this verifier that cover the calls. Since the verifier's exterior
arguments are already wired in the host, each batch adds only its internal vertices and edges,
and at price `p` per argument the replacement costs at most `p` times two host volumes plus one
batch of arguments. The incidence estimate counts both ends of a self-loop and accommodates a
partially occupied final batch. -/
theorem exists_replace_call_batches_le {I O C E L U H T : Type} [Finite I] [Fintype O] [Fintype C]
    [Fintype E] [DecidableEq E] [Finite L] [Nonempty L] [Fintype U] [Fintype H] [DecidableEq H]
    [Fintype T] [Nonempty T] (N : OpenBitNetwork R I (O ⊕ C) E)
    (D : OpenBitNetwork R (T × L) U H) (ports : ∀ c, N.Port (.inr c) ≃ L)
    (table : (L → Bool) → R) (accepted : L → Bool) (ha : table accepted = 1)
    (ho : ∀ o, Nat.card (N.Port (.inl o)) ≤ 3) (hd : D.Trivalent)
    (hD : ∀ x, D.contraction x = ∏ t, table (fun l => x (t, l)))
    (h : ∀ c (α : E → Bool) (x : I → Bool), N.tensor (.inr c) α x =
      table (fun j => Sum.elim (Sum.elim α α) x ((ports c).symm j).val)) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R I W F), M.Trivalent ∧
      M.volume ≤ N.volume + (Nat.card C ⌈/⌉ Nat.card T) * (Nat.card U + Nat.card H) ∧
      (M.volume : ℝ) ≤ D.volume / (Nat.card T * Nat.card L : ℕ) *
        (2 * N.volume + (Nat.card T * Nat.card L : ℕ)) ∧
      ∀ x, M.contraction x = N.contraction x := by
  classical
  let b := Nat.card C ⌈/⌉ Nat.card T
  have ht : 0 < Nat.card T := Nat.card_pos
  have hcapacity : Nat.card C ≤ Nat.card T * b := (ceilDiv_le_iff_le_mul ht).1 le_rfl
  obtain ⟨pack⟩ : Nonempty (C ↪ Fin b × T) := Function.Embedding.nonempty_of_card_le
    (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
             Nat.mul_comm]; exact hcapacity)
  let groupOf (c : C) := (pack c).1
  let slot (k : Fin b) : {c // groupOf c = k} ↪ T :=
    ⟨fun c => (pack c.val).2, fun c d he => Subtype.ext (pack.injective
      (Prod.ext (c.prop.trans d.prop.symm) he))⟩
  obtain ⟨W, F, iW, iF, dF, M, htri, hsize, heval⟩ := exists_replace_call_batches N D groupOf
    slot ports table accepted ha ho hd hD h
  have hhost : M.volume ≤ N.volume + b * (Nat.card U + Nat.card H) := by
    rw [hsize, Nat.card_fin]
    simp only [volume, Nat.card_sum]
    lia
  refine ⟨W, F, iW, iF, dF, M, htri, hhost, ?_, heval⟩
  let k := Nat.card T * Nat.card L
  let p : ℝ := D.volume / k
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.mul_pos ht (Nat.card_pos (α := L))
  have hone : 1 ≤ p := (one_le_div hk).2 (by
    exact_mod_cast (show k ≤ D.volume by simp [k, volume, Nat.card_prod]))
  have hp : p * k = D.volume := div_mul_cancel₀ _ hk.ne'
  have hwires : Nat.card C * Nat.card L ≤ 2 * N.volume :=
    (N.call_arity_le ports).trans (by simp only [volume, Nat.card_sum]; lia)
  have hround : b * Nat.card T ≤ Nat.card C + Nat.card T :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hbound : b * k ≤ 2 * N.volume + k := by
    calc _ = (b * Nat.card T) * Nat.card L := (Nat.mul_assoc ..).symm
         _ ≤ (Nat.card C + Nat.card T) * Nat.card L := Nat.mul_le_mul_right _ hround
         _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_right hwires _
  have hr : (b : ℝ) * k ≤ 2 * N.volume + k := by exact_mod_cast hbound
  have hsave : M.volume + b * k ≤ N.volume + b * D.volume := by
    simp only [volume, Nat.card_prod, k, Nat.mul_add] at hhost ⊢
    lia
  refine le_of_add_le_add_right (a := (b : ℝ) * k) ?_
  calc (M.volume : ℝ) + (b : ℝ) * k
      ≤ N.volume + b * (D.volume : ℝ) := by exact_mod_cast hsave
    _ = N.volume + (p - 1) * ((b : ℝ) * k) + (b : ℝ) * k := by rw [← hp]; ring
    _ ≤ (2 * N.volume + k) + (p - 1) * (2 * N.volume + k) + (b : ℝ) * k := by
        refine add_le_add
          (add_le_add ?_ (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hone))) le_rfl
        rw [two_mul]
        exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right hk.le)
    _ = _ := by change _ = p * (2 * N.volume + k) + (b : ℝ) * k; ring

end Batch

end Cslib.Circuits.Frontier.OpenBitNetwork
