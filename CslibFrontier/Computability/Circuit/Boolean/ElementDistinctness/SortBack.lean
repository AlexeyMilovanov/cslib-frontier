/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.ColumnSort

/-!
# Checking a tagged permutation by sorting

A routing assignment determines two lists of records. The first pairs each requested tag with
its incoming payload. The second pairs each row index with its expected payload. The assignment
is accepted precisely when these lists have the same records with multiplicity. Sorting both
lists and joining the sorted output ports tests that equality.

`exists_taggedPermutationNetwork_of_sort` supplies the closing construction step of the
[many-list reduction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Reduction.lean#L277-L323)
in the Lean companion to [OpenAI2026MatrixExponentNineFourths]. It uses the exact graph of a
supplied sorter twice, pins the prescribed row labels, and works with any linear order on the
records. The budget relates the supplied graph's native size to the resulting network's volume.
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Function Frontier Frontier.Compiler

private def inputRecords {h k : ℕ} (z : RoutingBit h k → Bool)
    (p : Fin (2 ^ h) × Fin (h + k)) : Bool :=
  Sum.elim (fun b => z (.tag p.1 b)) (fun b => z (.input p.1 b))
    (finSumFinEquiv.symm p.2)

private def outputRecords {h k : ℕ} (z : RoutingBit h k → Bool)
    (p : Fin (2 ^ h) × Fin (h + k)) : Bool :=
  Sum.elim ((BitString.equivFin h).symm p.1) (fun b => z (.output p.1 b))
    (finSumFinEquiv.symm p.2)

private theorem taggedPermutation_iff_sortRecordBits_eq {h k : ℕ}
    [LinearOrder (Cslib.BitString (h + k))] (z : RoutingBit h k → Bool) :
    TaggedPermutation z ↔ sortRecordBits (inputRecords z) = sortRecordBits (outputRecords z) := by
  let xs (i : Fin (2 ^ h)) : BitString (h + k) := fun b => inputRecords z (i, b)
  let ys (i : Fin (2 ^ h)) : BitString (h + k) := fun b => outputRecords z (i, b)
  have heq (i j : Fin (2 ^ h)) : xs i = ys j ↔
      (BitString.equivFin h (fun b => z (.tag i b)) = j) ∧
        ∀ b, z (.input i b) = z (.output j b) := by
    rw [← (BitString.equivFin h).symm.injective.eq_iff, Equiv.symm_apply_apply]
    simp only [funext_iff]
    conv_lhs => rw [(finSumFinEquiv (m := h) (n := k)).surjective.forall]
    simp only [xs, ys, inputRecords, outputRecords, Equiv.symm_apply_apply, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro ⟨hb, hp⟩
    let π : Equiv.Perm (Fin (2 ^ h)) := Equiv.ofBijective _ hb
    have hπ : xs = ys ∘ π := funext fun i => (heq i (π i)).2 ⟨rfl, hp i⟩
    have hs : xs ∘ Tuple.sort xs = ys ∘ Tuple.sort ys := by
      rw [hπ]
      exact Tuple.comp_perm_comp_sort_eq_comp_sort
    exact funext fun p => congrFun (congrFun hs p.1) p.2
  · intro hs
    let π : Equiv.Perm (Fin (2 ^ h)) := (Tuple.sort xs).symm.trans (Tuple.sort ys)
    have hπ (i : Fin (2 ^ h)) : xs i = ys (π i) := by
      funext b
      have hb := congrFun hs ((Tuple.sort xs).symm i, b)
      change xs (Tuple.sort xs ((Tuple.sort xs).symm i)) b = ys (π i) b at hb
      simpa only [Equiv.apply_symm_apply] using hb
    have htag : (fun i => BitString.equivFin h (fun b => z (.tag i b))) = π :=
      funext fun i => ((heq i (π i)).1 (hπ i)).1
    change Bijective (fun i => BitString.equivFin h (fun b => z (.tag i b))) ∧ _
    rw [htag]
    exact ⟨π.bijective, fun i => ((heq i (π i)).1 (hπ i)).2⟩

private def routingRecordPort {h k : ℕ} (p : RoutingBit h k) :
    (Fin (2 ^ h) × Fin (h + k)) ⊕ (Fin (2 ^ h) × Fin (h + k)) :=
  match p with
  | .tag i b => .inl (i, Fin.castAdd k b)
  | .input i b => .inl (i, Fin.natAdd h b)
  | .output i b => .inr (i, Fin.natAdd h b)

private theorem routingRecordPort_injective {h k : ℕ} :
    Injective (routingRecordPort (h := h) (k := k)) := by
  intro p q hpq
  cases p <;> cases q <;> simp only [routingRecordPort, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq, Fin.castAdd_inj, Fin.natAdd_inj] at hpq
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := hpq
      rfl
    | have hbits := congrArg Fin.val hpq.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hbits
      omega

private theorem extendedRoutingRecords {h k : ℕ} (z : RoutingBit h k → Bool) :
    Function.extend routingRecordPort z
        (Sum.elim (fun _ => false) (outputRecords (fun _ => false))) =
      Sum.elim (inputRecords z) (outputRecords z) := by
  let e := finSumFinEquiv (m := h) (n := k)
  funext p
  rcases p with ⟨i, b⟩ | ⟨i, b⟩
  · obtain ⟨b | b, rfl⟩ := e.surjective b
    · rw [show Sum.inl (i, e (.inl b)) = routingRecordPort (.tag i b : RoutingBit h k) from rfl,
        routingRecordPort_injective.extend_apply]
      simp [routingRecordPort, inputRecords]
    · rw [show Sum.inl (i, e (.inr b)) = routingRecordPort (.input i b : RoutingBit h k) from rfl,
        routingRecordPort_injective.extend_apply]
      simp [routingRecordPort, inputRecords]
  · obtain ⟨b | b, rfl⟩ := e.surjective b
    · rw [Function.extend_apply']
      · simp [outputRecords, e]
      rintro ⟨q, hq⟩
      cases q with
      | tag j c => cases hq
      | input j c => cases hq
      | output j c =>
        have hb := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hq)).2
        simp only [Fin.val_natAdd, e, finSumFinEquiv_apply_left, Fin.val_castAdd] at hb
        omega
    · rw [show Sum.inr (i, e (.inr b)) = routingRecordPort (.output i b : RoutingBit h k) from rfl,
        routingRecordPort_injective.extend_apply]
      simp [routingRecordPort, outputRecords]


open scoped Classical in
/-- Joining two copies of a sorting graph on their output bits checks a tagged permutation.
If the sorter has size at most `s`, the resulting trivalent network has volume at most `6 * s`.
The input records carry requested tags and the expected records carry their fixed row indices. -/
public theorem exists_taggedPermutationNetwork_of_sort {R : Type*} [CommSemiring R]
    {h k s : ℕ} [LinearOrder (Cslib.BitString (h + k))]
    (hs : HasGraphNetwork R (sortRecordBits (n := 2 ^ h) (k := h + k)) s) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (RoutingBit h k) V E), N.Trivalent ∧ N.volume ≤ 6 * s ∧
        ∀ z, N.contraction z = if TaggedPermutation z then 1 else 0 := by
  classical
  let I := Fin (2 ^ h) × Fin (h + k)
  have hsort := hs
  obtain ⟨V, E, _, _, _, N, hN, hsize, hval⟩ := hs
  obtain ⟨A, hA, hvol, hflip⟩ := N.exists_reindex hN (Equiv.sumComm I I)
  have heval (x y : I → Bool) :
      A.contraction (Sum.elim y x) = if sortRecordBits x = y then 1 else 0 := by
    rw [hflip, show Sum.elim y x ∘ (Equiv.sumComm I I).symm = Sum.elim x y by
      funext a
      cases a <;> rfl, hval]
    by_cases hxy : sortRecordBits x = y <;> simp [hxy]
  obtain ⟨U, G, _, _, _, B, hB, _, hBvol, hBval⟩ := hsort.exists_postcompose A hA
  let ports : RoutingBit h k ↪ I ⊕ I := ⟨routingRecordPort, routingRecordPort_injective⟩
  obtain ⟨C, _, _, hC, hCvol, hCval⟩ :=
    B.exists_pin hB ports (Sum.elim (fun _ => false) (outputRecords (fun _ => false)))
  have hb : A.volume ≤ 3 * s := by
    rw [hvol]
    exact hN.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hsize)
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, C, hC, by omega, fun z => ?_⟩
  rw [hCval, show (⇑ports : RoutingBit h k → I ⊕ I) = routingRecordPort from rfl,
    extendedRoutingRecords, hBval, heval]
  exact if_congr (eq_comm.trans (taggedPermutation_iff_sortRecordBits_eq z).symm) rfl rfl

end Cslib.Circuits.Boolean.ElementDistinctness
