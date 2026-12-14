/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.ColumnSort
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.PayloadSlicing
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
public import CslibFrontier.Computability.Circuit.Boolean.CompareSwap
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting with joint tagged-permutation verifiers

A routing assignment describes the placement of records carrying their original row labels.
Those labels distinguish equal payloads. Of all possible deliveries, exactly one places the
labeled records in lexicographic order. A layer of adjacent comparisons checks this order,
and projecting away the labels leaves the sorted payloads.

`hasGraphNetwork_sort_of_tagged` keeps the supplied joint verifier intact. The proof pins the
source labels, caps the destination tags, and joins a separate comparison and projection network
for each list. This implements the forward sorting step of the many-list transfer in
[the Lean companion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Array.lean#L473-L535)
to [OpenAI2026MatrixExponentNineFourths].
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Function

private theorem lex_take_monotone {k w : ℕ} :
    Monotone (fun z : Lex (BitString (k + w)) =>
      toLex (fun b : Fin k => ofLex z (Fin.castAdd w b))) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | ⟨i, hBefore, hAt⟩
  · exact le_rfl
  · by_cases hi : i.val < k
    · apply le_of_lt
      exact ⟨⟨i.val, hi⟩, fun j hj => hBefore (Fin.castAdd w j) hj, hAt⟩
    · apply le_of_eq
      exact toLex.injective.eq_iff.mpr (funext fun b => hBefore (Fin.castAdd w b) (by
        change b.val < i.val
        omega))

private def labeledRecord {w k : ℕ} (x : Fin (2 ^ w) → BitString k)
    (i : Fin (2 ^ w)) : BitString (k + w) :=
  Fin.append (x i) ((BitString.equivFin w).symm i)

private theorem labeledRecord_injective {w k : ℕ} (x : Fin (2 ^ w) → BitString k) :
    Injective (labeledRecord x) := by
  intro i j hij
  apply (BitString.equivFin w).symm.injective
  funext b
  simpa only [labeledRecord, Fin.append_right] using congrFun hij (Fin.natAdd k b)

private def routingAssignment {w k : ℕ} (x : Fin (2 ^ w) → BitString k)
    (dest : Fin (2 ^ w) → BitString w) (y : Fin (2 ^ w) → BitString (k + w)) :
    RoutingBit w (k + w) → Bool
  | .tag i b => dest i b
  | .input i b => labeledRecord x i b
  | .output i b => y i b

/-- A monotone arrangement of the labeled records determines the destination bits uniquely. -/
private theorem routingAssignment_sorted_iff {w k : ℕ}
    (x : Fin (2 ^ w) → BitString k) (dest : Fin (2 ^ w) → BitString w)
    (y : Fin (2 ^ w) → BitString (k + w)) :
    (TaggedPermutation (routingAssignment x dest y) ∧ Monotone (toLex ∘ y)) ↔
      let π := Tuple.sort (toLex ∘ labeledRecord x)
      dest = (BitString.equivFin w).symm ∘ π.symm ∧ y = labeledRecord x ∘ π := by
  let xs := toLex ∘ labeledRecord x
  let π := Tuple.sort xs
  have hx : Injective xs := toLex.injective.comp (labeledRecord_injective x)
  constructor
  · rintro ⟨⟨hb, hp⟩, hy⟩
    let ρ := Equiv.ofBijective ((BitString.equivFin w) ∘ dest) hb
    have hym : y = labeledRecord x ∘ ρ.symm := by
      funext i b
      have h := (hp (ρ.symm i) b).symm
      change y (ρ (ρ.symm i)) b = labeledRecord x (ρ.symm i) b at h
      simpa only [Equiv.apply_symm_apply, comp_apply] using h
    have hsort : xs ∘ ρ.symm = xs ∘ π := Tuple.comp_sort_eq_comp_iff_monotone.mpr (by
      rw [hym] at hy
      exact hy)
    have hρ : ρ.symm = π := Equiv.ext fun i => hx (congrFun hsort i)
    refine ⟨funext fun i => ?_, hym.trans (by rw [hρ])⟩
    change dest i = (BitString.equivFin w).symm (π.symm i)
    rw [← hρ, Equiv.symm_symm]
    exact ((BitString.equivFin w).symm_apply_apply (dest i)).symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, Tuple.monotone_sort xs⟩
    · simpa only [routingAssignment, comp_apply, Equiv.apply_symm_apply] using π.symm.bijective
    · intro i b
      simp only [routingAssignment, comp_apply, Equiv.apply_symm_apply]

private theorem sorted_labeled_projection {w k : ℕ} (x : Fin (2 ^ w) → BitString k) :
    (fun i b => labeledRecord x (Tuple.sort (toLex ∘ labeledRecord x) i) (Fin.castAdd w b)) =
      x ∘ Tuple.sort (toLex ∘ x) := by
  let π := Tuple.sort (toLex ∘ labeledRecord x)
  have hp : Monotone (toLex ∘ (x ∘ π)) := by
    have h := (lex_take_monotone (k := k) (w := w)).comp
      (Tuple.monotone_sort (toLex ∘ labeledRecord x))
    simpa only [comp_def, labeledRecord, Fin.append_left, ofLex_toLex, π] using h
  have h := (Tuple.comp_sort_eq_comp_iff_monotone (f := toLex ∘ x) (σ := π)).mpr hp
  funext i b
  simpa only [labeledRecord, Fin.append_left, comp_apply, π, Pi.toLex_apply] using
    congrFun (congrFun h i) b

open scoped Classical in
private theorem sum_routingAssignment_sorted {R : Type*} [CommSemiring R] {w k : ℕ}
    (x out : Fin (2 ^ w) → BitString k) :
    (∑ p : (Fin (2 ^ w) → BitString w) × (Fin (2 ^ w) → BitString (k + w)),
      (if TaggedPermutation (routingAssignment x p.1 p.2) then 1 else 0 : R) *
      (if Monotone (toLex ∘ p.2) ∧ (fun i b => p.2 i (Fin.castAdd w b)) = out then 1 else 0)) =
      if x ∘ Tuple.sort (toLex ∘ x) = out then 1 else 0 := by
  classical
  let π := Tuple.sort (toLex ∘ labeledRecord x)
  let p₀ := ((BitString.equivFin w).symm ∘ π.symm, labeledRecord x ∘ π)
  have hp₀ := (routingAssignment_sorted_iff x p₀.1 p₀.2).mpr ⟨rfl, rfl⟩
  rw [Finset.sum_eq_single p₀]
  · simp only [hp₀.1, hp₀.2, ite_true, one_mul, true_and, p₀, comp_apply, π,
      sorted_labeled_projection]
  · intro p _ hne
    by_cases htag : TaggedPermutation (routingAssignment x p.1 p.2)
    · have hnot : ¬ Monotone (toLex ∘ p.2) := fun hs =>
        hne (Prod.ext ((routingAssignment_sorted_iff x p.1 p.2).mp ⟨htag, hs⟩).1
          ((routingAssignment_sorted_iff x p.1 p.2).mp ⟨htag, hs⟩).2)
      simp [hnot]
    · simp [htag]
  · simp

open Frontier Frontier.Compiler

private def descentFlags (n r : ℕ) : Circuit signature ((n + 1) * r) n :=
  Circuit.pi fun i => (Formula.lexLt
    (fun b => finProdFinEquiv (i.succ, b))
    (fun b => finProdFinEquiv (i.castSucc, b))).toCircuit

private theorem descentFlags_size (n r : ℕ) : (descentFlags n r).size = n * (6 * r + 1) := by
  simp [descentFlags, Formula.size_toCircuit]

private theorem descentFlags_eq_false_iff {n r : ℕ} (x : Fin (n + 1) × Fin r → Bool) :
    (descentFlags n r).eval interpretation (x ∘ finProdFinEquiv.symm) = (fun _ => false) ↔
      Monotone (fun i => toLex (fun b => x (i, b))) := by
  rw [funext_iff, Fin.monotone_iff_le_succ]
  apply forall_congr' fun i => ?_
  simp only [← Bool.not_eq_true, descentFlags, Circuit.eval_pi, Formula.eval_toCircuit,
    Formula.eval_lexLt_iff, comp_def, finProdFinEquiv.symm_apply_apply]
  exact not_lt

open scoped Classical in
private theorem exists_sortedProjection {R : Type*} [CommSemiring R] {n k w : ℕ} :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R
        ((Fin (n + 1) × Fin (k + w)) ⊕ (Fin (n + 1) × Fin k)) V E), N.Trivalent ∧
        N.volume ≤ 120 * ((n + 1) * (k + w + 1)) ∧
        ∀ x out, N.contraction (Sum.elim x out) =
          if Monotone (fun i => toLex (fun b => x (i, b))) ∧
            (fun p : Fin (n + 1) × Fin k => x (p.1, Fin.castAdd w p.2)) = out then 1 else 0 := by
  classical
  let I := Fin (n + 1) × Fin (k + w)
  let J := Fin (n + 1) × Fin k
  let r := k + w
  let eI : I ≃ Fin ((n + 1) * r) := finProdFinEquiv
  let eJ : J ≃ Fin ((n + 1) * k) := finProdFinEquiv
  let select (p : J) : I := (p.1, Fin.castAdd w p.2)
  let circuit := (descentFlags n r).append (Circuit.wiring signature (eI ∘ select ∘ eJ.symm))
  let outEquiv := (Equiv.sumCongr (Equiv.refl (Fin n)) eJ).trans finSumFinEquiv
  have hgraph := (HasGraphNetwork.of_circuit (R := R) circuit interpretation
    (Circuit.fanInAtMost_of_arity_le arity_le_two _)).reindex eI outEquiv
  obtain ⟨V, E, _, _, _, A, hA, hAs, hAeval⟩ := hgraph
  let incl : I ⊕ J ↪ I ⊕ (Fin n ⊕ J) :=
    (Function.Embedding.refl I).sumMap Function.Embedding.inr
  obtain ⟨B, _, _, hB, hBv, hBe⟩ := A.exists_pin hA incl (fun _ => false)
  have hc : circuit.size = n * (6 * r + 1) := by
    simp [circuit, descentFlags_size]
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, B, hB, ?_, fun x out => ?_⟩
  · have hb := hBv.trans (hA.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hAs))
    rw [hc] at hb
    dsimp [r] at hb ⊢
    nlinarith
  · have he : Function.extend incl (Sum.elim x out) (fun _ => false) =
        Sum.elim x (Sum.elim (fun _ => false) out) := by
      funext a
      rcases a with i | j | j
      · exact incl.injective.extend_apply _ _ (.inl i)
      · exact Function.extend_apply' _ _ _ (by
          rintro ⟨p | p, hp⟩ <;> cases hp)
      · exact incl.injective.extend_apply _ _ (.inr j)
    rw [hBe, he, hAeval]
    have hg : (fun b => circuit.eval interpretation (x ∘ eI.symm) (outEquiv b)) =
        Sum.elim ((descentFlags n r).eval interpretation (x ∘ eI.symm)) (x ∘ select) := by
      funext b
      cases b <;> simp [circuit, outEquiv, select]
    have hp : (circuit.eval interpretation (x ∘ eI.symm) ∘ outEquiv =
        Sum.elim (fun _ => false) out) ↔
          Monotone (fun i => toLex (fun b => x (i, b))) ∧ x ∘ select = out := by
      change (fun b => circuit.eval interpretation (x ∘ eI.symm) (outEquiv b)) = _ ↔ _
      rw [hg, ← descentFlags_eq_false_iff]
      simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, r, eI]
    by_cases h : Monotone (fun i => toLex (fun b => x (i, b))) ∧
        (fun p : J => x (p.1, Fin.castAdd w p.2)) = out
    · have heq := hp.mpr h
      rw [ite_eq_left heq, ite_eq_left h]
    · have hne := mt hp.mp h
      rw [ite_eq_right hne, ite_eq_right h]

private abbrev RecordPort (w k : ℕ) := Fin (2 ^ w) × Fin k

private def sortingPortSplit (w k : ℕ) :
    RoutingBit w (k + w) ≃
      (RecordPort w (k + w) ⊕ RecordPort w k) ⊕ (RecordPort w w ⊕ RecordPort w w) where
  toFun
    | .tag i b => .inr (.inl (i, b))
    | .output i b => .inl (.inl (i, b))
    | .input i b => Sum.elim (fun c => .inl (.inr (i, c)))
        (fun c => .inr (.inr (i, c))) (finSumFinEquiv.symm b)
  invFun
    | .inl (.inl (i, b)) => .output i b
    | .inl (.inr (i, b)) => .input i (Fin.castAdd w b)
    | .inr (.inl (i, b)) => .tag i b
    | .inr (.inr (i, b)) => .input i (Fin.natAdd k b)
  left_inv := by
    intro p
    cases p with
    | tag i b => rfl
    | output i b => rfl
    | input i b =>
      obtain ⟨b | b, rfl⟩ := (finSumFinEquiv (m := k) (n := w)).surjective b <;>
        simp only [Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  right_inv := by
    rintro ((⟨i, b⟩ | ⟨i, b⟩) | (⟨i, b⟩ | ⟨i, b⟩))
    · rfl
    · simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    · rfl
    · simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

private theorem splitRoutingAssignment {w k : ℕ} (x : Fin (2 ^ w) → BitString k)
    (dest : Fin (2 ^ w) → BitString w) (y : Fin (2 ^ w) → BitString (k + w)) :
    let visible := Sum.elim (fun p : RecordPort w (k + w) => y p.1 p.2)
      (fun p : RecordPort w k => x p.1 p.2)
    let hidden := Sum.elim (fun p : RecordPort w w => dest p.1 p.2)
      (fun p : RecordPort w w => (BitString.equivFin w).symm p.1 p.2)
    Sum.elim visible hidden ∘ sortingPortSplit w k = routingAssignment x dest y := by
  intro visible hidden
  funext p
  cases p with
  | tag i b => rfl
  | output i b => rfl
  | input i b =>
    obtain ⟨c | c, rfl⟩ := (finSumFinEquiv (m := k) (n := w)).surjective b <;>
      simp only [comp_apply, sortingPortSplit, Equiv.coe_fn_mk, visible,
        hidden, Sum.elim_inl, Sum.elim_inr, routingAssignment, labeledRecord,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right]

open OpenBitNetwork

open scoped Classical in
private theorem exists_openRouting {R B V E : Type} [CommSemiring R] [Fintype B]
    [Fintype V] [Fintype E] [DecidableEq E] {w k : ℕ}
    (N : OpenBitNetwork R (B × RoutingBit w (k + w)) V E) (hN : N.Trivalent)
    (hc : ∀ z, N.contraction z = ∏ i : B,
      if TaggedPermutation (fun q => z (i, q)) then 1 else 0) :
    ∃ M : OpenBitNetwork R ((B × RecordPort w (k + w)) ⊕ (B × RecordPort w k)) V E,
      M.Trivalent ∧ M.volume ≤ N.volume ∧
        ∀ x y, M.contraction (Sum.elim y x) =
          ∏ i : B, ∑ d : Fin (2 ^ w) → BitString w,
            if TaggedPermutation (routingAssignment (fun j b => x (i, j, b)) d
              (fun j b => y (i, j, b))) then 1 else 0 := by
  classical
  let T := RecordPort w w
  let fixed (p : T) := (BitString.equivFin w).symm p.1 p.2
  let weight (p : T ⊕ T) (b : Bool) : R :=
    Sum.elim (fun _ => 1) (fun q => if b = fixed q then 1 else 0) p
  let table (z : RoutingBit w (k + w) → Bool) : R := if TaggedPermutation z then 1 else 0
  obtain ⟨A, _, hA, hAv, hAc⟩ :=
    N.exists_tensorPower_cap hN (sortingPortSplit w k).symm weight table hc
  let ports := (Equiv.prodSumDistrib B (RecordPort w (k + w)) (RecordPort w k)).symm
  obtain ⟨M, hM, hMv, hMc⟩ := A.exists_reindex hA ports
  refine ⟨M, hM, hMv.le.trans hAv, fun x y => ?_⟩
  rw [hMc, hAc]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e := Equiv.sumArrowEquivProdArrow T T Bool
  let term (z : (T ⊕ T) → Bool) :=
    (∏ h, weight h (z h)) * table (Sum.elim (fun j => (Sum.elim y x ∘ ports.symm) (i, j)) z ∘
      (sortingPortSplit w k).symm.symm)
  let : DecidableEq (T ⊕ T) := Classical.decEq _
  change (∑ z, term z) = _
  calc
    _ = ∑ p, term (e.symm p) :=
      (Fintype.sum_equiv e.symm (fun p => term (e.symm p)) term (fun _ => rfl)).symm
    _ = _ := by
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        simp only [term, weight, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
          Finset.prod_const_one, one_mul, Fintype.prod_boole, ← funext_iff, ite_mul, zero_mul]
      apply Fintype.sum_equiv (Equiv.curry (Fin (2 ^ w)) (Fin w) Bool)
      intro d
      rw [Finset.sum_eq_single fixed]
      · rw [ite_eq_left (show (fun p => e.symm (d, fixed) (.inr p)) = fixed from rfl)]
        have hbits : (fun j => (Sum.elim y x ∘ ports.symm) (i, j)) =
            Sum.elim (fun p => y (i, p)) (fun p => x (i, p)) := by
          funext j
          cases j <;> rfl
        rw [hbits]
        exact congrArg table (splitRoutingAssignment (fun j b => x (i, j, b))
          (Equiv.curry (Fin (2 ^ w)) (Fin w) Bool d) (fun j b => y (i, j, b)))
      · intro f _ hf
        rw [ite_eq_right (show ¬ (fun p => e.symm (d, f) (.inr p)) = fixed from hf)]
      · simp

private theorem hasGraphNetwork_sort_singleton {R B V E : Type} [CommSemiring R] [Finite B]
    [Finite V] [Finite E] {k : ℕ} (N : OpenBitNetwork R (B × RoutingBit 0 k) V E) :
    HasGraphNetwork R (@batchSortRecordBits B 1 k (lexOrder k)) (121 * N.volume) := by
  let I := B × RecordPort 0 k
  have hid : @batchSortRecordBits B (2 ^ 0) k (lexOrder k) =
      (fun (x : I → Bool) => x ∘ id) := by
    funext x ⟨i, j, b⟩
    have hsingleton (σ : Equiv.Perm (Fin (2 ^ 0))) : σ j = j := Subsingleton.elim (α := Fin 1) _ _
    simp only [batchSortRecordBits, sortRecordBits, comp_apply, id_eq, hsingleton]
  rw [hid]
  have hports : Nat.card I ≤ Nat.card (B × RoutingBit 0 k) :=
    Nat.card_le_card_of_injective (fun p : I => (p.1, RoutingBit.input p.2.1 p.2.2)) (by
      rintro ⟨i, j, a⟩ ⟨i', j', a'⟩ h
      simp only [Prod.mk.injEq, RoutingBit.input.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
  exact (HasGraphNetwork.wiring (R := R) (id : I → I)).mono (by
    unfold OpenBitNetwork.volume
    omega)

open scoped Classical in
/-- Realize lexicographic sorting of each list in a batch by a trivalent network, using a
joint tagged-permutation verifier on records augmented by their row labels. The verifier may
share internal work across lists. The additional comparison and projection networks cost
at most a fixed multiple of its volume. Singleton lists use identity wiring. -/
public theorem hasGraphNetwork_sort_of_tagged {R B V E : Type} [CommSemiring R] [Fintype B]
    [Fintype V] [Fintype E] [DecidableEq E] {w k : ℕ}
    (N : OpenBitNetwork R (B × RoutingBit w (k + w)) V E) (hN : N.Trivalent)
    (hc : ∀ z, N.contraction z = ∏ i : B,
      if TaggedPermutation (fun q => z (i, q)) then 1 else 0) :
    HasGraphNetwork R (@batchSortRecordBits B (2 ^ w) k (lexOrder k)) (121 * N.volume) := by
  classical
  by_cases hw : w = 0
  · subst w
    exact hasGraphNetwork_sort_singleton N
  have hw' : 0 < w := Nat.pos_of_ne_zero hw
  let I := RecordPort w k
  let J := RecordPort w (k + w)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (pow_ne_zero w (by decide : (2 : ℕ) ≠ 0))
  have hk := @exists_sortedProjection R _ n k w
  rw [← (show 2 ^ w = n + 1 from hn)] at hk
  obtain ⟨W, F, _, _, _, A, hA, hAv, hAval⟩ := hk
  let D := disjointUnion (fun _ : B => A)
  -- Only the comparison layer is built separately for each batch entry.
  let e := (Equiv.prodSumDistrib B J I).symm.trans (Equiv.sigmaEquivProd B (J ⊕ I)).symm
  obtain ⟨A', hA', hA'v, hA'val⟩ := D.exists_reindex
    (trivalent_disjointUnion _ (fun _ => hA)) e
  have hA'val' (y : B × J → Bool) (out : B × I → Bool) :
      A'.contraction (Sum.elim y out) = ∏ i : B,
        if Monotone (fun j => toLex (fun b => y (i, j, b))) ∧
          (fun p : I => y (i, p.1, Fin.castAdd w p.2)) = (fun p : I => out (i, p))
          then 1 else 0 := by
    rw [hA'val, contraction_disjointUnion]
    refine Finset.prod_congr rfl fun i _ => ?_
    have he : (fun q => (Sum.elim y out ∘ e.symm) ⟨i, q⟩) =
        Sum.elim (fun q => y (i, q)) (fun q => out (i, q)) := by
      funext q
      cases q <;> rfl
    rw [he, hAval]
  obtain ⟨M, hM, hMv, hMval⟩ := exists_openRouting N hN hc
  obtain ⟨U, G, _, _, _, C, hC, hCv, _, hCval⟩ := M.exists_contract_pair A' hM hA'
  have hcard : Fintype.card B * (2 ^ w * (k + w + 1)) ≤ N.volume := by
    have hg : Nat.card (B × RoutingBit w (k + w)) ≤ N.volume := by
      unfold OpenBitNetwork.volume
      omega
    rw [Nat.card_congr ((Equiv.refl B).prodCongr (sortingPortSplit w k))] at hg
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, RecordPort] at hg
    refine le_trans (Nat.mul_le_mul_left _ ?_) hg
    calc
      _ ≤ 2 ^ w * ((k + w) + k + (w + w)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hA'v' : A'.volume ≤ 120 * N.volume := by
    rw [hA'v, volume_disjointUnion]
    calc
      _ ≤ ∑ _ : B, 120 * (2 ^ w * (k + w + 1)) := Finset.sum_le_sum (fun _ _ => hAv)
      _ = 120 * (Fintype.card B * (2 ^ w * (k + w + 1))) := by simp [mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, C, hC,
    C.size_le_volume.trans (by omega), fun x out => ?_⟩
  rw [hCval]
  simp only [comp_def, Sum.elim_inl, Sum.elim_inr, hA'val', hMval]
  let eY : (B × J → Bool) ≃ (B → Fin (2 ^ w) → BitString (k + w)) :=
    (Equiv.curry B J Bool).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)
  -- Distribute the sums over the batch after applying the verifier's contraction law.
  let f (i : B) (d : Fin (2 ^ w) → BitString w) (y : Fin (2 ^ w) → BitString (k + w)) : R :=
    (if TaggedPermutation (routingAssignment (fun j b => x (i, j, b)) d y) then 1 else 0) *
      (if Monotone (toLex ∘ y) ∧ (fun j b => y j (Fin.castAdd w b)) =
        (fun j b => out (i, j, b)) then 1 else 0)
  have hf' (i : B) : (∑ y, ∑ d, f i d y) =
      if (fun j b => x (i, Tuple.sort (toLex ∘ fun q c => x (i, q, c)) j, b)) =
        (fun j b => out (i, j, b)) then 1 else 0 := by
    exact Finset.sum_comm.trans ((Fintype.sum_prod_type (fun p => f i p.1 p.2)).symm.trans
      (sum_routingAssignment_sorted _ _))
  have heY (y : B × J → Bool) (i : B) : eY y i = fun j b => y (i, j, b) := rfl
  calc
    _ = ∑ y : B → Fin (2 ^ w) → BitString (k + w), ∏ i : B, ∑ d, f i d (y i) := by
      apply Fintype.sum_equiv eY
      intro y
      simp only [← Finset.prod_mul_distrib, Finset.sum_mul, f, heY, comp_def, funext_iff, I,
        RecordPort, Prod.forall]
    _ = ∏ i : B, ∑ y, ∑ d, f i d y :=
      (Fintype.prod_sum (fun i y => ∑ d, f i d y)).symm
    _ = _ := by
      have hsort (i : B) : Tuple.sort (toLex ∘ fun q c => x (i, q, c)) =
          @Tuple.sort _ _ (lexOrder k) (fun q c => x (i, q, c)) := by
        let : LinearOrder (BitString k) := lexOrder k
        exact Tuple.eq_sort_iff.mpr (Tuple.eq_sort_iff.mp
          (rfl : Tuple.sort (toLex ∘ fun q c => x (i, q, c)) = _))
      simp only [hf', Fintype.prod_boole, batchSortRecordBits, sortRecordBits, funext_iff,
        Prod.forall, hsort]

open scoped Classical in
/-- A single tagged verifier with payload width `w` gives a sorter for records of
width `2 * w`. Three slices suffice to verify the decorated records used by the sorter. -/
public theorem hasGraphNetwork_sort_of_single_tagged {R V E : Type} [CommSemiring R]
    [Fintype V] [Fintype E] [DecidableEq E] {w : ℕ}
    (N : OpenBitNetwork R (RoutingBit w) V E) (hN : N.Trivalent)
    (hval : ∀ z, N.contraction z = if TaggedPermutation z then 1 else 0) :
    HasGraphNetwork R (@sortRecordBits (2 ^ w) (w + w) (lexOrder _)) (6897 * N.volume) := by
  classical
  let e := Equiv.uniqueProd (β := Fin 1) (α := RoutingBit w)
  obtain ⟨A, hA, hAv, hAval⟩ := N.exists_reindex hN e
  have hAc (z : Fin 1 × RoutingBit w → Bool) : A.contraction z = ∏ i : Fin 1,
      if TaggedPermutation (fun q => z (i, q)) then 1 else 0 := by
    rw [hAval, hval, Fintype.prod_unique]
    rfl
  obtain ⟨U, G, _, _, _, B, hB, hBv, hBc⟩ := exists_slicedTaggedPermutationNetwork
    (r := 3) (l := w + w + w) (by decide) (by omega) A hA hAc
  have he : Nat.card (Fin 1 × RoutingBit w) ≤ A.volume := by unfold OpenBitNetwork.volume; omega
  have hbudget : 121 * B.volume ≤ 6897 * N.volume := by omega
  let output := (Equiv.uniqueProd (β := Fin 1) (α := Fin (2 ^ w) × Fin (w + w))).symm
  have hs := (hasGraphNetwork_sort_of_tagged B hB hBc).reindex output output
  have hs' : HasGraphNetwork R (@sortRecordBits (2 ^ w) (w + w) (lexOrder _)) (121 * B.volume) := by
    simpa only [batchSortRecordBits, output, Function.comp_def, Equiv.symm_symm,
      Equiv.uniqueProd_apply, Equiv.uniqueProd_symm_apply] using hs
  exact hs'.mono hbudget


end Cslib.Circuits.Boolean.ElementDistinctness
