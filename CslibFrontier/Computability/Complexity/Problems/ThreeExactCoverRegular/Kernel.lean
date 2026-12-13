/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Basic
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Combinatorics.HypergraphMultiCut
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct

/-!
# Heavy codewords in a regular incidence code

Give each ordered triple a binary coordinate and each element a parity check.
A zero syndrome means that each element occurs in zero or two marked triples.
Double counting gives a sharp upper bound of two thirds of the block length.
At equality, the unmarked triples form an exact cover.

The input uses the same ordered lists and encoding as `ThreeExactCoverRegular`.
Distinct permutations are distinct coordinates, even when their columns agree.
This is a direct reformulation of the library's regular exact cover theorem.

## Main results

* `Cslib.Complexity.ThreeExactCoverRegular.kernel_weight` gives the Hamming weight
  bound and characterizes equality for every word with zero syndrome.
* `Cslib.Complexity.ThreeExactCoverRegular.HeavyKernel.npComplete` proves that deciding
  whether the parity-check code attains the bound is NP-complete.
-/

public section

namespace Cslib.Complexity.ThreeExactCoverRegular

open Finset Turing.MultiTapeTM

variable {C : List (List ℕ)} {D : Finset (List ℕ)}

/-- Binary incidence matrix with one row per element and one column per ordered triple. -/
def checkMatrix (C : List (List ℕ)) : Matrix ↥C.flatten.toFinset ↥C.toFinset Bool :=
  let H : HypergraphMultiCut.Hypergraph ℕ ↥C.toFinset := ⟨fun S => S.val.toFinset⟩
  (H.incidenceMatrix Bool).transpose.submatrix Subtype.val id

@[simp] theorem checkMatrix_apply (u : ↥C.flatten.toFinset) (S : ↥C.toFinset) :
    checkMatrix C u S = decide (u.val ∈ S.val) := by
  simp [checkMatrix, Bool.one_eq_true, Bool.zero_eq_false]

/-- Triples marked by a word. At equality these are omitted from the cover. -/
@[expose] def marked (x : ↥C.toFinset → Bool) : Finset (List ℕ) :=
  (univ.filter fun S => x S = true).map (Function.Embedding.subtype (· ∈ C.toFinset))

theorem card_marked (x : ↥C.toFinset → Bool) : #(marked x) = BitString.weight x := by
  rw [marked, card_map, BitString.weight]

/-- A zero syndrome is equivalent to even incidence at every element. -/
theorem syndrome_eq_zero_iff (x : ↥C.toFinset → Bool) :
    Code.syndrome (checkMatrix C) x = 0 ↔
      ∀ u ∈ C.flatten, Even #((marked x).filter (u ∈ ·)) := by
  rw [Code.syndrome_eq, ← Code.mem_parityCheckCode, Code.mem_parityCheckCode_iff_forall_dotProduct]
  simp only [BitString.dotProduct_eq_parityOn, parityOn, checkMatrix_apply, decide_eq_true_eq,
    Bool.zero_eq_false, decide_eq_false_iff_not, Subtype.forall, List.mem_toFinset, Nat.even_iff,
    marked, filter_map, card_map, Function.comp_def, Function.Embedding.coe_subtype]
  have parity (n : ℕ) : (¬ n % 2 = 1) ↔ n % 2 = 0 := by omega
  exact forall_congr' fun u => forall_congr' fun _ => parity _

private theorem row_count (hC : C.Nodup)
    (hr : ∀ u ∈ C.flatten, C.countP (fun S => decide (u ∈ S)) = 3)
    {u : ℕ} (hu : u ∈ C.flatten) : #(C.toFinset.filter (u ∈ ·)) = 3 := by
  simpa [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hC.filter _),
    List.toFinset_filter] using hr u hu

private theorem count_complement (hC : C.Nodup)
    (hr : ∀ u ∈ C.flatten, C.countP (fun S => decide (u ∈ S)) = 3)
    (hd : D ⊆ C.toFinset) {u : ℕ} (hu : u ∈ C.flatten) :
    #(D.filter (u ∈ ·)) + #((C.toFinset \ D).filter (u ∈ ·)) = 3 := by
  rw [← card_union_of_disjoint (disjoint_sdiff_self_right.mono
      (filter_subset _ D) (filter_subset _ (C.toFinset \ D))),
    ← filter_union, union_sdiff_of_subset hd, row_count hC hr hu]

private theorem incidence_count (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hd : D ⊆ C.toFinset) :
    ∑ u ∈ C.flatten.toFinset, #(D.filter (u ∈ ·)) = 3 * #D := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _S ∈ D, 3 := by
      refine sum_congr rfl fun S hS => ?_
      have hs := List.mem_toFinset.mp (hd hS)
      have h : C.flatten.toFinset.filter (· ∈ S) = S.toFinset := by
        ext u
        simp only [mem_filter, List.mem_toFinset]
        exact and_iff_right_of_imp fun hu => List.mem_flatten.mpr ⟨S, hs, hu⟩
      rw [← card_filter, h, List.toFinset_card_of_nodup (ht S hs).2, (ht S hs).1]
    _ = _ := by simp [Nat.mul_comm]

/-- Every zero-syndrome word has Hamming weight at most two thirds of the block length.
Equality holds precisely when the unmarked triples form an exact cover. -/
theorem kernel_weight (hC : C.Nodup) (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hr : ∀ u ∈ C.flatten, C.countP (fun S => decide (u ∈ S)) = 3)
    {x : ↥C.toFinset → Bool} (hx : Code.syndrome (checkMatrix C) x = 0) :
    3 * BitString.weight x ≤ 2 * C.length ∧
      (3 * BitString.weight x = 2 * C.length ↔ IsExactCover C (C.toFinset \ marked x)) := by
  have he := (syndrome_eq_zero_iff x).mp hx
  let D := marked x
  have hd : D ⊆ C.toFinset := by
    intro S h
    obtain ⟨T, _, rfl⟩ := mem_map.mp h
    exact T.property
  have hlen : #C.flatten.toFinset = C.length := by
    have hc := incidence_count ht (Subset.refl C.toFinset)
    rw [sum_const_nat (m := 3) (fun u hu => row_count hC hr (List.mem_toFinset.mp hu)),
      List.toFinset_card_of_nodup hC] at hc
    omega
  have hb (u) (hu : u ∈ C.flatten.toFinset) : #(D.filter (u ∈ ·)) ≤ 2 := by
    have hm := List.mem_toFinset.mp hu
    have := count_complement hC hr hd hm
    obtain ⟨k, hk⟩ : Even #(D.filter (u ∈ ·)) := he u hm
    omega
  have hs : ∑ _u ∈ C.flatten.toFinset, 2 = 2 * #C.flatten.toFinset := by
    simp [Nat.mul_comm]
  rw [← card_marked, ← hlen, ← incidence_count ht hd, ← hs]
  refine ⟨sum_le_sum hb, ?_⟩
  rw [sum_eq_sum_iff_of_le hb, IsExactCover, and_iff_right
    (show ∀ S ∈ C.toFinset \ D, S ∈ C from fun _ h => List.mem_toFinset.mp (mem_sdiff.mp h).1)]
  simp only [List.mem_toFinset]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  have hc := count_complement hC hr hd hu
  exact (show ∀ a b : ℕ, a + b = 3 → (a = 2 ↔ b = 1) by omega) _ _ hc

/-- A codeword of weight at least two thirds of the block length,
in a triple system with three occurrences per element. Columns are ordered triples. -/
@[expose] def HeavyKernel : Set (List (List ℕ)) :=
  {C | C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S => decide (u ∈ S)) = 3) ∧
    ∃ x ∈ Code.parityCheckCode (checkMatrix C), 2 * C.length ≤ 3 * BitString.weight x}

/-- Complementing the support converts threshold witnesses to exact covers and back. -/
theorem heavyKernel_eq : HeavyKernel = ThreeExactCoverRegular := by
  ext C
  refine and_congr_right fun hC => and_congr_right fun ht => and_congr_right fun hr => ?_
  constructor
  · rintro ⟨x, hx, hw⟩
    obtain ⟨hb, iff⟩ := kernel_weight hC ht hr (x := x) (by
      rwa [Code.syndrome_eq, ← Code.mem_parityCheckCode])
    exact ⟨_, iff.mp (le_antisymm hb hw)⟩
  · rintro ⟨E, hE, h⟩
    have hs : E ⊆ C.toFinset := fun _ hx => List.mem_toFinset.mpr (hE _ hx)
    let x := fun S : ↥C.toFinset => decide (S.val ∉ E)
    have hm : marked x = C.toFinset \ E := by
      ext S
      simp [marked, x, mem_sdiff, and_comm]
    have hx : Code.syndrome (checkMatrix C) x = 0 := by
      rw [syndrome_eq_zero_iff, hm]
      intro u hu
      have := count_complement hC hr hs hu
      rw [h u hu] at this
      exact ⟨1, by omega⟩
    refine ⟨x, ?_, ((kernel_weight hC ht hr hx).2.mpr ?_).ge⟩
    · rwa [Code.mem_parityCheckCode, ← Code.syndrome_eq]
    rw [hm, Finset.sdiff_sdiff_eq_self hs]
    exact ⟨hE, h⟩

/-- Deciding attainment of the sharp kernel weight bound is NP-complete. -/
theorem HeavyKernel.npComplete : NPComplete encNatSetList HeavyKernel :=
  heavyKernel_eq.symm ▸ ThreeExactCoverRegular_npComplete

end Cslib.Complexity.ThreeExactCoverRegular
