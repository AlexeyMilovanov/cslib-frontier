/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.RealizePPT

/-!
# Deterministic coalition extension for threshold reductions

Static-corruption threshold reductions pad a corrupted party list `corrupt` of size at most `t`
(with indices `< N`) to exact size `t` by appending the first `t - corrupt.length`
uncorrupted indices from `List.range N`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.extendCorruptList`: deterministically extend `corrupt` to
  length `t` using unused indices from `0 ..< N`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.extendCorruptList_nodup`, `.extendCorruptList_lt`,
  `.extendCorruptList_length`: structural properties of the extended coalition list.
* `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_extendCorruptList`,
  `.computableInPolyTime_extendCorruptList_unary`: uniform polynomial-time certificates for binary
  (`encList encNat`) and unary (`encList encUnary`) index lists.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Turing.MultiTapeTM

/-- Computably extend a list `corrupt` of party indices `< N` to length `t` by appending the first
`t - corrupt.length` uncorrupted indices from `List.range N`. -/
@[expose] def extendCorruptList (N t : ℕ) (corrupt : List ℕ) : List ℕ :=
  corrupt ++ ((List.range N).filter fun i => !corrupt.contains i).take (t - corrupt.length)

/-- Extending a duplicate-free list preserves duplicate-freeness. -/
theorem extendCorruptList_nodup {N t : ℕ} {corrupt : List ℕ} (hnd : corrupt.Nodup) :
    (extendCorruptList N t corrupt).Nodup := by
  unfold extendCorruptList
  refine List.nodup_append.mpr ⟨hnd, (List.nodup_range.filter _).take, fun a ha b hb hab => ?_⟩
  subst hab
  have hmem := List.mem_filter.mp (List.mem_of_mem_take hb)
  have hnot : a ∉ corrupt := by simpa [List.contains_eq_mem] using hmem.2
  exact hnot ha

/-- Every index in `extendCorruptList N t corrupt` is `< N` when every index of `corrupt` is. -/
theorem extendCorruptList_lt {N t : ℕ} {corrupt : List ℕ}
    (hlt : ∀ i ∈ corrupt, i < N) {i : ℕ} (hi : i ∈ extendCorruptList N t corrupt) :
    i < N := by
  rcases List.mem_append.mp hi with h | h
  · exact hlt i h
  · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1

/-- Whenever `corrupt.length ≤ t ≤ N`, `extendCorruptList N t corrupt` has exact length `t`. -/
theorem extendCorruptList_length {N t : ℕ} {corrupt : List ℕ}
    (ht : t ≤ N) (hlen : corrupt.length ≤ t) :
    (extendCorruptList N t corrupt).length = t := by
  unfold extendCorruptList
  set avail := (List.range N).filter fun i => !corrupt.contains i
  have hsub : List.range N ⊆ avail ++ corrupt := by
    intro x hx
    by_cases hxm : x ∈ corrupt
    · exact List.mem_append_right _ hxm
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simpa⟩)
  have hc : (List.range N).toFinset.card ≤ (avail ++ corrupt).toFinset.card :=
    Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hc
  have hcard : N ≤ avail.length + corrupt.length :=
    hc.trans ((List.toFinset_card_le _).trans (by rw [List.length_append]))
  rw [List.length_append, List.length_take_of_le (by omega)]
  omega

/-- `extendCorruptList` is polynomial-time computable on binary-encoded party lists. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_extendCorruptList {α : Type} {input : α ↪ List Bool}
    {N t : α → ℕ} {corrupt : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hcorrupt : ComputableInPolyTime corrupt input (encList encNat)) :
    ComputableInPolyTime (fun a => extendCorruptList (N a) (t a) (corrupt a))
      input (encList encNat) := by
  have _ := ComputableInPolyTime.range_binary
  realize_ppt [extendCorruptList]

/-- `extendCorruptList` is polynomial-time computable on unary-encoded party lists. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_extendCorruptList_unary {α : Type} {input : α ↪ List Bool}
    {N t : α → ℕ} {corrupt : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hcorrupt : ComputableInPolyTime corrupt input (encList encUnary)) :
    ComputableInPolyTime (fun a => extendCorruptList (N a) (t a) (corrupt a))
      input (encList encUnary) := by
  realize_ppt [extendCorruptList]

end Cslib.Crypto.Protocols.Threshold
