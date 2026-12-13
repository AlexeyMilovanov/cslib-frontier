/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Association-list lookup and `List.find?` under lawful `BEq`

Provides congruence lemmas `List.lookup_beq_congr`, `List.contains_beq_congr`, and
`List.idxOf_beq_congr` for swapping between equivalent lawful `BEq` instances (such as
`List.instBEq`, `instBEqProd`, and `instBEqOfDecidableEq`), together with `List.find?_of_mem_map`,
`List.find?_eq_some_of_nodup_map`, and `List.pairLookup_mem` for extracting witnesses from
`List.find?`-based lookups.
-/

public section

namespace List

/-- Looking up a key in an association list does not depend on which lawful `BEq` instance is
used. -/
theorem lookup_beq_congr {α β : Type*} (inst₁ : BEq α) [hL₁ : @LawfulBEq α inst₁]
    (inst₂ : BEq α) [hL₂ : @LawfulBEq α inst₂] (k : α) (l : List (α × β)) :
    @List.lookup α β inst₁ k l = @List.lookup α β inst₂ k l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hbeq : @BEq.beq α inst₁ k hd.1 = @BEq.beq α inst₂ k hd.1 :=
      Bool.eq_iff_iff.mpr
        ((@beq_iff_eq α inst₁ hL₁ k hd.1).trans (@beq_iff_eq α inst₂ hL₂ k hd.1).symm)
    simp only [List.lookup, hbeq, ih]

/-- Membership tests via `List.contains` do not depend on which lawful `BEq` instance is used. -/
theorem contains_beq_congr {α : Type*} (inst₁ : BEq α) [hL₁ : @LawfulBEq α inst₁]
    (inst₂ : BEq α) [hL₂ : @LawfulBEq α inst₂] (l : List α) (x : α) :
    @List.contains α inst₁ l x = @List.contains α inst₂ l x :=
  Bool.eq_iff_iff.mpr ((@List.contains_iff_mem α inst₁ _ _ _).trans
    (@List.contains_iff_mem α inst₂ _ _ _).symm)

/-- Finding an element's index via `List.idxOf` does not depend on which lawful `BEq` instance is
used. -/
theorem idxOf_beq_congr {α : Type*} (inst₁ : BEq α) [hL₁ : @LawfulBEq α inst₁]
    (inst₂ : BEq α) [hL₂ : @LawfulBEq α inst₂] (x : α) (l : List α) :
    @List.idxOf α inst₁ x l = @List.idxOf α inst₂ x l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hbeq : @BEq.beq α inst₁ hd x = @BEq.beq α inst₂ hd x :=
      Bool.eq_iff_iff.mpr
        ((@beq_iff_eq α inst₁ hL₁ hd x).trans (@beq_iff_eq α inst₂ hL₂ hd x).symm)
    simp only [List.idxOf_cons, hbeq, ih]

/-- If `b` occurs in `l.map f`, then `l.find? (fun x => f x == b)` returns an element `y ∈ l`
with `f y = b`. -/
theorem find?_of_mem_map {α β : Type*} [BEq β] [LawfulBEq β] {l : List α} {f : α → β} {b : β}
    (hb : b ∈ l.map f) : ∃ y ∈ l, l.find? (fun x => f x == b) = some y ∧ f y = b := by
  have ⟨x, hx, hfx⟩ := List.mem_map.1 hb
  subst hfx
  cases hf : l.find? (fun y => f y == f x) with
  | none =>
    exact absurd (List.find?_eq_none.1 hf x hx) (by simp)
  | some y =>
    have hy := List.find?_some hf
    exact ⟨y, List.mem_of_find?_eq_some hf, rfl, beq_iff_eq.1 hy⟩

/-- If `l.map f` has no duplicates and `x ∈ l`, then `l.find? (fun u => decide (f u = f x))`
returns `some x`. -/
theorem find?_eq_some_of_nodup_map {α β : Type*} [DecidableEq β] {l : List α} {f : α → β}
    (hnd : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun u => decide (f u = f x)) = some x := by
  obtain ⟨y, hy, hf, hfy⟩ := @find?_of_mem_map α β instBEqOfDecidableEq inferInstance l f (f x)
    (List.mem_map.2 ⟨x, hx, rfl⟩)
  exact List.inj_on_of_nodup_map hnd hy hx hfy ▸ hf

/-- If an association list `l` contains an entry with key `x`, looking up `x` via `List.find?`
with default `d` yields a pair in `l`. -/
theorem pairLookup_mem {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)} {x : α} (d : β)
    (h : ∃ k, (x, k) ∈ l) : (x, ((l.find? (·.1 == x)).map (·.2)).getD d) ∈ l := by
  have ⟨k, hk⟩ := h
  have ⟨⟨a, b⟩, hy, hf, hax⟩ :=
    find?_of_mem_map (f := Prod.fst) (List.mem_map.2 ⟨(x, k), hk, rfl⟩)
  cases hax
  rw [hf]
  exact hy

end List
