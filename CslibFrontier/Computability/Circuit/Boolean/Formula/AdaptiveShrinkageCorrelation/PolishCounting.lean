/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Init

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix-free Polish counting of De Morgan formulas

This module proves an explicit upper bound on the number of `k`-variable Boolean functions
computable by a negation-normal-form De Morgan formula (`DMFormula k`) of leaf size at most `L`.
Every non-constant sibling-clean formula is encoded as a prefix-free Polish bitstring of exact
length `L * (4 + Nat.clog 2 k) - 2`, yielding at most `2 ^ (L * (4 + Nat.clog 2 k) + 2)` distinct
`k`-bit Boolean functions across all leaf sizes `≤ L`.

## Main results

* `Cslib.Circuits.Boolean.card_dmFormula_eval_le`: at most `2 ^ (L * (4 + Nat.clog 2 k) + 2)`
  distinct `k`-bit Boolean functions are computed by a `DMFormula k` of leaf size at most `L`.

## Implementation notes

* Constants are separated into a 2-element set `{fun _ => false, fun _ => true}` while every
  non-constant formula is first normalized by `DMFormula.siblingClean` so that no internal node
  contains a constant child; this guarantees exact Polish code length
  `F.leafSize * (4 + Nat.clog 2 k) - 2`.
* Prefix-free injectivity (`polishEncode_prefix_inj`) is proved by structural induction on the
  left formula over arbitrary suffixes `r₁, r₂`, avoiding an explicit parser.

## References

* [KomargodskiRaz2013]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function
open Cslib.Circuits.Formula.Hastad

variable {k : ℕ}

/-- Fixed-width little-endian binary encoding of `a` in `d` bits. -/
private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, a => (a % 2 == 1) :: natToBits d (a / 2)

private theorem length_natToBits (d a : ℕ) : (natToBits d a).length = d := by
  fun_induction natToBits d a with
  | case1 => rfl
  | case2 _ _ ih => simp [ih]

private theorem natToBits_inj {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (h : natToBits d a = natToBits d b) : a = b := by
  fun_induction natToBits d a generalizing b with
  | case1 =>
    simp at ha hb
    omega
  | case2 d a ih =>
    simp only [natToBits, List.cons.injEq] at h
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hdiv := ih (by omega) (by omega) h.2
    have hmod : a % 2 = b % 2 := by
      have h1 := h.1
      by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
    omega

/-- Prefix-free Polish bitstring encoding of a non-constant `DMFormula k`:
`false :: pos :: natToBits (clog 2 k) i` for literals, `true :: false :: ...` for `and`, and
`true :: true :: ...` for `or`. -/
private def polishEncode : DMFormula k → List Bool
  | .const _ => []
  | .lit i pos => false :: pos :: natToBits (Nat.clog 2 k) i.val
  | .and A B => true :: false :: (polishEncode A ++ polishEncode B)
  | .or A B => true :: true :: (polishEncode A ++ polishEncode B)

private theorem length_polishEncode_add_two {F : DMFormula k}
    (hc : F.IsSiblingClean) (hnc : ∀ c, F ≠ .const c) :
    (polishEncode F).length + 2 = F.leafSize * (4 + Nat.clog 2 k) := by
  cases hc with
  | const c => exact (hnc c rfl).elim
  | lit i pos =>
    simp only [polishEncode, List.length_cons, length_natToBits, DMFormula.leafSize_lit]
    ring
  | and hA hB hncA hncB _ _ =>
    have hlenA := length_polishEncode_add_two hA hncA
    have hlenB := length_polishEncode_add_two hB hncB
    simp only [polishEncode, List.length_cons, List.length_append, DMFormula.leafSize_and]
    linarith
  | or hA hB hncA hncB _ _ =>
    have hlenA := length_polishEncode_add_two hA hncA
    have hlenB := length_polishEncode_add_two hB hncB
    simp only [polishEncode, List.length_cons, List.length_append, DMFormula.leafSize_or]
    linarith

private theorem polishEncode_prefix_inj {F₁ F₂ : DMFormula k}
    (hc₁ : F₁.IsSiblingClean) (hnc₁ : ∀ c, F₁ ≠ .const c)
    (hc₂ : F₂.IsSiblingClean) (hnc₂ : ∀ c, F₂ ≠ .const c)
    {r₁ r₂ : List Bool} (heq : polishEncode F₁ ++ r₁ = polishEncode F₂ ++ r₂) :
    F₁ = F₂ ∧ r₁ = r₂ := by
  induction hc₁ generalizing F₂ r₁ r₂ with
  | const c => exact (hnc₁ c rfl).elim
  | lit i₁ p₁ =>
    cases hc₂ with
    | const c => exact (hnc₂ c rfl).elim
    | lit i₂ p₂ =>
      simp only [polishEncode, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨_, hp, hrest⟩
      rcases List.append_inj hrest (by simp [length_natToBits]) with ⟨hbits, hr⟩
      have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog one_lt_two k
      have hi : i₁ = i₂ := Fin.ext (natToBits_inj (lt_of_lt_of_le i₁.isLt hk)
        (lt_of_lt_of_le i₂.isLt hk) hbits)
      subst hp
      subst hi
      exact ⟨rfl, hr⟩
    | and _ _ _ _ _ _ | or _ _ _ _ _ _ => simp [polishEncode] at heq
  | and hA₁ hB₁ hncA₁ hncB₁ _ _ ihA ihB =>
    cases hc₂ with
    | const c => exact (hnc₂ c rfl).elim
    | lit _ _ | or _ _ _ _ _ _ => simp [polishEncode] at heq
    | and hA₂ hB₂ hncA₂ hncB₂ _ _ =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, List.append_assoc] at heq
      obtain ⟨_, _, hbody⟩ := heq
      obtain ⟨rfl, hrest⟩ := ihA hncA₁ hA₂ hncA₂ hbody
      obtain ⟨rfl, hr⟩ := ihB hncB₁ hB₂ hncB₂ hrest
      exact ⟨rfl, hr⟩
  | or hA₁ hB₁ hncA₁ hncB₁ _ _ ihA ihB =>
    cases hc₂ with
    | const c => exact (hnc₂ c rfl).elim
    | lit _ _ | and _ _ _ _ _ _ => simp [polishEncode] at heq
    | or hA₂ hB₂ hncA₂ hncB₂ _ _ =>
      simp only [polishEncode, List.cons_append, List.cons.injEq, List.append_assoc] at heq
      obtain ⟨_, _, hbody⟩ := heq
      obtain ⟨rfl, hrest⟩ := ihA hncA₁ hA₂ hncA₂ hbody
      obtain ⟨rfl, hr⟩ := ihB hncB₁ hB₂ hncB₂ hrest
      exact ⟨rfl, hr⟩

private theorem card_dmFormula_exact_le (s : ℕ) (S : Finset (BooleanFunction k))
    (hS : ∀ f ∈ S, ∃ F : DMFormula k, F.IsSiblingClean ∧ (∀ c, F ≠ .const c) ∧
      F.leafSize = s ∧ F.eval = f) :
    #S ≤ 2 ^ (s * (4 + Nat.clog 2 k)) := by
  classical
  let N := s * (4 + Nat.clog 2 k)
  let encFun : (f : BooleanFunction k) → f ∈ S → BitString N := fun f hf =>
    fun idx => (polishEncode (hS f hf).choose).getD idx.val false
  -- Injectivity of fixed-width zero-padded Polish encodings on `S`.
  have hinj : ∀ f₁ (hf₁ : f₁ ∈ S) f₂ (hf₂ : f₂ ∈ S), encFun f₁ hf₁ = encFun f₂ hf₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨hc₁, hnc₁, hsz₁, hev₁⟩ := (hS f₁ hf₁).choose_spec
    obtain ⟨hc₂, hnc₂, hsz₂, hev₂⟩ := (hS f₂ hf₂).choose_spec
    have hlen₁ : (polishEncode (hS f₁ hf₁).choose).length + 2 = N := by
      rw [length_polishEncode_add_two hc₁ hnc₁, hsz₁]
    have hlen₂ : (polishEncode (hS f₂ hf₂).choose).length + 2 = N := by
      rw [length_polishEncode_add_two hc₂ hnc₂, hsz₂]
    have hlist : polishEncode (hS f₁ hf₁).choose = polishEncode (hS f₂ hf₂).choose := by
      apply List.ext_getElem (by omega)
      intro i hi₁ hi₂
      have hiN : i < N := by omega
      have hidx : (polishEncode (hS f₁ hf₁).choose).getD i false =
          (polishEncode (hS f₂ hf₂).choose).getD i false := congrFun heq ⟨i, hiN⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] at hidx
      exact hidx
    have hF : (hS f₁ hf₁).choose = (hS f₂ hf₂).choose :=
      (polishEncode_prefix_inj hc₁ hnc₁ hc₂ hnc₂ (r₁ := []) (r₂ := [])
        (by simpa using hlist)).1
    rw [← hev₁, ← hev₂, hF]
  calc #S ≤ #(Finset.univ : Finset (BitString N)) :=
        card_le_card_of_injOn (fun f => if h : f ∈ S then encFun f h else fun _ => false)
          (fun _ _ => mem_univ _)
          (fun f₁ hf₁ f₂ hf₂ h => by
            simp only [mem_coe] at hf₁ hf₂
            dsimp only at h
            simp only [hf₁, hf₂, ↓reduceDIte] at h
            exact hinj f₁ hf₁ f₂ hf₂ h)
    _ = 2 ^ N := by simp [BitString]

private theorem sum_Icc_two_pow_mul_le {D : ℕ} (hD : 1 ≤ D) :
    ∀ M : ℕ, ∑ s ∈ Finset.Icc 1 M, 2 ^ (s * D) ≤ 2 ^ (M * D + 1)
  | 0 => by simp
  | M + 1 => by
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp)]
    have hle : M * D + 1 ≤ (M + 1) * D := by nlinarith
    calc 2 ^ ((M + 1) * D) + ∑ s ∈ Finset.Icc 1 M, 2 ^ (s * D)
        ≤ 2 ^ ((M + 1) * D) + 2 ^ (M * D + 1) :=
          Nat.add_le_add_left (sum_Icc_two_pow_mul_le hD M) _
      _ ≤ 2 ^ ((M + 1) * D) + 2 ^ ((M + 1) * D) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hle) _
      _ = 2 ^ ((M + 1) * D + 1) := by ring

/-- **Prefix-free Polish counting of `DMFormula k`**: any family of `k`-bit Boolean functions
computed by `DMFormula k` formulas of leaf size at most `L` has cardinality at most
`2 ^ (L * (4 + Nat.clog 2 k) + 2)`. -/
theorem card_dmFormula_eval_le (k L : ℕ) (S : Finset (BooleanFunction k))
    (hS : ∀ f ∈ S, ∃ F : DMFormula k, F.leafSize ≤ L ∧ F.eval = f) :
    #S ≤ 2 ^ (L * (4 + Nat.clog 2 k) + 2) := by
  classical
  let D := 4 + Nat.clog 2 k
  let Sc : Finset (BooleanFunction k) := {fun _ => false, fun _ => true}
  let Ts : ℕ → Finset (BooleanFunction k) := fun s =>
    S.filter (fun f => ∃ F : DMFormula k, F.IsSiblingClean ∧ (∀ c, F ≠ .const c) ∧
      F.leafSize = s ∧ F.eval = f)
  -- Partition `S` into constant functions and sibling-clean formulas stratified by exact leaf size.
  have hsub : S ⊆ Sc ∪ (Finset.Icc 1 L).biUnion Ts := by
    intro f hf
    obtain ⟨F, hFL, rfl⟩ := hS f hf
    let G := F.siblingClean
    have hGL : G.leafSize ≤ L := (DMFormula.leafSize_siblingClean_le F).trans hFL
    have hGe : G.eval = F.eval := funext (DMFormula.eval_siblingClean F)
    have hGc : G.IsSiblingClean := DMFormula.isSiblingClean_siblingClean F
    cases hG : G with
    | const c =>
      refine mem_union_left _ ?_
      have heq : F.eval = fun _ => c := by
        rw [← hGe, hG]
        funext x
        exact DMFormula.eval_const c x
      rw [heq]
      cases c <;> simp [Sc]
    | lit _ _ | and _ _ | or _ _ =>
      have hnc : ∀ c, G ≠ .const c := by
        rw [hG]
        intro c h
        cases h
      have hs1 : 1 ≤ G.leafSize := DMFormula.one_le_leafSize_of_isSiblingClean hGc hnc
      refine mem_union_right _ (mem_biUnion.mpr ⟨G.leafSize, mem_Icc.mpr ⟨hs1, hGL⟩, ?_⟩)
      exact mem_filter.mpr ⟨hf, G, hGc, hnc, rfl, hGe⟩
  have hconst : #Sc ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h2le : 2 ≤ 2 ^ (L * D + 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_add_left 1 (L * D))
  calc #S ≤ #(Sc ∪ (Finset.Icc 1 L).biUnion Ts) := card_le_card hsub
    _ ≤ #Sc + ∑ s ∈ Finset.Icc 1 L, #(Ts s) :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ 2 + ∑ s ∈ Finset.Icc 1 L, 2 ^ (s * D) :=
        Nat.add_le_add hconst (sum_le_sum fun s _ =>
          card_dmFormula_exact_le s (Ts s) (fun _ hf => (mem_filter.mp hf).2))
    _ ≤ 2 + 2 ^ (L * D + 1) := Nat.add_le_add_left (sum_Icc_two_pow_mul_le (by omega) L) 2
    _ ≤ 2 ^ (L * D + 1) + 2 ^ (L * D + 1) := Nat.add_le_add_right h2le _
    _ = 2 ^ (L * D + 2) := by ring

end Cslib.Circuits.Boolean
