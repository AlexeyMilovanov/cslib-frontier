/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.SignCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fixed-Line `O(n log m)` `OrdAlgTree.depth` Upper Bound for Planar Hopcroft Incidence

Constructs an explicit canonical `Cslib.BSS.OrdAlgTree` deciding Hopcroft incidence against any
fixed family of `m` affine lines `L : Fin m → AffineLineR2` on arbitrary `n`-point inputs in
depth at most `n * (10 * (Nat.log 2 (m ^ 2 + m) + 1))`.

This upper bound separates Erickson's `Ω(n^(4/3))` monochromatic sign-cover work lower bound
(`MonochromaticSignCover.work` / `SignCoverCertifiedOrdAlgTree.leafWork`) from fixed-line
non-uniform `OrdAlgTree.depth`.

## Main results

* `Cslib.Incidence.exists_fixedLines_ordAlgTree_depth_le`: for any fixed family of `m` affine
  lines `L : Fin m → AffineLineR2` and any `n : ℕ`, there exists an
  `OrdAlgTree ℝ (HopcroftCoord 2 n m) Bool` deciding `HasIncidence` against `L` on every
  `P : Fin n → Fin 2 → ℝ` with depth at most `n * (10 * (Nat.log 2 (m ^ 2 + m) + 1))`.

## Implementation notes

* The line arrangement induces at most `m ^ 2 + m` critical `x`-coordinates (pairwise
  intersections of non-vertical lines together with vertical lines). Within each critical-free
  open vertical slab `(lo, hi)`, the vertical order of non-vertical lines is invariant, so the
  vertical order at `slabMidpoint lo hi` transfers to every `x ∈ (lo, hi)`.
* Each point `P i` is tested in `O(log m)` depth via two nested binary searches (`binSearchX`
  followed by `binSearchLines`), and the `n` point trees are sequentially short-circuited via
  `combinePointTrees` / `bindFalse`.
* `pairwise_midpoint_split` and `log_two_le_of_le_div_two` factor the shared list-splitting and
  logarithmic-depth induction steps across `binSearchLines` and `binSearchX`.
-/

public section

namespace Cslib.Incidence

open Cslib.BSS (AlgArg AlgTree OrdAlgTree)

section Combinators

variable {σ : Type*}

/-- Shared logarithmic halving bound for balanced binary search tree depth inductions. -/
private theorem log_two_le_of_le_div_two {len k : ℕ} (hlen : 2 ≤ len) (hk : k ≤ len / 2) :
    Nat.log 2 k + 1 ≤ Nat.log 2 len := by
  have hlog_pos : 1 ≤ Nat.log 2 len := Nat.log_pos (by decide) hlen
  have hlog_half : Nat.log 2 (len / 2) + 1 = Nat.log 2 len := by
    have hdiv := Nat.log_div_base 2 len
    omega
  have hmono : Nat.log 2 k ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hk
  omega

/-- Shared midpoint split of a nonempty `Pairwise`-ordered list `hd :: tl`. -/
private theorem pairwise_midpoint_split {α : Type*} {R : α → α → Prop}
    (hd : α) (tl : List α) (d : α) (hpair : (hd :: tl).Pairwise R) :
    hd :: tl =
        (hd :: tl).take ((hd :: tl).length / 2) ++
          [(hd :: tl).getD ((hd :: tl).length / 2) d] ++
          (hd :: tl).drop ((hd :: tl).length / 2 + 1) ∧
      (hd :: tl).getD ((hd :: tl).length / 2) d ∈ hd :: tl ∧
      (∀ a ∈ (hd :: tl).take ((hd :: tl).length / 2),
        R a ((hd :: tl).getD ((hd :: tl).length / 2) d)) ∧
      (∀ b ∈ (hd :: tl).drop ((hd :: tl).length / 2 + 1),
        R ((hd :: tl).getD ((hd :: tl).length / 2) d) b) := by
  set L := hd :: tl
  set mid := L.length / 2
  have hmid_lt : mid < L.length := Nat.div_lt_self (by simp [L]) (by decide)
  set piv := L.getD mid d
  have hpiv_eq : piv = L[mid] := by
    simp only [piv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt, Option.getD_some]
  have hpiv_mem : piv ∈ L := hpiv_eq ▸ List.getElem_mem hmid_lt
  set left := L.take mid
  set right := L.drop (mid + 1)
  have hsplit : L = left ++ [piv] ++ right := by
    simp only [left, right, piv, hpiv_eq, List.append_assoc, List.singleton_append]
    exact (List.take_append_drop mid L).symm.trans (by
      congr 1
      exact (List.cons_getElem_drop_succ (h := hmid_lt)).symm)
  have hpair_split : (left ++ [piv] ++ right).Pairwise R := hsplit ▸ hpair
  have h1 := List.pairwise_append.mp hpair_split
  have h2 := List.pairwise_append.mp h1.left
  refine ⟨hsplit, hpiv_mem, ?_, ?_⟩
  · intro a ha
    exact h2.right.right a ha piv (List.mem_singleton.mpr rfl)
  · intro b hb
    exact h1.right.right piv (List.mem_append_right _ (List.mem_singleton.mpr rfl)) b hb

/-- Replace every `.leaf false` in `T` with `k`, preserving scope indexing. -/
private def bindFalse (k : ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m) :
    {m : ℕ} → OrdAlgTree ℝ σ (fun _ => Bool) m → OrdAlgTree ℝ σ (fun _ => Bool) m
  | _, .leaf true => .leaf true
  | _, .leaf false => k
  | _, .comp op a b next => .comp op a b (bindFalse k next)
  | _, .branch kind v yes no => .branch kind v (bindFalse k yes) (bindFalse k no)

private theorem depth_bindFalse_le (k : ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    {d : ℕ} (hk : ∀ m, (k (m := m)).depth ≤ d) :
    ∀ {m : ℕ} (T : OrdAlgTree ℝ σ (fun _ => Bool) m),
      (bindFalse k T).depth ≤ T.depth + d
  | _, .leaf true => by simp [bindFalse]
  | m, .leaf false => by
      simpa [bindFalse] using hk m
  | _, .comp op a b next => by
      simp only [bindFalse, AlgTree.depth_comp]
      have ih := depth_bindFalse_le k hk next
      omega
  | _, .branch kind v yes no => by
      simp only [bindFalse, AlgTree.depth_branch]
      have ih1 := depth_bindFalse_le k hk yes
      have ih2 := depth_bindFalse_le k hk no
      omega

private theorem evalFrom_bindFalse (k : ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (x : σ → ℝ) (b₂ : Bool)
    (hk : ∀ {m : ℕ} (vals : Fin m → ℝ), (k (m := m)).evalFrom x vals = some b₂) :
    ∀ {m : ℕ} (T : OrdAlgTree ℝ σ (fun _ => Bool) m) (vals : Fin m → ℝ) (b₁ : Bool),
      T.evalFrom x vals = some b₁ →
      (bindFalse k T).evalFrom x vals = some (b₁ || b₂)
  | _, .leaf true, vals, b₁, h => by
      rw [AlgTree.evalFrom_leaf] at h
      have hb : true = b₁ := Option.some.inj h
      subst hb
      rw [bindFalse, AlgTree.evalFrom_leaf]
      rfl
  | _, .leaf false, vals, b₁, h => by
      rw [AlgTree.evalFrom_leaf] at h
      have hb : false = b₁ := Option.some.inj h
      subst hb
      simpa only [bindFalse, Bool.false_or] using hk vals
  | _, .comp op a b next, vals, b₁, h => by
      cases op with
      | add =>
        rw [AlgTree.evalFrom_comp_add] at h
        rw [bindFalse, AlgTree.evalFrom_comp_add]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | sub =>
        rw [AlgTree.evalFrom_comp_sub] at h
        rw [bindFalse, AlgTree.evalFrom_comp_sub]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | mul =>
        rw [AlgTree.evalFrom_comp_mul] at h
        rw [bindFalse, AlgTree.evalFrom_comp_mul]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | div =>
        classical
        rw [AlgTree.evalFrom_comp_div] at h
        rw [bindFalse, AlgTree.evalFrom_comp_div]
        by_cases h0 : b.eval x vals = 0
        · simp only [h0, ↓reduceIte] at h
          cases h
        · simp only [h0, ↓reduceIte] at h ⊢
          exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
  | _, .branch kind v yes no, vals, b₁, h => by
      classical
      rw [AlgTree.evalFrom_branch] at h
      rw [bindFalse, AlgTree.evalFrom_branch]
      split_ifs at h ⊢ with hb
      · exact evalFrom_bindFalse k x b₂ hk yes vals b₁ h
      · exact evalFrom_bindFalse k x b₂ hk no vals b₁ h

/-- Binary search tree comparing `y` against a sorted list of lines `(slope, intercept)` at input
coordinates `(xCoord, yCoord)`, assuming the line values `m * x + c` are nondecreasing along
`ls`. -/
private def binSearchLines (xCoord yCoord : σ) :
    List (ℝ × ℝ) → {m : ℕ} → OrdAlgTree ℝ σ (fun _ => Bool) m
  | [], _ => .leaf false
  | hd :: tl, m =>
      let ls := hd :: tl
      let mid := ls.length / 2
      let piv := ls.getD mid (0, 0)
      let left := ls.take mid
      let right := ls.drop (mid + 1)
      -- vals[m]     = piv.fst * x
      -- vals[m + 1] = piv.fst * x + piv.snd
      -- vals[m + 2] = y - (piv.fst * x + piv.snd)
      -- vals[m + 3] = (piv.fst * x + piv.snd) - y
      .comp .mul (.const piv.fst) (.input xCoord)
        (.comp .add (.val (Fin.last m)) (.const piv.snd)
          (.comp .sub (.input yCoord) (.val (Fin.last (m + 1)))
            (.branch .pos (.val (Fin.last (m + 2)))
              (binSearchLines xCoord yCoord right)
              (.comp .sub (.val (Fin.last (m + 1)).castSucc) (.input yCoord)
                (.branch .pos (.val (Fin.last (m + 3)))
                  (binSearchLines xCoord yCoord left)
                  (.leaf true))))))
termination_by ls _ => ls.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]
    omega
  · simp only [List.length_take, List.length_cons]
    omega

private theorem depth_binSearchLines_le (xCoord yCoord : σ) :
    ∀ (ls : List (ℝ × ℝ)) (m : ℕ),
      (binSearchLines xCoord yCoord ls (m := m)).depth ≤ 6 * (Nat.log 2 ls.length + 1) := by
  intro ls
  induction hlen : ls.length using Nat.strong_induction_on generalizing ls with
  | ind len ih =>
    intro m
    cases ls with
    | nil => simp [binSearchLines]
    | cons hd tl =>
      have hpos : 0 < (hd :: tl).length := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
      rw [binSearchLines.eq_def]
      simp only [AlgTree.depth_comp, AlgTree.depth_branch, AlgTree.depth_leaf]
      set mid := (hd :: tl).length / 2
      set left := (hd :: tl).take mid
      set right := (hd :: tl).drop (mid + 1)
      have hleft_len : left.length ≤ len / 2 := by
        simp only [left, List.length_take, mid, hlen]
        omega
      have hright_len : right.length ≤ len / 2 := by
        simp only [right, List.length_drop, mid, hlen]
        omega
      have ihL := ih left.length (by omega) left rfl (m + 4)
      have ihR := ih right.length (by omega) right rfl (m + 3)
      by_cases hlen1 : len = 1
      · have hL0 : left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hR0 : right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hL0, hR0, binSearchLines, hlen1]
      · have hL_log := log_two_le_of_le_div_two (by omega) hleft_len
        have hR_log := log_two_le_of_le_div_two (by omega) hright_len
        omega

private theorem evalFrom_binSearchLines (xCoord yCoord : σ) (x : σ → ℝ) :
    ∀ (ls : List (ℝ × ℝ)) {m : ℕ} (vals : Fin m → ℝ),
      ls.Pairwise (fun a b => a.fst * x xCoord + a.snd ≤ b.fst * x xCoord + b.snd) →
      (binSearchLines xCoord yCoord ls).evalFrom x vals =
        some (open scoped Classical in
          decide (∃ ab ∈ ls, x yCoord = ab.fst * x xCoord + ab.snd)) := by
  intro ls
  induction hlen : ls.length using Nat.strong_induction_on generalizing ls with
  | ind len ih =>
    intro m vals hpair
    classical
    cases ls with
    | nil =>
      rw [binSearchLines, AlgTree.evalFrom_leaf]
      simp
    | cons hd tl =>
      set L := hd :: tl
      set mid := L.length / 2
      set piv := L.getD mid (0, 0)
      set left := L.take mid
      set right := L.drop (mid + 1)
      have hlen_pos : 0 < len := hlen ▸ List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
      obtain ⟨hsplit, hpiv_mem, hleft_le, hright_ge⟩ :=
        pairwise_midpoint_split hd tl (0, 0) hpair
      change L = left ++ [piv] ++ right at hsplit
      change piv ∈ L at hpiv_mem
      change ∀ a ∈ left, a.fst * x xCoord + a.snd ≤ piv.fst * x xCoord + piv.snd at hleft_le
      change ∀ b ∈ right, piv.fst * x xCoord + piv.snd ≤ b.fst * x xCoord + b.snd at hright_ge
      set xv := x xCoord
      set yv := x yCoord
      set pv := piv.fst * xv + piv.snd
      -- Unfold arithmetic nodes computing `yv - pv`
      rw [binSearchLines.eq_def]
      dsimp only
      rw [AlgTree.evalFrom_comp_mul, AlgTree.evalFrom_comp_add,
        AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
      simp only [AlgArg.eval_input, AlgArg.eval_const, AlgArg.eval_val, Cslib.BSS.branchPred_pos,
        Fin.snoc_last]
      split_ifs with hgt
      · -- `yv > pv`: only `right` can contain a match
        have hright_lt : right.length < len := by
          simp only [right, List.length_drop, mid, hlen]
          omega
        rw [ih right.length hright_lt right rfl _ hpair.drop]
        congr 1
        refine decide_eq_decide.mpr ⟨?_, ?_⟩
        · rintro ⟨ab, hab, heq⟩
          exact ⟨ab, hsplit ▸ List.mem_append_right _ hab, heq⟩
        · rintro ⟨ab, hab, heq⟩
          rw [hsplit] at hab
          rcases List.mem_append.mp hab with hlp | hr
          · rcases List.mem_append.mp hlp with hl | hp
            · have := hleft_le ab hl
              linarith
            · rw [List.mem_singleton.mp hp] at heq
              linarith
          · exact ⟨ab, hr, heq⟩
      · rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
        simp only [AlgArg.eval_input, AlgArg.eval_val, Cslib.BSS.branchPred_pos,
          Fin.snoc_last, Fin.snoc_castSucc]
        split_ifs with hlt
        · -- `yv < pv`: only `left` can contain a match
          have hleft_lt : left.length < len := by
            simp only [left, List.length_take, mid, hlen]
            omega
          rw [ih left.length hleft_lt left rfl _ hpair.take]
          congr 1
          refine decide_eq_decide.mpr ⟨?_, ?_⟩
          · rintro ⟨ab, hab, heq⟩
            exact ⟨ab, hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hab), heq⟩
          · rintro ⟨ab, hab, heq⟩
            rw [hsplit] at hab
            rcases List.mem_append.mp hab with hlp | hr
            · rcases List.mem_append.mp hlp with hl | hp
              · exact ⟨ab, hl, heq⟩
              · rw [List.mem_singleton.mp hp] at heq
                linarith
            · have := hright_ge ab hr
              linarith
        · -- `yv = pv`: exact match at `piv`
          rw [AlgTree.evalFrom_leaf]
          congr 1
          symm
          rw [decide_eq_true_iff]
          exact ⟨piv, hpiv_mem, by linarith⟩

/-- Binary search tree on sorted critical `x`-coordinates `xs`, invoking `onEq c` when `x = c`
and `onSlab lo hi` when `x` falls in the open interval `(lo, hi)`. -/
private def binSearchX (xCoord : σ)
    (onEq : ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (onSlab : Option ℝ → Option ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m) :
    List ℝ → Option ℝ → Option ℝ → {m : ℕ} → OrdAlgTree ℝ σ (fun _ => Bool) m
  | [], lo, hi, _ => onSlab lo hi
  | hd :: tl, lo, hi, m =>
      let xs := hd :: tl
      let mid := xs.length / 2
      let piv := xs.getD mid 0
      let left := xs.take mid
      let right := xs.drop (mid + 1)
      .comp .sub (.input xCoord) (.const piv)
        (.branch .pos (.val (Fin.last m))
          (binSearchX xCoord onEq onSlab right (some piv) hi)
          (.comp .sub (.const piv) (.input xCoord)
            (.branch .pos (.val (Fin.last (m + 1)))
              (binSearchX xCoord onEq onSlab left lo (some piv))
              (onEq piv))))
termination_by xs _ _ _ => xs.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]
    omega
  · simp only [List.length_take, List.length_cons]
    omega

private theorem depth_binSearchX_le (xCoord : σ)
    (onEq : ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (onSlab : Option ℝ → Option ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    {dLeaf : ℕ} (hEq : ∀ c m, (onEq c (m := m)).depth ≤ dLeaf)
    (hSlab : ∀ lo hi m, (onSlab lo hi (m := m)).depth ≤ dLeaf) :
    ∀ (xs : List ℝ) (lo hi : Option ℝ) (m : ℕ),
      (binSearchX xCoord onEq onSlab xs lo hi (m := m)).depth ≤
        4 * (Nat.log 2 xs.length + 1) + dLeaf := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    intro lo hi m
    cases xs with
    | nil =>
      simp only [binSearchX]
      have := hSlab lo hi m
      omega
    | cons hd tl =>
      have hpos : 0 < len := by
        rw [← hlen]
        simp
      rw [binSearchX.eq_def]
      simp only [AlgTree.depth_comp, AlgTree.depth_branch]
      set mid := (hd :: tl).length / 2
      set left := (hd :: tl).take mid
      set right := (hd :: tl).drop (mid + 1)
      have hleft_len : left.length ≤ len / 2 := by
        simp only [left, List.length_take, mid, hlen]
        omega
      have hright_len : right.length ≤ len / 2 := by
        simp only [right, List.length_drop, mid, hlen]
        omega
      set piv := (hd :: tl).getD mid 0
      have ihL := ih left.length (by omega) left rfl lo (some piv) (m + 2)
      have ihR := ih right.length (by omega) right rfl (some piv) hi (m + 1)
      have hE := hEq piv (m + 2)
      by_cases hlen1 : len = 1
      · have hL0 : left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hR0 : right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hL0, hR0, binSearchX]
        have hSL := hSlab lo (some piv) (m + 2)
        have hSR := hSlab (some piv) hi (m + 1)
        omega
      · have hL_log := log_two_le_of_le_div_two (by omega) hleft_len
        have hR_log := log_two_le_of_le_div_two (by omega) hright_len
        omega

private theorem evalFrom_binSearchX (xCoord : σ)
    (onEq : ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (onSlab : Option ℝ → Option ℝ → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (x : σ → ℝ) (ans : Bool) (allCrit : Finset ℝ)
    (hEq : ∀ c {m : ℕ} (vals : Fin m → ℝ),
      x xCoord = c → (onEq c (m := m)).evalFrom x vals = some ans)
    (hSlab : ∀ lo hi {m : ℕ} (vals : Fin m → ℝ),
      (∀ a, lo = some a → a < x xCoord) →
      (∀ b, hi = some b → x xCoord < b) →
      (∀ c ∈ allCrit, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → False) →
      (onSlab lo hi (m := m)).evalFrom x vals = some ans) :
    ∀ (xs : List ℝ) (lo hi : Option ℝ) {m : ℕ} (vals : Fin m → ℝ),
      xs.Pairwise (· < ·) →
      (∀ a, lo = some a → a < x xCoord) →
      (∀ b, hi = some b → x xCoord < b) →
      (∀ a, lo = some a → ∀ y ∈ xs, a < y) →
      (∀ b, hi = some b → ∀ y ∈ xs, y < b) →
      (∀ c ∈ allCrit, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → c ∈ xs) →
      (binSearchX xCoord onEq onSlab xs lo hi).evalFrom x vals = some ans := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    intro lo hi m vals hpair hlo hhi hlo_xs hhi_xs hcov
    classical
    cases xs with
    | nil =>
      rw [binSearchX]
      exact hSlab lo hi vals hlo hhi (fun c hc ha hb => absurd (hcov c hc ha hb) List.not_mem_nil)
    | cons hd tl =>
      set L := hd :: tl
      set mid := L.length / 2
      set piv := L.getD mid 0
      set left := L.take mid
      set right := L.drop (mid + 1)
      have hlen_pos : 0 < len := hlen ▸ List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
      obtain ⟨hsplit, hpiv_mem, hleft_lt, hright_gt⟩ :=
        pairwise_midpoint_split hd tl 0 hpair
      have hsplit : L = left ++ [piv] ++ right := hsplit
      set xv := x xCoord
      rw [binSearchX.eq_def]
      dsimp only
      rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
      simp only [AlgArg.eval_input, AlgArg.eval_const, AlgArg.eval_val, Cslib.BSS.branchPred_pos,
        Fin.snoc_last]
      split_ifs with hgt
      · -- `xv > piv`: descend into `right` with lower bound `some piv`
        have hright_lt : right.length < len := by
          simp only [right, List.length_drop, mid, hlen]
          omega
        refine ih right.length hright_lt
          right rfl (some piv) hi _ hpair.drop
          (fun _ h => Option.some.inj h ▸ sub_pos.mp hgt) hhi
          (fun _ h y hy => Option.some.inj h ▸ hright_gt y hy)
          (fun b hb y hy => hhi_xs b hb y (hsplit ▸ List.mem_append_right _ hy)) ?_
        intro c hc hcpiv hchi
        have hclo : ∀ a, lo = some a → a < c := fun a ha =>
          lt_trans (hlo_xs a ha piv hpiv_mem) (hcpiv piv rfl)
        have hcL : c ∈ left ++ [piv] ++ right := hsplit ▸ hcov c hc hclo hchi
        rcases List.mem_append.mp hcL with hlp | hr
        · exfalso
          have hc_le : c ≤ piv := by
            rcases List.mem_append.mp hlp with hl | hp
            · exact (hleft_lt c hl).le
            · rw [List.mem_singleton.mp hp]
          have := hcpiv piv rfl
          linarith
        · exact hr
      · rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
        simp only [AlgArg.eval_input, AlgArg.eval_const, AlgArg.eval_val, Cslib.BSS.branchPred_pos,
          Fin.snoc_last]
        split_ifs with hlt
        · -- `xv < piv`: descend into `left` with upper bound `some piv`
          have hleft_len_lt : left.length < len := by
            simp only [left, List.length_take, mid, hlen]
            omega
          refine ih left.length hleft_len_lt
            left rfl lo (some piv) _ hpair.take
            hlo (fun _ h => Option.some.inj h ▸ sub_pos.mp hlt)
            (fun a ha y hy => hlo_xs a ha y
              (hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hy)))
            (fun _ h y hy => Option.some.inj h ▸ hleft_lt y hy) ?_
          intro c hc hclo hcpiv
          have hchi : ∀ b, hi = some b → c < b := fun b hb =>
            lt_trans (hcpiv piv rfl) (hhi_xs b hb piv hpiv_mem)
          have hcL : c ∈ left ++ [piv] ++ right := hsplit ▸ hcov c hc hclo hchi
          rcases List.mem_append.mp hcL with hlp | hr
          · rcases List.mem_append.mp hlp with hl | hp
            · exact hl
            · exfalso
              have hlt_piv := hcpiv piv rfl
              rw [List.mem_singleton.mp hp] at hlt_piv
              linarith
          · exfalso
            have hlt_piv := hcpiv piv rfl
            have hgt_piv := hright_gt c hr
            linarith
        · -- `xv = piv`: invoke `onEq piv`
          exact hEq piv _ (by linarith)

/-- Representative point inside the open interval `(lo, hi)` (where `a < b` whenever both bounds
are present). -/
private noncomputable def slabMidpoint : Option ℝ → Option ℝ → ℝ
  | none, none => 0
  | some a, none => a + 1
  | none, some b => b - 1
  | some a, some b => (a + b) / 2

private theorem slabMidpoint_in_slab {lo hi : Option ℝ}
    (hlt : ∀ a b, lo = some a → hi = some b → a < b) :
    (∀ a, lo = some a → a < slabMidpoint lo hi) ∧
    (∀ b, hi = some b → slabMidpoint lo hi < b) := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some b =>
      refine ⟨(fun _ h => by cases h), fun b' hb => ?_⟩
      cases hb
      simp [slabMidpoint]
  | some a =>
    cases hi with
    | none =>
      refine ⟨fun a' ha => ?_, (fun _ h => by cases h)⟩
      cases ha
      simp [slabMidpoint]
    | some b =>
      have hab : a < b := hlt a b rfl rfl
      refine ⟨fun a' ha => ?_, fun b' hb => ?_⟩
      · cases ha
        simp only [slabMidpoint]
        linarith
      · cases hb
        simp only [slabMidpoint]
        linarith

/-- Sequentially combine `k ≤ n` single-point decision trees with `bindFalse`. -/
private def combinePointTrees {n : ℕ}
    (singleTree : Fin n → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m) :
    ∀ k : ℕ, k ≤ n → {m : ℕ} → OrdAlgTree ℝ σ (fun _ => Bool) m
  | 0, _, _ => .leaf false
  | k + 1, hk, _ =>
      bindFalse (combinePointTrees singleTree k (Nat.le_of_succ_le hk)) (singleTree ⟨k, hk⟩)

private theorem depth_combinePointTrees_le {n d : ℕ}
    (singleTree : Fin n → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (hsingle : ∀ i m, (singleTree i (m := m)).depth ≤ d) :
    ∀ (k : ℕ) (hk : k ≤ n) (m : ℕ),
      (combinePointTrees singleTree k hk (m := m)).depth ≤ k * d
  | 0, _, _ => by simp [combinePointTrees]
  | k + 1, hk, m => by
    simp only [combinePointTrees]
    have ih := depth_combinePointTrees_le singleTree hsingle k (Nat.le_of_succ_le hk)
    have h1 := depth_bindFalse_le
      (combinePointTrees singleTree k (Nat.le_of_succ_le hk))
      ih (singleTree ⟨k, hk⟩ (m := m))
    have h2 := hsingle ⟨k, hk⟩ m
    have hmul : (k + 1) * d = d + k * d := by ring
    omega

private theorem evalFrom_combinePointTrees {n : ℕ}
    (singleTree : Fin n → ∀ {m : ℕ}, OrdAlgTree ℝ σ (fun _ => Bool) m)
    (x : σ → ℝ) (p : Fin n → Bool)
    (hsingle : ∀ i {m : ℕ} (vals : Fin m → ℝ), (singleTree i).evalFrom x vals = some (p i)) :
    ∀ (k : ℕ) (hk : k ≤ n) {m : ℕ} (vals : Fin m → ℝ),
      (combinePointTrees singleTree k hk).evalFrom x vals =
        some (decide (∃ i : Fin n, i.val < k ∧ p i = true))
  | 0, _, _, vals => by simp [combinePointTrees]
  | k + 1, hk, _, vals => by
    have ih : ∀ {m' : ℕ} (vals' : Fin m' → ℝ),
        (combinePointTrees singleTree k (Nat.le_of_succ_le hk)).evalFrom x vals' =
          some (decide (∃ i : Fin n, i.val < k ∧ p i = true)) :=
      fun vals' => evalFrom_combinePointTrees singleTree x p hsingle k (Nat.le_of_succ_le hk) vals'
    rw [combinePointTrees, evalFrom_bindFalse _ x _ ih _ vals _ (hsingle ⟨k, hk⟩ vals)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun hp => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩)
        (fun ⟨i, hi, hp⟩ => ⟨i, Nat.lt_succ_of_lt hi, hp⟩),
      fun ⟨i, hi, hp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
        (fun hlt => Or.inr ⟨i, hlt, hp⟩)
        (fun heq => Or.inl ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hp))⟩

end Combinators

/-- **Fixed-Line `O(n log m)` `OrdAlgTree.depth` Upper Bound:**
for any fixed family of `m` affine lines `L : Fin m → AffineLineR2` in `ℝ²` and any `n : ℕ`, there
exists a canonical `Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord 2 n m) (fun _ => Bool)` that decides
Hopcroft incidence against `L` on every `P : Fin n → Fin 2 → ℝ` with depth at most
`n * (10 * (Nat.log 2 (m ^ 2 + m) + 1))`. Thus `Ω(n^(4/3))` governs monochromatic sign-cover work
(`MonochromaticSignCover.work` / `SignCoverCertifiedOrdAlgTree.leafWork`) rather than fixed-line
non-uniform `OrdAlgTree.depth`. -/
theorem exists_fixedLines_ordAlgTree_depth_le (n m : ℕ) (L : Fin m → AffineLineR2) :
    ∃ T : OrdAlgTree ℝ (HopcroftCoord 2 n m) (fun _ => Bool),
      T.depth ≤ n * (10 * (Nat.log 2 (m ^ 2 + m) + 1)) ∧
      ∀ P : Fin n → Fin 2 → ℝ,
        T.eval (hopcroftInput P (fun j => (L j).toHyperplane)) =
          some (open scoped Classical in
            decide (HasIncidence P (fun j => (L j).toHyperplane))) := by
  classical
  -- Phase 1: Partition `L` into non-vertical lines, vertical lines, and critical `x`-coordinates
  let nvSet : Finset (ℝ × ℝ) :=
    (Finset.univ.filter fun j : Fin m => ∃ a b, L j = AffineLineR2.nonvert a b).image fun j =>
      match L j with
      | .nonvert a b => (a, b)
      | .vert _ => (0, 0)
  have hnv_mem : ∀ a b : ℝ, (a, b) ∈ nvSet ↔ ∃ j : Fin m, L j = AffineLineR2.nonvert a b := by
    intro a b
    simp only [nvSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨a', b', hj⟩, hpair⟩
      rw [hj] at hpair
      rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, ⟨a, b, hj⟩, by rw [hj]⟩
  have hnv_card : nvSet.card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))
  let vertXs : Finset ℝ :=
    (Finset.univ.filter fun j : Fin m => ∃ x₀, L j = AffineLineR2.vert x₀).image fun j =>
      match L j with
      | .vert x₀ => x₀
      | .nonvert _ _ => 0
  have hvert_mem : ∀ x₀ : ℝ, x₀ ∈ vertXs ↔ ∃ j : Fin m, L j = AffineLineR2.vert x₀ := by
    intro x₀
    simp only [vertXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨x₁, hj⟩, heq⟩
      rw [hj] at heq
      subst heq
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, ⟨x₀, hj⟩, by rw [hj]⟩
  have hvert_card : vertXs.card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))
  let interXs : Finset ℝ :=
    ((nvSet ×ˢ nvSet).filter fun pq => pq.fst.fst ≠ pq.snd.fst).image fun pq =>
      (pq.snd.snd - pq.fst.snd) / (pq.fst.fst - pq.snd.fst)
  have hinter_card : interXs.card ≤ m ^ 2 := by
    calc interXs.card
        ≤ ((nvSet ×ˢ nvSet).filter fun pq => pq.fst.fst ≠ pq.snd.fst).card := Finset.card_image_le
      _ ≤ (nvSet ×ˢ nvSet).card := Finset.card_filter_le _ _
      _ = nvSet.card * nvSet.card := Finset.card_product _ _
      _ ≤ m * m := Nat.mul_le_mul hnv_card hnv_card
      _ = m ^ 2 := (sq m).symm
  let critSet : Finset ℝ := interXs ∪ vertXs
  let xs : List ℝ := critSet.sort (· ≤ ·)
  have hxs_len : xs.length ≤ m ^ 2 + m := by
    rw [Finset.length_sort]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hinter_card hvert_card)
  have hxs_sorted : xs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort critSet (· ≤ ·)).and (Finset.sort_nodup critSet (· ≤ ·))).imp
      fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  -- Phase 2: Sort `nvSet` at any reference `x₀` and prove order transfer across critical-free slabs
  let sortedAt (x₀ : ℝ) : List (ℝ × ℝ) :=
    nvSet.toList.mergeSort (fun a b => decide (a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd))
  have hsortedAt_len : ∀ x₀, (sortedAt x₀).length ≤ m := fun x₀ => by
    simp only [sortedAt, List.length_mergeSort, Finset.length_toList]
    exact hnv_card
  have hsortedAt_mem : ∀ x₀ ab, ab ∈ sortedAt x₀ ↔ ab ∈ nvSet := fun x₀ ab => by
    dsimp only [sortedAt]
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  have hsortedAt_pair : ∀ x₀, (sortedAt x₀).Pairwise
      (fun a b => a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd) := by
    intro x₀
    have hpw := List.pairwise_mergeSort (le := fun a b : ℝ × ℝ =>
      decide (a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd))
      (fun _ _ _ hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun _ _ => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _)
      nvSet.toList
    exact hpw.imp fun h => decide_eq_true_eq.mp h
  have horder_transfer : ∀ (lo hi : Option ℝ) (x : ℝ),
      (∀ a, lo = some a → a < x) → (∀ b, hi = some b → x < b) →
      (∀ c ∈ critSet, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → False) →
      (sortedAt (slabMidpoint lo hi)).Pairwise
        (fun a b => a.fst * x + a.snd ≤ b.fst * x + b.snd) := by
    intro lo hi x hlo hhi hnocrit
    have hmid := slabMidpoint_in_slab (fun a b ha hb => lt_trans (hlo a ha) (hhi b hb))
    set xm := slabMidpoint lo hi
    refine (hsortedAt_pair xm).imp_of_mem fun ha hb hle => ?_
    rename_i p q
    by_contra hgt
    have hlt : q.fst * x + q.snd < p.fst * x + p.snd := lt_of_not_ge hgt
    have hne : p.fst ≠ q.fst := by
      intro heq
      rw [heq] at hle hlt
      linarith
    let xc := (q.snd - p.snd) / (p.fst - q.fst)
    have hxc_mem : xc ∈ critSet :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hsortedAt_mem xm p).mp ha, (hsortedAt_mem xm q).mp hb⟩, hne⟩,
        rfl⟩)
    have hxc_between : (xm ≤ xc ∧ xc < x) ∨ (x < xc ∧ xc ≤ xm) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
      · right
        constructor
        · rw [lt_div_iff_of_neg hneg]
          linarith
        · rw [div_le_iff_of_neg hneg]
          linarith
      · left
        constructor
        · rw [le_div_iff₀ hpos]
          linarith
        · rw [div_lt_iff₀ hpos]
          linarith
    refine hnocrit xc hxc_mem ?_ ?_
    · intro a ha'
      have h1 := hmid.left a ha'
      have h2 := hlo a ha'
      rcases hxc_between with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · intro b hb'
      have h1 := hmid.right b hb'
      have h2 := hhi b hb'
      rcases hxc_between with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  -- Phase 3: Build single-point binary-search tree and prove its depth and correctness
  let singleTree (i : Fin n) {s : ℕ} : OrdAlgTree ℝ (HopcroftCoord 2 n m) (fun _ => Bool) s :=
    binSearchX (.pt i 0)
      (fun c =>
        if c ∈ vertXs then .leaf true
        else binSearchLines (.pt i 0) (.pt i 1) (sortedAt c))
      (fun lo hi =>
        binSearchLines (.pt i 0) (.pt i 1) (sortedAt (slabMidpoint lo hi)))
      xs none none
  have hsingle_depth : ∀ i s,
      (singleTree i (s := s)).depth ≤ 10 * (Nat.log 2 (m ^ 2 + m) + 1) := by
    intro i s
    have hlog_m : Nat.log 2 m ≤ Nat.log 2 (m ^ 2 + m) := Nat.log_mono_right (by omega)
    have hlog_xs : Nat.log 2 xs.length ≤ Nat.log 2 (m ^ 2 + m) := Nat.log_mono_right hxs_len
    refine (depth_binSearchX_le _ _ _ (dLeaf := 6 * (Nat.log 2 m + 1)) ?_ ?_
      xs none none s).trans ?_
    · intro c o
      split_ifs
      · simp
      · refine (depth_binSearchLines_le _ _ (sortedAt c) o).trans ?_
        have := Nat.log_mono_right (b := 2) (hsortedAt_len c)
        omega
    · intro lo hi o
      refine (depth_binSearchLines_le _ _ (sortedAt (slabMidpoint lo hi)) o).trans ?_
      have := Nat.log_mono_right (b := 2) (hsortedAt_len (slabMidpoint lo hi))
      omega
    · omega
  have hsingle_eval : ∀ (P : Fin n → Fin 2 → ℝ) (i : Fin n) {s : ℕ} (vals : Fin s → ℝ),
      (singleTree i).evalFrom (hopcroftInput P (fun j => (L j).toHyperplane)) vals =
        some (decide (∃ j : Fin m, (L j).toHyperplane.Contains (P i))) := by
    intro P i s vals
    set x := hopcroftInput P (fun j => (L j).toHyperplane)
    have hp : toR2Vec (P i 0, P i 1) = P i := by
      ext c
      fin_cases c <;> simp [toR2Vec]
    have hinc_iff : (∃ j : Fin m, (L j).toHyperplane.Contains (P i)) ↔
        P i 0 ∈ vertXs ∨ ∃ ab ∈ nvSet, P i 1 = ab.fst * P i 0 + ab.snd := by
      constructor
      · rintro ⟨j, hj⟩
        have hcont : (L j).Contains (P i 0, P i 1) :=
          (AffineLineR2.toHyperplane_contains_iff (L j) (P i 0, P i 1)).mp (hp.symm ▸ hj)
        cases hLj : L j with
        | vert x₀ =>
          rw [hLj, AffineLineR2.contains_vert_iff] at hcont
          have hx₀ : P i 0 = x₀ := hcont
          exact Or.inl ((hvert_mem (P i 0)).mpr ⟨j, hx₀ ▸ hLj⟩)
        | nonvert a b =>
          rw [hLj, AffineLineR2.contains_nonvert_iff] at hcont
          exact Or.inr ⟨(a, b), (hnv_mem a b).mpr ⟨j, hLj⟩, hcont⟩
      · rintro (hv | ⟨⟨a, b⟩, hab, heq⟩)
        · rcases (hvert_mem (P i 0)).mp hv with ⟨j, hLj⟩
          refine ⟨j, ?_⟩
          rw [← hp, AffineLineR2.toHyperplane_contains_iff, hLj, AffineLineR2.contains_vert_iff]
        · rcases (hnv_mem a b).mp hab with ⟨j, hLj⟩
          refine ⟨j, ?_⟩
          rw [← hp, AffineLineR2.toHyperplane_contains_iff, hLj, AffineLineR2.contains_nonvert_iff]
          exact heq
    have hmatch_sorted : ∀ x₀, P i 0 ∉ vertXs →
        ((∃ ab ∈ sortedAt x₀, P i 1 = ab.fst * P i 0 + ab.snd) ↔
          ∃ j : Fin m, (L j).toHyperplane.Contains (P i)) := by
      intro x₀ hnotv
      rw [hinc_iff, or_iff_right hnotv]
      exact exists_congr fun ab => and_congr_left' (hsortedAt_mem x₀ ab)
    refine evalFrom_binSearchX (.pt i 0) _ _ x
      (decide (∃ j : Fin m, (L j).toHyperplane.Contains (P i))) critSet ?_ ?_
      xs none none vals hxs_sorted
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun c hc _ _ => (Finset.mem_sort (· ≤ ·)).mpr hc)
    · intro c _ v hx_eq
      change P i 0 = c at hx_eq
      split_ifs with hcv
      · rw [AlgTree.evalFrom_leaf]
        congr 1
        symm
        rw [decide_eq_true_iff, hinc_iff]
        exact Or.inl (hx_eq ▸ hcv)
      · have hpw : (sortedAt c).Pairwise (fun a b =>
            a.fst * x (.pt i 0) + a.snd ≤ b.fst * x (.pt i 0) + b.snd) := by
          simpa [x, hopcroftInput, hx_eq] using hsortedAt_pair c
        rw [evalFrom_binSearchLines (.pt i 0) (.pt i 1) x (sortedAt c) v hpw]
        congr 1
        exact decide_eq_decide.mpr (hmatch_sorted c (hx_eq ▸ hcv))
    · intro lo hi _ v hlo hhi hnocrit
      have hpw : (sortedAt (slabMidpoint lo hi)).Pairwise (fun a b =>
          a.fst * x (.pt i 0) + a.snd ≤ b.fst * x (.pt i 0) + b.snd) :=
        horder_transfer lo hi (P i 0) hlo hhi hnocrit
      rw [evalFrom_binSearchLines (.pt i 0) (.pt i 1) x (sortedAt (slabMidpoint lo hi)) v hpw]
      congr 1
      have hnotv : P i 0 ∉ vertXs := fun hv =>
        hnocrit (P i 0) (Finset.mem_union_right _ hv) hlo hhi
      exact decide_eq_decide.mpr (hmatch_sorted (slabMidpoint lo hi) hnotv)
  -- Phase 4: Combine all `n` points sequentially via `combinePointTrees`
  refine ⟨combinePointTrees singleTree n le_rfl,
    depth_combinePointTrees_le singleTree hsingle_depth n le_rfl 0, fun P => ?_⟩
  have he := evalFrom_combinePointTrees singleTree
    (hopcroftInput P (fun j => (L j).toHyperplane))
    (fun i => decide (∃ j : Fin m, (L j).toHyperplane.Contains (P i)))
    (fun i _ vals => hsingle_eval P i vals) n le_rfl Fin.elim0
  rw [AlgTree.eval, he]
  congr 1
  refine decide_eq_decide.mpr ?_
  simp only [HasIncidence, decide_eq_true_eq]
  exact ⟨fun ⟨i, _, j, hj⟩ => ⟨i, j, hj⟩, fun ⟨i, j, hj⟩ => ⟨i, i.isLt, j, hj⟩⟩

end Cslib.Incidence
