/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer
import Mathlib.Tactic.NormNum

/-!
# Tests for Semantic vs. Syntactic Read-`k` Branching Programs

Ordinary-`import` client tests (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) verifying:
* Computable `queryTrace`, `length_queryTrace`, `count_queryTrace`, `Decidable (IsSemanticReadK)`,
  `k = 1` collapse (`isSemanticReadK_one_iff_isReadK_one`), and `k = 2` sharpness
  (`exists_isSemanticReadK_two_not_isReadK_two`);
* Concrete computable evaluations of `isPermMatrix`, `matchingEdgeIdx`, `matchingIP`, and
  `hamPathIP`, including boundary and negative cases;
* Concrete non-vacuous witnesses for `permCount_le_pow_mul_factorial`,
  `exists_perfectMatching_crossEdges_ge`, and
  `NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow`;
* Concrete quantitative separation witnesses for `isPermMatrix` (`n = 2160`), `matchingIP`
  (`k = 1, m = 1740800`), and `hamPathIP` (`k = 1, m = 4160000`);
* Axiom-free `#guard_msgs in #print axioms` guard for `isPermMatrix`.
-/

open Finset Cslib.BranchingPrograms

/-! ### Part 1: Computable `queryTrace`, `Decidable` `IsSemanticReadK`, and `k = 1` vs `k = 2` -/

/-- A concrete `4`-node deterministic branching program computing `x 0 && x 1` on `Fin 2 → Bool`
has computable `queryTrace`, `length_queryTrace`, `count_queryTrace`,
`decide (P.IsSemanticReadK 1)`, collapses to syntactic `P.IsReadK 1`, transfers under `.mono`,
`.compl`, `.runsInTime`, and compiles to `P.toNBP.IsSemanticReadK 1`. -/
example :
    let q0 : BranchingProgram.Nodes (Fin 2) Bool 0 := .empty
    let q1 : BranchingProgram.Nodes (Fin 2) Bool 1 := .node q0 (.sink false)
    let q2 : BranchingProgram.Nodes (Fin 2) Bool 2 := .node q1 (.sink true)
    let q3 : BranchingProgram.Nodes (Fin 2) Bool 3 :=
      .node q2 (.branch 1 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    let q4 : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node q3 (.branch 0 fun b => if b then ⟨2, by omega⟩ else ⟨0, by omega⟩)
    let P : BranchingProgram (Fin 2) Bool := ⟨q4, ⟨3, by omega⟩⟩
    P.queryTrace (fun _ => false) = [0] ∧
    P.queryTrace (fun _ => true) = [0, 1] ∧
    P.evalTime (fun _ => true) = 2 ∧
    P.queryCount (fun _ => true) 1 = 1 ∧
    P.IsSemanticReadK 1 ∧
    P.IsReadK 1 ∧
    P.IsSemanticReadK 2 ∧
    P.compl.IsSemanticReadK 1 ∧
    P.RunsInTime 2 ∧
    P.toNBP.IsSemanticReadK 1 := by
  intro q0 q1 q2 q3 q4 P
  have htr0 : P.queryTrace (fun _ => false) = [0] := by decide
  have htr1 : P.queryTrace (fun _ => true) = [0, 1] := by decide
  have ht : P.evalTime (fun _ => true) = 2 := by
    rw [← P.length_queryTrace, htr1]; rfl
  have hcnt : P.queryCount (fun _ => true) 1 = 1 := by
    rw [← P.count_queryTrace, htr1]; decide
  have hsem1 : P.IsSemanticReadK 1 := by decide
  have hread1 : P.IsReadK 1 := (P.isSemanticReadK_one_iff_isReadK_one).mp hsem1
  have hsem2 : P.IsSemanticReadK 2 := hsem1.mono (by decide)
  have hcompl : P.compl.IsSemanticReadK 1 := (P.isSemanticReadK_compl_iff 1).mpr hsem1
  have htime : P.RunsInTime 2 := by
    simpa [Fintype.card_fin] using hsem1.runsInTime
  exact ⟨htr0, htr1, ht, hcnt, hsem1, hread1, hsem2, hcompl, htime, hsem1.toNBP⟩

/-- Concrete witness for the `k = 2` sharpness break (`sem = 2 < syn = 3`) and `NBP` lift. -/
example :
    ∃ P : BranchingProgram (Fin 1) Bool,
      P.size = 5 ∧ P.IsSemanticReadK 2 ∧ ¬ P.IsReadK 2 ∧ P.IsReadK 3 ∧
      P.toNBP.IsSemanticReadK 2 := by
  obtain ⟨P, hsz, hsem2, hnot2, hread3⟩ :=
    BranchingProgram.exists_isSemanticReadK_two_not_isReadK_two
  exact ⟨P, hsz, hsem2, hnot2, hread3, hsem2.toNBP⟩

/-- Concrete negative witness verifying that `NBP.IsSemanticReadK` enforces the universal
consistent-route condition: an accepting `NBP` on `Fin 1 → Bool` that has both a consistent
read-`1` route `[(0, true)]` and a consistent read-`2` route `[(0, true), (0, true)]` on
`fun _ => true` fails `P.IsSemanticReadK 1` (while satisfying `P.IsSemanticReadK 2`). -/
example :
    let p0 : NBP (Fin 1) Bool 1 := .target
    let p1 : NBP (Fin 1) Bool 2 := .node p0 [⟨0, some (0, true)⟩]
    let P : NBP (Fin 1) Bool 3 := .node p1 [⟨0, some (0, true)⟩, ⟨1, some (0, true)⟩]
    let x : Fin 1 → Bool := fun _ => true
    P.Accepts x ∧
    (∃ l ∈ P.routes, (∀ q ∈ l, x q.fst = q.snd) ∧ ∀ i : Fin 1, (l.map Prod.fst).count i ≤ 1) ∧
    ¬ P.IsSemanticReadK 1 ∧
    P.IsSemanticReadK 2 := by
  intro p0 p1 P x
  have hroutes : P.routes = [[(0, true)], [(0, true), (0, true)]] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [NBP.Accepts, NBP.pathCount_eq_countP, hroutes]
    decide
  · refine ⟨[(0, true)], by rw [hroutes]; simp, fun q hq => ?_, fun i => ?_⟩
    · simp only [List.mem_singleton] at hq; subst hq; rfl
    · fin_cases i; decide
  · intro hsem1
    have hmem : [(0, true), (0, true)] ∈ P.routes := by rw [hroutes]; simp
    have hcons : ∀ q ∈ ([(0, true), (0, true)] : List (Fin 1 × Bool)), x q.fst = q.snd := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
      subst hq; rfl
    have hc := hsem1 x [(0, true), (0, true)] hmem hcons 0
    simp at hc
  · intro y l hl _ i
    rw [hroutes] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    fin_cases i
    rcases hl with rfl | rfl <;> decide

/-- Concrete witness for `BranchingProgram.IsAcceptSemanticReadK.toNBP`: a deterministic `BP`
that queries `x 0` once on accepting inputs (`x 0 = true`) and twice on rejecting inputs
(`x 0 = false`) fails `P.IsSemanticReadK 1`, satisfies `P.IsAcceptSemanticReadK 1`, and compiles
to `P.toNBP.IsSemanticReadK 1`. -/
example :
    let q0 : BranchingProgram.Nodes (Fin 1) Bool 0 := .empty
    let q1 : BranchingProgram.Nodes (Fin 1) Bool 1 := .node q0 (.sink false)
    let q2 : BranchingProgram.Nodes (Fin 1) Bool 2 := .node q1 (.sink true)
    let q3 : BranchingProgram.Nodes (Fin 1) Bool 3 :=
      .node q2 (.branch 0 fun _ => ⟨0, by omega⟩)
    let q4 : BranchingProgram.Nodes (Fin 1) Bool 4 :=
      .node q3 (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨2, by omega⟩)
    let P : BranchingProgram (Fin 1) Bool := ⟨q4, ⟨3, by omega⟩⟩
    ¬ P.IsSemanticReadK 1 ∧
    P.IsAcceptSemanticReadK 1 ∧
    P.toNBP.IsSemanticReadK 1 := by
  intro q0 q1 q2 q3 q4 P
  have hnot : ¬ P.IsSemanticReadK 1 := by decide
  have hacc : P.IsAcceptSemanticReadK 1 := by
    intro x hx i
    fin_cases i
    rw [← P.count_queryTrace]
    cases hx0 : x 0 with
    | false =>
      have hxeq : x = fun _ => false := funext fun j => by fin_cases j; exact hx0
      rw [hxeq] at hx
      exact absurd hx (by decide)
    | true =>
      have hxeq : x = fun _ => true := funext fun j => by fin_cases j; exact hx0
      rw [hxeq]
      decide
  exact ⟨hnot, hacc, hacc.toNBP⟩

/-! ### Part 2: `isPermMatrix` boundary checks, permanent bound, and `n = 2160` separation -/

/-- Boundary evaluations of `isPermMatrix` at `n = 0, 1, 2`. -/
example :
    isPermMatrix 0 (fun i => i.elim0) = true ∧
    isPermMatrix 1 (fun _ => true) = true ∧
    isPermMatrix 1 (fun _ => false) = false ∧
    isPermMatrix 2 (fun idx => decide (idx.val = 0 ∨ idx.val = 3)) = true ∧
    isPermMatrix 2 (fun idx => decide (idx.val = 1 ∨ idx.val = 2)) = true ∧
    isPermMatrix 2 (fun _ => true) = false ∧
    isPermMatrix 2 (fun idx => decide (idx.val = 0 ∨ idx.val = 2)) = false := by
  decide

/-- Concrete non-vacuous witness of `permCount_le_pow_mul_factorial` at `b = 3, r = 1, t = 2`. -/
example :
    let adj : Fin 3 → Fin 3 → Bool := fun i j => decide (i = j)
    #{σ : Equiv.Perm (Fin 3) | ∀ i : Fin 3, adj i (σ i) = true} ≤ 1 ^ 2 * (3 - 2).factorial := by
  intro adj
  exact permCount_le_pow_mul_factorial (b := 3) (r := 1) (t := 2) (by decide) adj (by decide)

/-- Concrete quantitative separation for `isPermMatrix 2160`: linear-size oblivious read-`2` `BP`
`Q` (`Q.size ≤ 18662402`, `3 * Q.size + 1 ≤ 55987207`) vs. `2 ^ 30 = 1073741824` wires on every
syntactic read-`1` `NBP` and `3 * P.size + 1 ≥ 1073741824` on every semantic read-`1` `BP`
computing either `isPermMatrix 2160` or `!isPermMatrix 2160`. -/
example :
    ∃ Q : BranchingProgram (Fin (2160 * 2160)) Bool,
      Q.IsReadK 2 ∧ Q.IsSemanticReadK 2 ∧
      Q.RunsInTime (2 * 2160 ^ 2) ∧ Q.IsOblivious (2 * 2160 ^ 2) ∧
      Q.size ≤ 18662402 ∧
      (∀ x, Q.eval x = isPermMatrix 2160 x) ∧
      (∀ {V : ℕ} (P : NBP (Fin (2160 * 2160)) Bool V),
        P.IsReadK 1 → (∀ x, P.Accepts x ↔ isPermMatrix 2160 x = true) →
        1073741824 ≤ P.wireCount ∧ 3 * Q.size + 1 < P.wireCount) ∧
      (∀ (b : Bool) (P : BranchingProgram (Fin (2160 * 2160)) Bool),
        P.IsSemanticReadK 1 → (∀ x, P.eval x = (isPermMatrix 2160 x == b)) →
        1073741824 ≤ 3 * P.size + 1 ∧ Q.size < P.size) := by
  obtain ⟨Q, hread2, hsem2, htime, hobl, hsz, hev⟩ :=
    exists_oblivious_readTwo_bp_isPermMatrix 2160
  have hsz_num : Q.size ≤ 18662402 := hsz.trans (by norm_num)
  refine ⟨Q, hread2, hsem2, htime, hobl, hsz_num, hev, ?_, ?_⟩
  · intro V P hread1 hcomp
    have hlb := (isPermMatrix_readOne_nbp_lower_bound (by omega) P hread1 hcomp).right
    have h30 : (2 : ℕ) ^ (2160 / 72) = 1073741824 := by norm_num
    rw [h30] at hlb
    exact ⟨hlb, by omega⟩
  · intro b P hsem1 hcomp
    have hlb := (isPermMatrix_semanticReadOne_bp_lower_bound (by omega) b P hsem1 hcomp).right
    have h30 : (2 : ℕ) ^ (2160 / 72) = 1073741824 := by norm_num
    rw [h30] at hlb
    exact ⟨hlb, by omega⟩

/-! ### Part 3: `matchingIP`, BRS cover, cross-edges, & `hamPathIP` all-`k` separations -/

/-- Symmetry of `matchingEdgeIdx` and computable checks for `matchingIP` (`m = 0, 1, 2`). -/
example :
    matchingEdgeIdx (m := 2) 0 3 (by decide) = matchingEdgeIdx (m := 2) 3 0 (by decide) ∧
    matchingIP 0 (fun i => i.elim (fun e => e.elim0) (fun v => v.elim0)) = false ∧
    matchingIP 1 (Sum.elim (fun _ => true) (fun _ => true)) = true ∧
    matchingIP 1 (Sum.elim (fun _ => true) (fun i => decide (i.val = 0))) = false ∧
    matchingIP 1 (Sum.elim (fun _ => false) (fun _ => true)) = false ∧
    matchingIP 2 (Sum.elim (fun e => decide (e.val = 0 ∨ e.val = 5))
      (fun i => decide (i.val < 2))) = true ∧
    matchingIP 2 (Sum.elim (fun e => decide (e.val = 0 ∨ e.val = 5))
      (fun _ => true)) = false ∧
    matchingIP 2 (Sum.elim (fun e => decide (e.val = 0 ∨ e.val = 1 ∨ e.val = 5))
      (fun i => decide (i.val < 2))) = false := by
  decide

/-- Concrete non-vacuous witness for `exists_perfectMatching_crossEdges_ge` at `m = 2, s = 2,
r = 1` with `feet = [({0, 1}, {2, 3})]`: `1 * 2 ^ 0 * 14 ^ 1 = 14 < 16 = 16 ^ 1`. -/
example :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    ∃ μ : Equiv.Perm (Fin 4),
      (∀ u, μ (μ u) = u ∧ μ u ≠ u) ∧
      1 ≤ #(A.filter fun u => μ u ∈ B) := by
  intro A B
  obtain ⟨μ, hprop, hcross⟩ := exists_perfectMatching_crossEdges_ge (m := 2) (s := 2) (r := 1)
    (by decide) (by decide) (by decide) [(A, B)]
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      decide)
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      decide)
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      decide)
    (by decide)
  exact ⟨μ, hprop, hcross (A, B) (List.mem_singleton_self _)⟩

/-- Concrete non-vacuous witness for `NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow`
and `NBP.IsReadK.isSemanticReadK` at `k = 1, m = 128` on a `1`-wire accepting `NBP`: the cover is
genuinely nonempty (`1 ≤ feet.length ≤ 16`) and covers `fun _ => false` by a concrete balanced
rectangle with disjoint `≥ 4`-element feet. -/
example :
    ∃ (P : NBP (Fin 1 ⊕ Fin 128) Bool 2)
      (feet : List (Finset (Fin 128) × Finset (Fin 128)))
      (R : BalancedRectangle 128 Bool 4),
      P.IsReadK 1 ∧ P.IsSemanticReadK 1 ∧
      1 ≤ feet.length ∧ feet.length ≤ 16 ∧
      (∀ p ∈ feet, Disjoint p.fst p.snd ∧ 4 ≤ p.fst.card ∧ 4 ≤ p.snd.card) ∧
      (R.left, R.right) ∈ feet ∧
      (fun _ => false) ∈ R.toSet := by
  let P : NBP (Fin 1 ⊕ Fin 128) Bool 2 := NBP.node .target [⟨0, none⟩]
  have hread1 : P.IsReadK 1 := by
    intro l hl i
    have hl' : l = [] := by simpa [P, NBP.routes, NBP.tests] using hl
    rw [hl']; simp
  have hsem1 : P.IsSemanticReadK 1 := hread1.isSemanticReadK
  have hreadR : ∀ l ∈ P.routes, ∀ i : Fin 128, (l.map Prod.fst).count (Sum.inr i) ≤ 1 :=
    fun l hl i => by convert hread1 l hl (Sum.inr i)
  have hacc : P.Accepts (Sum.elim (fun _ => false) (fun _ => false)) := by
    rw [NBP.Accepts, NBP.pathCount_eq_countP]
    simp [P, NBP.routes, NBP.tests]
  obtain ⟨feet, hlen, hspec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P (k := 1) (by decide) hreadR
      (by decide)
  obtain ⟨cover, hcov_len, hcov_feet, _, hcov_all⟩ := hcover (fun _ => false)
  obtain ⟨R, hRmem, hR0⟩ := hcov_all (fun _ => false) hacc
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hRmem
  have hidx' : idx < feet.length := hcov_len ▸ hidx
  have hfeet_pos : 1 ≤ feet.length := by omega
  have hlen16 : feet.length ≤ 16 := by simpa [P, NBP.wireCount] using hlen
  obtain ⟨hL, hR⟩ := hcov_feet idx hidx hidx'
  have hpair_mem : (cover[idx].left, cover[idx].right) ∈ feet := by
    rw [hL, hR]; exact List.getElem_mem hidx'
  exact ⟨P, feet, cover[idx], hread1, hsem1, hfeet_pos, hlen16, hspec, hpair_mem, hR0⟩

/-- Concrete quantitative separation for `matchingIP` at `k = 1, m = 1740800`: linear-size
all-input semantic read-`2` deterministic `BP` `Q` (`Q.size < 2 ^ 47`, reading payload bits `≤ 1`
time) vs. `(P.wireCount + 1) ^ 4 ≥ 2 ^ 199` (`2 ^ 49 < P.wireCount + 1`, so `Q.size < P.wireCount`)
for every syntactic read-`1` `NBP` computing `matchingIP 1740800` or `!matchingIP 1740800`, plus the
companion logarithmic bound at `S = 10`. -/
example :
    ∃ Q : BranchingProgram (Fin (1740800 * (2 * 1740800 - 1)) ⊕ Fin (2 * 1740800)) Bool,
      Q.IsSemanticReadK 2 ∧
      (∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1) ∧
      Q.RunsInTime (4 * 1740800 ^ 2) ∧
      Q.size < 2 ^ 47 ∧
      (∀ w, Q.eval w = matchingIP 1740800 w) ∧
      (∀ {V : ℕ} (b : Bool)
          (P : NBP (Fin (1740800 * (2 * 1740800 - 1)) ⊕ Fin (2 * 1740800)) Bool V),
        P.IsReadK 1 → (∀ w, P.Accepts w ↔ matchingIP 1740800 w = b) →
        2 ^ 199 ≤ (P.wireCount + 1) ^ 4 ∧ Q.size < P.wireCount) ∧
      (∀ {m V : ℕ} (b : Bool)
          (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V),
        P.IsReadK 1 → P.wireCount + 1 ≤ 2 ^ 10 →
        (∀ w, P.Accepts w ↔ matchingIP m w = b) →
        Nat.log 2 (m / 11) ≤ 17) := by
  obtain ⟨Q, hsem2, hy1, htime, hsz, hev⟩ := exists_semanticReadTwo_bp_matchingIP 1740800
  have hsz_lt : Q.size < 2 ^ 47 := lt_of_le_of_lt hsz (by norm_num)
  refine ⟨Q, hsem2, hy1, htime, hsz_lt, hev, ?_, ?_⟩
  · intro V b P hread1 hcomp
    have hlb := matchingIP_readK_nbp_coNbp_lower_bound (m := 1740800) (k := 1) (by decide)
      (by norm_num) b P hread1 hcomp
    have h199 : 1740800 / (2176 * 4 ^ 1) - 1 = 199 := by norm_num
    have h4 : 4 * 1 ^ 2 = 4 := by norm_num
    rw [h199, h4] at hlb
    have hw_gt : 2 ^ 49 < P.wireCount + 1 := by
      by_contra hle
      push Not at hle
      have hpow : (P.wireCount + 1) ^ 4 ≤ (2 ^ 49) ^ 4 := Nat.pow_le_pow_left hle 4
      have h196 : (2 ^ 49 : ℕ) ^ 4 < 2 ^ 199 := by norm_num
      omega
    have h47 : (2 : ℕ) ^ 47 + 1 ≤ 2 ^ 49 := by norm_num
    exact ⟨hlb, by omega⟩
  · intro m V b P hread1 hS hcomp
    have hlog := matchingIP_readK_nbp_coNbp_log_lower_bound (m := m) (k := 1) (S := 10)
      (by decide) b P hread1 hS hcomp
    simpa using hlog

/-- Computable boundary checks for `hamPathIP` at `m = 0, 1, 2`. -/
example :
    hamPathIP 0 (fun i => i.elim (fun e => e.elim0) (fun v => v.elim0)) = false ∧
    hamPathIP 1 (Sum.elim (fun c => decide (c.val = 1)) (fun _ => true)) = true ∧
    hamPathIP 1 (Sum.elim (fun c => decide (c.val = 1))
      (fun i => decide (i.val = 0))) = false ∧
    hamPathIP 1 (Sum.elim (fun c => decide (c.val = 1 ∨ c.val = 2))
      (fun _ => true)) = false ∧
    hamPathIP 1 (Sum.elim (fun c => decide (c.val = 0)) (fun _ => true)) = false ∧
    hamPathIP 2 (Sum.elim (fun c => decide (c.val = 2 ∨ c.val = 9 ∨ c.val = 7))
      (fun i => decide (i.val = 0 ∨ i.val = 2))) = true ∧
    hamPathIP 2 (Sum.elim (fun c => decide (c.val = 2 ∨ c.val = 9 ∨ c.val = 7))
      (fun _ => true)) = false ∧
    hamPathIP 2 (Sum.elim (fun c => decide (c.val = 3 ∨ c.val = 6 ∨ c.val = 9))
      (fun i => decide (i.val = 0 ∨ i.val = 2))) = false ∧
    hamPathIP 2 (Sum.elim (fun c => decide (c.val = 1 ∨ c.val = 4 ∨ c.val = 11))
      (fun i => decide (i.val = 0 ∨ i.val = 2))) = false := by
  decide

/-- Concrete quantitative separation for `hamPathIP` at `k = 1, m = 4160000`: polynomial-size
semantic read-`1` `NBP` `Q` (`Q.wireCount < 2 ^ 96`) vs. `(P.wireCount + 1) ^ 4 ≥ 2 ^ 399`
(`2 ^ 99 < P.wireCount + 1`, so `Q.wireCount < P.wireCount`) for every syntactic read-`1` `NBP`
computing `hamPathIP 4160000` or `!hamPathIP 4160000`. -/
example :
    ∃ (W : ℕ) (Q : NBP (Fin ((2 * 4160000) * (2 * 4160000)) ⊕ Fin (2 * 4160000)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount < 2 ^ 96 ∧
      (∀ w, Q.Accepts w ↔ hamPathIP 4160000 w = true) ∧
      ∀ {V : ℕ} (b : Bool)
        (P : NBP (Fin ((2 * 4160000) * (2 * 4160000)) ⊕ Fin (2 * 4160000)) Bool V),
        P.IsReadK 1 → (∀ w, P.Accepts w ↔ hamPathIP 4160000 w = b) →
        2 ^ 399 ≤ (P.wireCount + 1) ^ 4 ∧ Q.wireCount < P.wireCount := by
  obtain ⟨⟨W, Q, hsem1, hwire, hacc⟩, hlb_all⟩ :=
    hamPathIP_semanticReadOne_nbp_vs_readK_nbp 4160000
  have hwire_lt : Q.wireCount < 2 ^ 96 := lt_of_le_of_lt hwire (by norm_num)
  refine ⟨W, Q, hsem1, hwire_lt, hacc, fun {V} b P hread1 hcomp => ?_⟩
  have hlb := hlb_all (k := 1) b (by decide) (by norm_num) P hread1 hcomp
  have h399 : 4160000 / (2600 * 4 ^ 1) - 1 = 399 := by norm_num
  have h4 : 4 * 1 ^ 2 = 4 := by norm_num
  rw [h399, h4] at hlb
  have hw_gt : 2 ^ 99 < P.wireCount + 1 := by
    by_contra hle
    push Not at hle
    have hpow : (P.wireCount + 1) ^ 4 ≤ (2 ^ 99) ^ 4 := Nat.pow_le_pow_left hle 4
    have hpow_lt : ∀ (e M : ℕ), e * 4 < M → (2 ^ e) ^ 4 < 2 ^ M := fun e M he => by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) he
    have h396 : (2 ^ 99 : ℕ) ^ 4 < 2 ^ 399 := hpow_lt 99 399 (by decide)
    exact absurd (hlb.trans hpow) (not_le.mpr h396)
  have h96 : (2 : ℕ) ^ 96 + 1 ≤ 2 ^ 99 := by norm_num
  exact ⟨hlb, by omega⟩

/-! ### Axiom-free guard for `isPermMatrix` -/

/-- info: 'Cslib.BranchingPrograms.isPermMatrix' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms isPermMatrix
