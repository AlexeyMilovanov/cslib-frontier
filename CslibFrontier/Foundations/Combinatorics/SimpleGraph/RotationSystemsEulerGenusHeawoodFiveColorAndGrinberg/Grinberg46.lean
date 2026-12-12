/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.CycleCover
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.GrinbergIdentity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.HeawoodColoring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# E. J. Grinberg's (1968) `46`-Vertex Cubic `3`-Connected Planar Non-Hamiltonian Graph

Constructs Grinberg's `46`-vertex `3`-fold rotationally symmetric cubic planar map
(`grinberg46Graph`, `grinberg46Rot`) with `25` faces (`21` pentagons, `3` octagons, and `1`
nonagon), verifies `3`-connectivity via explicit internally vertex-disjoint Menger path triples,
and proves non-Hamiltonicity by reducing `grinberg_hamiltonian_face_identity` modulo `3`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Graph`: E. J. Grinberg's `46`-vertex
  cubic planar graph on `Fin 46`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Rot`: explicit planar (`eulerGenus = 0`)
  rotation system on `grinberg46Graph`.

## Main results

* `PlanarAndRotationSystems.grinberg46_cubic_threeConnected_planar_not_hamiltonian`:
  certifies connectedness, `3`-connectivity, `3`-regularity, `69` edges, `eulerGenus = 0`, `25`
  faces (`21` pentagons, `3` octagons, `1` nonagon), `5`-colorability (via Heawood), and
  non-Hamiltonicity (via Grinberg modulo `3`).

## Implementation notes

The adjacency table verification is packaged in a `Prop`-valued structure `CubicTableSpec`,
eliminating deep conjunction-projection chains when constructing `grinberg46Graph` and
`grinberg46Rot`. `3`-connectivity exploits the `ℤ_3`-shift automorphism `grinbergShift` to verify
`3` internally disjoint paths from every vertex to the core `{0, 15, 30, 45}` and between all
core pairs.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

universe u

section Grinberg46

private def grinbergShift (s : Fin 3) (x : Fin 46) : Fin 46 :=
  if h : x.val < 45 then
    ⟨((x.val / 15 + s.val) % 3) * 15 + x.val % 15, by omega⟩
  else
    ⟨45, by decide⟩

private def grinbergBase15 (r : Fin 15) : List (Fin 46) :=
  match r.val with
  | 0 => [1, 3, 32]
  | 1 => [2, 9, 0]
  | 2 => [15, 20, 1]
  | 3 => [0, 10, 4]
  | 4 => [3, 6, 5]
  | 5 => [32, 4, 8]
  | 6 => [4, 11, 7]
  | 7 => [6, 12, 8]
  | 8 => [5, 7, 39]
  | 9 => [1, 23, 10]
  | 10 => [3, 9, 11]
  | 11 => [6, 10, 13]
  | 12 => [7, 13, 14]
  | 13 => [12, 11, 29]
  | _ => [43, 12, 45]

private def grinberg46Tbl (u : Fin 46) : List (Fin 46) :=
  if h : u.val < 45 then
    (grinbergBase15 ⟨u.val % 15, by omega⟩).map (grinbergShift ⟨u.val / 15, by omega⟩)
  else
    [29, 44, 14]

private def checkCubicTblBool {n : ℕ} (tbl : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun u =>
    match tbl u with
    | [a, b, c] =>
      decide (a ≠ b) && decide (b ≠ c) && decide (a ≠ c) &&
      decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c) &&
      (tbl a).any (fun x => decide (x = u)) &&
      (tbl b).any (fun x => decide (x = u)) &&
      (tbl c).any (fun x => decide (x = u))
    | _ => false

/-- Structured specification of a valid cubic cyclic adjacency table on `Fin n`. -/
private structure CubicTableSpec {n : ℕ} (tbl : Fin n → List (Fin n)) : Prop where
  symm : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v
  irrefl : ∀ u : Fin n, u ∉ tbl u
  nodup : ∀ u : Fin n, (tbl u).Nodup
  length_eq_three : ∀ u : Fin n, (tbl u).length = 3
  next_mem : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) v ∈ tbl u
  prev_mem : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) v ∈ tbl u
  prev_next : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v
  next_prev : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v
  orbit_lt_three : ∀ u v w : Fin n, v ∈ tbl u → w ∈ tbl u →
    ∃ k < 3, (listCyclicNext (tbl u))^[k] v = w

private lemma cubicTbl_props {n : ℕ} (tbl : Fin n → List (Fin n))
    (hchk : checkCubicTblBool tbl = true) : CubicTableSpec tbl := by
  have hrow : ∀ u : Fin n, ∃ a b c : Fin n,
      tbl u = [a, b, c] ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ∈ tbl a ∧ u ∈ tbl b ∧ u ∈ tbl c := by
    intro u
    have hu := (List.all_eq_true.mp hchk) u (List.mem_finRange u)
    cases htu : tbl u with
    | nil => simp [htu] at hu
    | cons a l1 =>
      cases l1 with
      | nil => simp [htu] at hu
      | cons b l2 =>
        cases l2 with
        | nil => simp [htu] at hu
        | cons c l3 =>
          cases l3 with
          | nil =>
            simp only [htu, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hu
            rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, hua⟩, hub⟩, huc⟩, ⟨_, ha, rfl⟩⟩,
              ⟨_, hb, rfl⟩⟩, ⟨_, hc, rfl⟩⟩
            exact ⟨a, b, c, rfl, hab, hbc, hac, hua, hub, huc, ha, hb, hc⟩
          | cons _ _ => simp [htu] at hu
  have hcyc3 : ∀ {a b c : Fin n}, a ≠ b → b ≠ c → a ≠ c →
      listCyclicNext [a, b, c] a = b ∧ listCyclicNext [a, b, c] b = c ∧
      listCyclicNext [a, b, c] c = a ∧ listCyclicPrev [a, b, c] a = c ∧
      listCyclicPrev [a, b, c] b = a ∧ listCyclicPrev [a, b, c] c = b := by
    intro a b c hab hbc hac
    simp [listCyclicNext, listCyclicPrev, listNextElem, hab, hbc, hac,
      hab.symm, hbc.symm, hac.symm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hv
    obtain ⟨a, b, c, htu, -, -, -, -, -, -, ha, hb, hc⟩ := hrow u
    rw [htu] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro u hu
    obtain ⟨a, b, c, htu, -, -, -, hua, hub, huc, -, -, -⟩ := hrow u
    rw [htu] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hua rfl
    · exact hub rfl
    · exact huc rfl
  · intro u
    obtain ⟨a, b, c, htu, hab, hbc, hac, -, -, -, -, -, -⟩ := hrow u
    rw [htu]
    simp [hab, hbc, hac]
  · intro u
    obtain ⟨a, b, c, htu, -⟩ := hrow u
    rw [htu]
    rfl
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, -, -, -⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · rw [hna]
      exact Or.inr (Or.inl rfl)
    · rw [hnb]
      exact Or.inr (Or.inr rfl)
    · rw [hnc]
      exact Or.inl rfl
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨-, -, -, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · rw [hpa]
      exact Or.inr (Or.inr rfl)
    · rw [hpb]
      exact Or.inl rfl
    · rw [hpc]
      exact Or.inr (Or.inl rfl)
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hna, hpb]
    · rw [hnb, hpc]
    · rw [hnc, hpa]
  · intro u v hv
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, hpa, hpb, hpc⟩ := hcyc3 hab hbc hac
    rw [htu] at hv ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hpa, hnc]
    · rw [hpb, hna]
    · rw [hpc, hnb]
  · intro u v w hv hw
    obtain ⟨a, b, c, htu, hab, hbc, hac, -⟩ := hrow u
    obtain ⟨hna, hnb, hnc, -, -, -⟩ := hcyc3 hab hbc hac
    rw [htu] at hv hw ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, hna⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hna, hnb]⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hnb, hnc]⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, hnb⟩
    · exact ⟨1, by decide, hnc⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', hnc, hna]⟩
    · exact ⟨0, by decide, rfl⟩

private lemma grinberg46Tbl_valid : checkCubicTblBool grinberg46Tbl = true := by decide

/-- E. J. Grinberg's (1968) `46`-vertex `3`-connected cubic planar non-Hamiltonian graph. -/
def grinberg46Graph : SimpleGraph (Fin 46) where
  Adj u v := v ∈ grinberg46Tbl u
  symm := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).symm⟩
  loopless := ⟨(cubicTbl_props grinberg46Tbl grinberg46Tbl_valid).irrefl⟩

/-- Computable adjacency decidability for `grinberg46Graph`. -/
@[no_expose] instance instDecidableRelGrinberg46GraphAdj : DecidableRel grinberg46Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ grinberg46Tbl u))

/-- Explicit planar (`eulerGenus = 0`) combinatorial rotation system on `grinberg46Graph` with
`25` faces (`21` pentagons, `3` octagons, and `1` nonagon). -/
def grinberg46Rot : GraphRotationSystem grinberg46Graph :=
  let hp := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  rotOfNext (G := grinberg46Graph)
    (fun u v => listCyclicNext (grinberg46Tbl u) v)
    (fun u v => listCyclicPrev (grinberg46Tbl u) v)
    hp.next_mem hp.prev_mem hp.prev_next hp.next_prev
    (fun u v w huv huw => let ⟨k, _, hk⟩ := hp.orbit_lt_three u v w huv huw; ⟨k, hk⟩)

private def grinberg46Faces : List (List (Fin 46)) :=
  [[0, 1, 2, 15, 16, 17, 30, 31, 32],
   [0, 3, 10, 9, 1], [0, 32, 5, 4, 3], [1, 9, 23, 20, 2], [2, 20, 19, 18, 15],
   [3, 4, 6, 11, 10], [4, 5, 8, 7, 6], [5, 32, 31, 39, 8], [6, 7, 12, 13, 11],
   [7, 8, 39, 40, 41, 43, 14, 12], [9, 10, 11, 13, 29, 27, 22, 23],
   [12, 14, 45, 29, 13], [14, 43, 42, 44, 45], [15, 18, 25, 24, 16],
   [16, 24, 38, 35, 17], [17, 35, 34, 33, 30], [18, 19, 21, 26, 25],
   [19, 20, 23, 22, 21], [21, 22, 27, 28, 26], [24, 25, 26, 28, 44, 42, 37, 38],
   [27, 29, 45, 44, 28], [30, 33, 40, 39, 31], [33, 34, 36, 41, 40],
   [34, 35, 38, 37, 36], [36, 37, 42, 43, 41]]

private def grinbergDartFaceIdx (u : Fin 46) : List (Fin 25) :=
  match u.val with
  | 0 => [0, 1, 2] | 1 => [0, 3, 1] | 2 => [0, 4, 3] | 3 => [2, 1, 5] | 4 => [2, 5, 6]
  | 5 => [7, 2, 6] | 6 => [6, 5, 8] | 7 => [6, 8, 9] | 8 => [7, 6, 9] | 9 => [1, 3, 10]
  | 10 => [5, 1, 10] | 11 => [8, 5, 10] | 12 => [9, 8, 11] | 13 => [11, 8, 10]
  | 14 => [12, 9, 11] | 15 => [0, 13, 4] | 16 => [0, 14, 13] | 17 => [0, 15, 14]
  | 18 => [4, 13, 16] | 19 => [4, 16, 17] | 20 => [3, 4, 17] | 21 => [17, 16, 18]
  | 22 => [17, 18, 10] | 23 => [3, 17, 10] | 24 => [13, 14, 19] | 25 => [16, 13, 19]
  | 26 => [18, 16, 19] | 27 => [10, 18, 20] | 28 => [20, 18, 19] | 29 => [11, 10, 20]
  | 30 => [0, 21, 15] | 31 => [0, 7, 21] | 32 => [0, 2, 7] | 33 => [15, 21, 22]
  | 34 => [15, 22, 23] | 35 => [14, 15, 23] | 36 => [23, 22, 24] | 37 => [23, 24, 19]
  | 38 => [14, 23, 19] | 39 => [21, 7, 9] | 40 => [22, 21, 9] | 41 => [24, 22, 9]
  | 42 => [19, 24, 12] | 43 => [12, 24, 9] | 44 => [20, 19, 12] | _ => [11, 20, 12]

private def checkGrinbergFacesValidBool : Bool :=
  let facePair : Fin 46 × Fin 46 → Fin 46 × Fin 46 :=
    fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)
  grinberg46Faces.all fun c =>
    validFaceCycleBool facePair c &&
    (cyclePairs c).all (fun pr => (grinberg46Tbl pr.fst).any fun x => decide (x = pr.snd))

private def matchTripleBool {α : Type*} (l : List α) (p : α → α → α → Bool) : Bool :=
  match l with
  | [a, b, c] => p a b c
  | _ => false

private def checkGrinbergFacesCoverBool : Bool :=
  (List.finRange 46).all fun u =>
    matchTripleBool (grinberg46Tbl u) fun v₀ v₁ v₂ =>
      matchTripleBool (grinbergDartFaceIdx u) fun f₀ f₁ f₂ =>
        (cyclePairs (grinberg46Faces.getD f₀.val [])).any (fun pr => decide (pr = (u, v₀))) &&
        (cyclePairs (grinberg46Faces.getD f₁.val [])).any (fun pr => decide (pr = (u, v₁))) &&
        (cyclePairs (grinberg46Faces.getD f₂.val [])).any (fun pr => decide (pr = (u, v₂)))

private def isValidPathBool (p : List (Fin 46)) : Bool :=
  match p with
  | [] => false
  | _ :: [] => true
  | x :: y :: rest =>
    (grinberg46Tbl x).any (fun z => decide (z = y)) && isValidPathBool (y :: rest)

private def listsDisjointBool (l₁ l₂ : List (Fin 46)) : Bool :=
  l₁.all fun x => l₂.all fun y => decide (x ≠ y)

private def isCoreBool (x : Fin 46) : Bool :=
  decide (x = 0) || decide (x = 15) || decide (x = 30) || decide (x = 45)

private def grinbergPair45_0 : List (List (Fin 46)) :=
  [[45, 29, 13, 11, 10, 3, 0],
   [45, 44, 28, 27, 22, 23, 9, 1, 0],
   [45, 14, 12, 7, 8, 5, 32, 0]]

private def grinbergPair0_15 : List (List (Fin 46)) :=
  [[0, 1, 2, 15],
   [0, 3, 10, 9, 23, 20, 19, 18, 15],
   [0, 32, 31, 30, 17, 16, 15]]

private def grinbergBasePaths (r : Fin 14) : List (List (Fin 46)) :=
  match r.val with
  | 0 => [[1, 2, 15], [1, 9, 23, 22, 27, 29, 45], [1, 0]]
  | 1 => [[2, 15], [2, 20, 23, 22, 27, 29, 45], [2, 1, 0]]
  | 2 => [[3, 0], [3, 10, 9, 1, 2, 15], [3, 4, 5, 32, 31, 30]]
  | 3 => [[4, 3, 0], [4, 6, 11, 13, 29, 45], [4, 5, 32, 31, 30]]
  | 4 => [[5, 32, 0], [5, 4, 6, 11, 13, 29, 45], [5, 8, 39, 31, 30]]
  | 5 => [[6, 4, 3, 0], [6, 11, 13, 29, 45], [6, 7, 8, 39, 31, 30]]
  | 6 => [[7, 6, 4, 3, 0], [7, 12, 14, 45], [7, 8, 39, 31, 30]]
  | 7 => [[8, 5, 32, 0], [8, 7, 12, 14, 45], [8, 39, 31, 30]]
  | 8 => [[9, 1, 0], [9, 23, 20, 2, 15], [9, 10, 11, 13, 29, 45]]
  | 9 => [[10, 3, 0], [10, 9, 1, 2, 15], [10, 11, 13, 29, 45]]
  | 10 => [[11, 6, 4, 5, 32, 31, 30], [11, 10, 3, 0], [11, 13, 29, 45]]
  | 11 => [[12, 7, 8, 39, 31, 30], [12, 13, 11, 6, 4, 3, 0], [12, 14, 45]]
  | 12 => [[13, 12, 7, 8, 39, 31, 30], [13, 11, 10, 3, 0], [13, 29, 45]]
  | _ => [[14, 43, 41, 40, 33, 30], [14, 12, 7, 6, 4, 3, 0], [14, 45]]

private def checkPairTripleBool (src dst : Fin 46) (ps : List (List (Fin 46))) : Bool :=
  matchTripleBool ps fun p₁ p₂ p₃ =>
    isValidPathBool p₁ && isValidPathBool p₂ && isValidPathBool p₃ &&
    decide (p₁.head? = some src) && decide (p₁.getLast? = some dst) &&
    decide (p₂.head? = some src) && decide (p₂.getLast? = some dst) &&
    decide (p₃.head? = some src) && decide (p₃.getLast? = some dst) &&
    listsDisjointBool p₁.tail.dropLast p₂.tail.dropLast &&
    listsDisjointBool p₁.tail.dropLast p₃.tail.dropLast &&
    listsDisjointBool p₂.tail.dropLast p₃.tail.dropLast

private def checkBasePathsBool : Bool :=
  (List.finRange 14).all fun r =>
    matchTripleBool (grinbergBasePaths r) fun p₁ p₂ p₃ =>
      let u : Fin 46 := ⟨r.val + 1, by omega⟩
      isValidPathBool p₁ && isValidPathBool p₂ && isValidPathBool p₃ &&
      decide (p₁.head? = some u) && decide (p₂.head? = some u) && decide (p₃.head? = some u) &&
      (match p₁.getLast?, p₂.getLast?, p₃.getLast? with
       | some x₁, some x₂, some x₃ =>
         isCoreBool x₁ && isCoreBool x₂ && isCoreBool x₃
       | _, _, _ => false) &&
      listsDisjointBool p₁.tail p₂.tail &&
      listsDisjointBool p₁.tail p₃.tail &&
      listsDisjointBool p₂.tail p₃.tail

private def checkShiftAutomBool : Bool :=
  (List.finRange 3).all fun s =>
    (List.finRange 46).all fun u =>
      (grinberg46Tbl u).all fun v =>
        (grinberg46Tbl (grinbergShift s u)).any fun w => decide (w = grinbergShift s v)

private lemma grinbergShift_adj (s : Fin 3) {u v : Fin 46} (h : grinberg46Graph.Adj u v) :
    grinberg46Graph.Adj (grinbergShift s u) (grinbergShift s v) := by
  have hchk : checkShiftAutomBool = true := by decide
  simp only [checkShiftAutomBool, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨w, hw, heq⟩ := hchk s (List.mem_finRange s) u (List.mem_finRange u) v h
  exact heq ▸ hw

private lemma grinbergShift_left_inv (s : Fin 3) (x : Fin 46) :
    grinbergShift ⟨(3 - s.val) % 3, by omega⟩ (grinbergShift s x) = x := by
  have h : (List.finRange 3).all (fun s => (List.finRange 46).all (fun x =>
      decide (grinbergShift ⟨(3 - s.val) % 3, by omega⟩ (grinbergShift s x) = x))) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s (List.mem_finRange s) x (List.mem_finRange x)

private lemma grinbergShift_injective (s : Fin 3) : Function.Injective (grinbergShift s) := by
  intro x y hxy
  rw [← grinbergShift_left_inv s x, ← grinbergShift_left_inv s y, hxy]

private lemma isValidPathBool_map_shift (s : Fin 3) {p : List (Fin 46)}
    (hp : isValidPathBool p = true) : isValidPathBool (p.map (grinbergShift s)) = true := by
  induction p with
  | nil => simp [isValidPathBool] at hp
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨z, hz, hzy⟩ := hp.left
      have hadj : grinberg46Graph.Adj (grinbergShift s x) (grinbergShift s y) :=
        grinbergShift_adj s (hzy ▸ hz)
      simp only [List.map_cons, isValidPathBool, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨grinbergShift s y, hadj, rfl⟩, ih hp.right⟩

private lemma disjoint_map_grinbergShift (s : Fin 3) {l₁ l₂ : List (Fin 46)}
    (hd : listsDisjointBool l₁ l₂ = true) :
    ∀ z, z ∈ l₁.map (grinbergShift s) → z ∉ l₂.map (grinbergShift s) := by
  intro z hz1 hz2
  simp only [listsDisjointBool, List.all_eq_true, decide_eq_true_eq] at hd
  rcases List.mem_map.mp hz1 with ⟨x₁, hx₁, rfl⟩
  rcases List.mem_map.mp hz2 with ⟨x₂, hx₂, heq⟩
  exact hd x₁ hx₁ x₂ hx₂ (grinbergShift_injective s heq).symm

private lemma reachable_induce_of_validPath {a b : Fin 46} :
    ∀ (p : List (Fin 46)) {u v : Fin 46},
      isValidPathBool p = true →
      (hhd : p.head? = some u) → (hlt : p.getLast? = some v) →
      (ha_not : a ∉ p) → (hb_not : b ∉ p) →
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨fun h => ha_not (h ▸ List.mem_of_head? hhd),
          fun h => hb_not (h ▸ List.mem_of_head? hhd)⟩⟩
        ⟨v, ⟨fun h => ha_not (h ▸ List.mem_of_getLast? hlt),
          fun h => hb_not (h ▸ List.mem_of_getLast? hlt)⟩⟩ := by
  intro p
  induction p with
  | nil =>
    intro u v hp
    simp [isValidPathBool] at hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro u v _ hhd hlt _ _
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hhd
      subst hlt
      exact SimpleGraph.Reachable.refl _
    | cons y rest' =>
      intro u v hp hhd hlt ha_not hb_not
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp only [isValidPathBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨z, hz, hzy⟩ := hp.left
      have ha_rest : a ∉ y :: rest' := fun h => ha_not (List.mem_cons_of_mem _ h)
      have hb_rest : b ∉ y :: rest' := fun h => hb_not (List.mem_cons_of_mem _ h)
      have hy_av : y ≠ a ∧ y ≠ b :=
        ⟨fun h => ha_rest (h ▸ List.mem_cons_self), fun h => hb_rest (h ▸ List.mem_cons_self)⟩
      have hx_av : x ≠ a ∧ x ≠ b :=
        ⟨fun h => ha_not (h ▸ List.mem_cons_self), fun h => hb_not (h ▸ List.mem_cons_self)⟩
      have hstep : (grinberg46Graph.induce {w : Fin 46 | w ≠ a ∧ w ≠ b}).Adj
          ⟨x, hx_av⟩ ⟨y, hy_av⟩ := hzy ▸ hz
      have hrest := ih (u := y) (v := v) hp.right rfl
        (by simpa [List.getLast?_cons_cons] using hlt) ha_rest hb_rest
      exact hstep.reachable.trans hrest

private lemma mem_interior_of_mem_ne_ends {α : Type*} {p : List α} {u v z : α}
    (hhd : p.head? = some u) (hlt : p.getLast? = some v) (hz : z ∈ p)
    (hzu : z ≠ u) (hzv : z ≠ v) : z ∈ p.tail.dropLast := by
  cases p with
  | nil => cases hhd
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hz_rest : z ∈ rest := by
      rcases List.mem_cons.mp hz with rfl | hr
      · exact absurd rfl hzu
      · exact hr
    cases rest with
    | nil => cases hz_rest
    | cons b rest' =>
      have hlt' : (b :: rest').getLast? = some v := by simpa [List.getLast?_cons_cons] using hlt
      exact List.mem_dropLast_of_mem_of_ne_getLast? hz_rest (by simpa [hlt'] using hzv)

private lemma exists_triple_of_match {α : Type*} {l : List α} {p : α → α → α → Bool}
    (h : matchTripleBool l p = true) :
    ∃ a b c, l = [a, b, c] ∧ p a b c = true := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · exact ⟨a, b, c, rfl, h⟩
  · cases h

private lemma exists_avoiding_of_three_disjoint {α : Type*} {l₁ l₂ l₃ : List α} (a b : α)
    (h12 : ∀ z, z ∈ l₁ → z ∉ l₂) (h13 : ∀ z, z ∈ l₁ → z ∉ l₃)
    (h23 : ∀ z, z ∈ l₂ → z ∉ l₃) :
    (a ∉ l₁ ∧ b ∉ l₁) ∨ (a ∉ l₂ ∧ b ∉ l₂) ∨ (a ∉ l₃ ∧ b ∉ l₃) := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  by_cases ha1 : a ∈ l₁
  · have hb2 : b ∈ l₂ := h2 (h12 a ha1)
    exact h13 a ha1 (by_contra fun hna3 => h23 b hb2 (h3 hna3))
  · have hb1 : b ∈ l₁ := h1 ha1
    by_cases ha2 : a ∈ l₂
    · exact h23 a ha2 (by_contra fun hna3 => h13 b hb1 (h3 hna3))
    · exact h12 b hb1 (h2 ha2)

private lemma grinberg46_threeConnected (a b u v : Fin 46)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
      ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩ := by
  have hchk45 : checkPairTripleBool 45 0 grinbergPair45_0 = true := by decide
  have hchk015 : checkPairTripleBool 0 15 grinbergPair0_15 = true := by decide
  have hchkBase : checkBasePathsBool = true := by decide
  -- Phase 1: any `ℤ_3`-shifted pair from `checkPairTripleBool` stays connected in `G \ {a, b}`.
  have hpair_reach : ∀ (s : Fin 3) (src dst : Fin 46) (ps : List (List (Fin 46))),
      checkPairTripleBool src dst ps = true →
      ∀ (hsa : grinbergShift s src ≠ a) (hsb : grinbergShift s src ≠ b)
        (hda : grinbergShift s dst ≠ a) (hdb : grinbergShift s dst ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨grinbergShift s src, ⟨hsa, hsb⟩⟩ ⟨grinbergShift s dst, ⟨hda, hdb⟩⟩ := by
    intro s src dst ps hchk hsa hsb hda hdb
    dsimp only [checkPairTripleBool] at hchk
    obtain ⟨p₁, p₂, p₃, -, hchk⟩ := exists_triple_of_match hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpv1, hpv2⟩, hpv3⟩, hph1⟩, hpl1⟩, hph2⟩, hpl2⟩,
      hph3⟩, hpl3⟩, hpd12⟩, hpd13⟩, hpd23⟩
    have hmap : ∀ l : List (Fin 46), (l.map (grinbergShift s)).tail.dropLast =
        (l.tail.dropLast).map (grinbergShift s) := fun l => by
      rw [← List.map_tail, ← List.map_dropLast]
    have hstep : ∀ (p : List (Fin 46)), isValidPathBool p = true →
        p.head? = some src → p.getLast? = some dst →
        a ∉ (p.tail.dropLast).map (grinbergShift s) ∧ b ∉ (p.tail.dropLast).map (grinbergShift s) →
        (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
          ⟨grinbergShift s src, ⟨hsa, hsb⟩⟩ ⟨grinbergShift s dst, ⟨hda, hdb⟩⟩ := by
      intro p hpv hph hpl ⟨hna, hnb⟩
      have hhq : (p.map (grinbergShift s)).head? = some (grinbergShift s src) := by
        simp [List.head?_map, hph]
      have hlq : (p.map (grinbergShift s)).getLast? = some (grinbergShift s dst) := by
        simp [List.getLast?_map, hpl]
      have ha_not : a ∉ p.map (grinbergShift s) := fun ha =>
        hna (by
          rw [← hmap]
          exact mem_interior_of_mem_ne_ends hhq hlq ha hsa.symm hda.symm)
      have hb_not : b ∉ p.map (grinbergShift s) := fun hb =>
        hnb (by
          rw [← hmap]
          exact mem_interior_of_mem_ne_ends hhq hlq hb hsb.symm hdb.symm)
      exact reachable_induce_of_validPath (p.map (grinbergShift s))
        (isValidPathBool_map_shift s hpv) hhq hlq ha_not hb_not
    rcases exists_avoiding_of_three_disjoint a b (disjoint_map_grinbergShift s hpd12)
        (disjoint_map_grinbergShift s hpd13) (disjoint_map_grinbergShift s hpd23)
        with h1 | h2 | h3
    · exact hstep p₁ hpv1 hph1 hpl1 h1
    · exact hstep p₂ hpv2 hph2 hpl2 h2
    · exact hstep p₃ hpv3 hph3 hpl3 h3
  -- Phase 2: all surviving vertices of the core `{0, 15, 30, 45}` are mutually reachable.
  have hcore_reach : ∀ (x y : Fin 46), isCoreBool x = true → isCoreBool y = true →
      ∀ (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b),
      (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
        ⟨x, ⟨hxa, hxb⟩⟩ ⟨y, ⟨hya, hyb⟩⟩ := by
    intro x y hx hy hxa hxb hya hyb
    simp only [isCoreBool, Bool.or_eq_true, decide_eq_true_eq] at hx hy
    rcases hx with ((rfl | rfl) | rfl) | rfl <;> rcases hy with ((rfl | rfl) | rfl) | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hpair_reach 0 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 2 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact (hpair_reach 0 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact (hpair_reach 0 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact SimpleGraph.Reachable.refl _
    · exact hpair_reach 1 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 1 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact hpair_reach 2 0 15 grinbergPair0_15 hchk015 hxa hxb hya hyb
    · exact (hpair_reach 1 0 15 grinbergPair0_15 hchk015 hya hyb hxa hxb).symm
    · exact SimpleGraph.Reachable.refl _
    · exact (hpair_reach 2 45 0 grinbergPair45_0 hchk45 hya hyb hxa hxb).symm
    · exact hpair_reach 0 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact hpair_reach 1 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact hpair_reach 2 45 0 grinbergPair45_0 hchk45 hxa hxb hya hyb
    · exact SimpleGraph.Reachable.refl _
  -- Phase 3: every surviving vertex reaches some surviving core vertex.
  have hshift_core : ∀ (s : Fin 3) (x : Fin 46),
      isCoreBool x = true → isCoreBool (grinbergShift s x) = true := by decide
  have hto_core : ∀ (w : Fin 46) (hwa : w ≠ a) (hwb : w ≠ b),
      ∃ x : Fin 46, isCoreBool x = true ∧ ∃ (hxa : x ≠ a) (hxb : x ≠ b),
        (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
          ⟨w, ⟨hwa, hwb⟩⟩ ⟨x, ⟨hxa, hxb⟩⟩ := by
    intro w hwa hwb
    by_cases hwc : isCoreBool w = true
    · exact ⟨w, hwc, hwa, hwb, SimpleGraph.Reachable.refl _⟩
    · have hw_lt : w.val < 45 := by
        by_contra hge
        have hw45 : w = 45 := Fin.ext (by omega)
        exact hwc (by simp [hw45, isCoreBool])
      have hw_mod : w.val % 15 ≠ 0 := by
        intro hm0
        have hw_c : w = 0 ∨ w = 15 ∨ w = 30 := by
          rcases (by omega : w.val = 0 ∨ w.val = 15 ∨ w.val = 30) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hw_c with rfl | rfl | rfl <;> exact hwc (by decide)
      let s : Fin 3 := ⟨w.val / 15, by omega⟩
      let r : Fin 14 := ⟨w.val % 15 - 1, by omega⟩
      have hsw : grinbergShift s ⟨r.val + 1, by omega⟩ = w := by
        apply Fin.ext
        simp only [grinbergShift, s, r, dite_eq_left (show r.val + 1 < 45 by omega)]
        have hdiv0 : (w.val % 15 - 1 + 1) / 15 = 0 :=
          Nat.div_eq_of_lt (show w.val % 15 - 1 + 1 < 15 by omega)
        have hmod : (w.val % 15 - 1 + 1) % 15 = w.val % 15 := by
          rw [Nat.sub_add_cancel (by omega)]
          exact Nat.mod_eq_of_lt (show w.val % 15 < 15 by omega)
        have hs3 : (0 + w.val / 15) % 3 = w.val / 15 := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hdiv0, hmod, hs3]
        omega
      have hr_chk := (List.all_eq_true.mp hchkBase) r (List.mem_finRange r)
      dsimp only at hr_chk
      obtain ⟨p₁, p₂, p₃, -, hr_chk⟩ := exists_triple_of_match hr_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_chk
      cases hx1 : p₁.getLast? with
      | none => simp [hx1] at hr_chk
      | some x₁ =>
        cases hx2 : p₂.getLast? with
        | none => simp [hx1, hx2] at hr_chk
        | some x₂ =>
          cases hx3 : p₃.getLast? with
          | none => simp [hx1, hx2, hx3] at hr_chk
          | some x₃ =>
            simp only [hx1, hx2, hx3, Bool.and_eq_true] at hr_chk
            rcases hr_chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrv1, hrv2⟩, hrv3⟩, hrh1⟩, hrh2⟩, hrh3⟩,
              ⟨⟨hc1, hc2⟩, hc3⟩⟩, hrd12⟩, hrd13⟩, hrd23⟩
            have hstep : ∀ (p : List (Fin 46)) (x : Fin 46),
                isValidPathBool p = true → p.head? = some ⟨r.val + 1, by omega⟩ →
                p.getLast? = some x → isCoreBool x = true →
                a ∉ p.tail.map (grinbergShift s) ∧ b ∉ p.tail.map (grinbergShift s) →
                ∃ x' : Fin 46, isCoreBool x' = true ∧ ∃ (hxa : x' ≠ a) (hxb : x' ≠ b),
                  (grinberg46Graph.induce {z : Fin 46 | z ≠ a ∧ z ≠ b}).Reachable
                    ⟨w, ⟨hwa, hwb⟩⟩ ⟨x', ⟨hxa, hxb⟩⟩ := by
              intro p x hpv hph hpl hcx ⟨hna, hnb⟩
              let q := p.map (grinbergShift s)
              have hhq : q.head? = some w := by simp [q, List.head?_map, hph, hsw]
              have hlq : q.getLast? = some (grinbergShift s x) := by
                simp [q, List.getLast?_map, hpl]
              have hnot_q : ∀ c : Fin 46, w ≠ c → c ∉ p.tail.map (grinbergShift s) → c ∉ q := by
                intro c hwc' hnc hcq
                cases hq : q with
                | nil =>
                  rw [hq] at hhq
                  cases hhq
                | cons hd tl =>
                  rw [hq] at hhq hcq
                  simp only [List.head?_cons, Option.some.injEq] at hhq
                  subst hhq
                  have htl_eq : tl = p.tail.map (grinbergShift s) := by
                    rw [List.map_tail]
                    change tl = q.tail
                    rw [hq]
                    rfl
                  rcases List.mem_cons.mp hcq with rfl | htl
                  · exact hwc' rfl
                  · exact hnc (htl_eq ▸ htl)
              have ha_not : a ∉ q := hnot_q a hwa hna
              have hb_not : b ∉ q := hnot_q b hwb hnb
              have hx_mem : grinbergShift s x ∈ q := List.mem_of_getLast? hlq
              exact ⟨grinbergShift s x, hshift_core s x hcx,
                fun h => ha_not (h ▸ hx_mem), fun h => hb_not (h ▸ hx_mem),
                reachable_induce_of_validPath q (isValidPathBool_map_shift s hpv) hhq hlq
                  ha_not hb_not⟩
            rcases exists_avoiding_of_three_disjoint a b (disjoint_map_grinbergShift s hrd12)
                (disjoint_map_grinbergShift s hrd13) (disjoint_map_grinbergShift s hrd23)
                with h1 | h2 | h3
            · exact hstep p₁ x₁ hrv1 hrh1 hx1 hc1 h1
            · exact hstep p₂ x₂ hrv2 hrh2 hx2 hc2 h2
            · exact hstep p₃ x₃ hrv3 hrh3 hx3 hc3 h3
  obtain ⟨x, hxc, hxa, hxb, hux⟩ := hto_core u hua hub
  obtain ⟨y, hyc, hya, hyb, hvy⟩ := hto_core v hva hvb
  exact (hux.trans (hcore_reach x y hxc hyc hxa hxb hya hyb)).trans hvy.symm

/-- E. J. Grinberg's (1968) `46`-vertex graph is connected, `3`-connected, cubic (`degree = 3`),
has `69` edges, is planar (`eulerGenus = 0`) with `25` faces (`21` pentagons, `3` octagons,
`1` nonagon), is `5`-colorable (via `heawood_planar_five_colorable`), and is NOT Hamiltonian
(via `grinberg_hamiltonian_face_identity` modulo `3`). -/
theorem grinberg46_cubic_threeConnected_planar_not_hamiltonian :
    grinberg46Graph.Connected ∧
    (∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩) ∧
    (∀ v : Fin 46, grinberg46Graph.degree v = 3) ∧
    grinberg46Graph.edgeFinset.card = 69 ∧
    eulerGenus grinberg46Rot = 0 ∧
    faceCount grinberg46Rot = 25 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 ∧
    grinberg46Graph.Colorable 5 ∧
    ¬ grinberg46Graph.IsHamiltonian := by
  -- Connectivity, `3`-connectivity, cubic degree, and edge count.
  have h3conn : ∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩ :=
    fun a b u v _ hua hub hva hvb => grinberg46_threeConnected a b u v hua hub hva hvb
  have hconn : grinberg46Graph.Connected := by
    refine ⟨fun u v => ?_⟩
    have hex : ∃ a b : Fin 46, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
      have hlt : ({u, v} : Finset (Fin 46)).card < (Finset.univ : Finset (Fin 46)).card := by
        have h1 : ({u, v} : Finset (Fin 46)).card ≤ 2 := Finset.card_le_two
        have h2 : (Finset.univ : Finset (Fin 46)).card = 46 :=
          Finset.card_univ.trans (Fintype.card_fin 46)
        omega
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, a, Ne.symm ha.left, Ne.symm ha.left, Ne.symm ha.right, Ne.symm ha.right⟩
    obtain ⟨a, b, hua, hub, hva, hvb⟩ := hex
    obtain ⟨w⟩ := grinberg46_threeConnected a b u v hua hub hva hvb
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  have htbl := cubicTbl_props grinberg46Tbl grinberg46Tbl_valid
  have hdeg : ∀ v : Fin 46, grinberg46Graph.degree v = 3 := fun v => by
    rw [degree_eq_card_filter_adj]
    have hf : (Finset.univ.filter fun w : Fin 46 => grinberg46Graph.Adj v w) =
        (grinberg46Tbl v).toFinset := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      rfl
    rw [hf, List.toFinset_card_of_nodup (htbl.nodup v), htbl.length_eq_three v]
  have hcardD : Fintype.card grinberg46Graph.Dart = 138 := by
    rw [SimpleGraph.dart_card_eq_sum_degrees]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hE69 : grinberg46Graph.edgeFinset.card = 69 := by
    have h2E := grinberg46Graph.dart_card_eq_sum_degrees.trans
      grinberg46Graph.sum_degrees_eq_twice_card_edges
    omega
  -- Certify the `25`-face planar rotation system and its `(21, 3, 1)` face-length counts.
  have hchkV : checkGrinbergFacesValidBool = true := by decide
  have hvalid : ∀ c ∈ grinberg46Faces,
      validFaceCycleBool (fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)) c =
        true := fun c hc => by
    have hc_all := List.all_eq_true.mp hchkV c hc
    exact (Bool.and_eq_true _ _ |>.mp hc_all).left
  have hadj : ∀ c ∈ grinberg46Faces, ∀ pr ∈ cyclePairs c, grinberg46Graph.Adj pr.fst pr.snd := by
    intro c hc pr hpr
    have hc_all := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hchkV c hc)).right
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc_all pr hpr)
    exact (of_decide_eq_true hxe) ▸ hx
  have hchkC : checkGrinbergFacesCoverBool = true := by decide
  have hlen25 : grinberg46Faces.length = 25 := by decide
  have hcover : ∀ d : grinberg46Graph.Dart, ∃ c ∈ grinberg46Faces, d.toProd ∈ cyclePairs c := by
    intro d
    let u := d.fst
    let v := d.snd
    have hu_chk := (List.all_eq_true.mp hchkC) u (List.mem_finRange u)
    obtain ⟨v₀, v₁, v₂, htu, hu_chk⟩ := exists_triple_of_match hu_chk
    obtain ⟨f₀, f₁, f₂, -, hu_chk⟩ := exists_triple_of_match hu_chk
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hu_chk
    rcases hu_chk with ⟨⟨⟨pr₀, hpr₀, heq₀⟩, ⟨pr₁, hpr₁, heq₁⟩⟩, ⟨pr₂, hpr₂, heq₂⟩⟩
    have hv_mem : v ∈ [v₀, v₁, v₂] := htu ▸ d.adj
    have hd_eq : (u, v) = d.toProd := Prod.eta d.toProd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    have hfinish : ∀ {f : Fin 25} {pr : Fin 46 × Fin 46},
        pr ∈ cyclePairs (grinberg46Faces.getD f.val []) → pr = d.toProd →
        ∃ c ∈ grinberg46Faces, d.toProd ∈ cyclePairs c := fun {f pr} hpr heq => by
      refine ⟨grinberg46Faces[f.val]'(by omega), List.getElem_mem _, ?_⟩
      rw [List.getD_eq_getElem grinberg46Faces [] (by omega)] at hpr
      exact heq ▸ hpr
    rcases hv_mem with rfl | rfl | rfl
    · exact hfinish hpr₀ (heq₀.trans hd_eq)
    · exact hfinish hpr₁ (heq₁.trans hd_eq)
    · exact hfinish hpr₂ (heq₂.trans hd_eq)
  have hsumF : (grinberg46Faces.map List.length).sum = Fintype.card grinberg46Graph.Dart := by
    rw [hcardD]
    decide
  have hcov := faceSet_of_cycle_cover grinberg46Rot
    (fun pr => (pr.snd, listCyclicNext (grinberg46Tbl pr.snd) pr.fst)) (fun _ => rfl)
    grinberg46Faces hvalid hadj hcover hsumF
  have hiso0 : isoCount grinberg46Graph = 0 := isoCount_eq_zero_of_pos_degree grinberg46Graph
    fun u => by
      rw [hdeg u]
      omega
  have hF25 : faceCount grinberg46Rot = 25 := by
    have hb := rotationSystem_basic_and_bridge_laws grinberg46Graph
    exact ((hb.right.right.right grinberg46Rot).right hiso0).trans
      (hcov.orbit_count.trans hlen25)
  have hcomp1 : graphCompCount grinberg46Graph = 1 :=
    (rotationSystem_basic_and_bridge_laws grinberg46Graph).right.left.mpr hconn
  have hg0 : eulerGenus grinberg46Rot = 0 := by
    have heul := (euler_poincare_and_deleteEdge_laws grinberg46Rot).right.right.left
    have hV46 : Fintype.card (Fin 46) = 46 := Fintype.card_fin 46
    omega
  have hf5 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 :=
    (hcov.card_filter_eq 5).trans (by decide)
  have hf8 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 :=
    (hcov.card_filter_eq 8).trans (by decide)
  have hf9 : ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 :=
    (hcov.card_filter_eq 9).trans (by decide)
  have hcol5 : grinberg46Graph.Colorable 5 :=
    heawood_planar_five_colorable grinberg46Graph ⟨grinberg46Rot, hg0⟩
  -- Non-Hamiltonicity: Grinberg forces `a9 - b9 ≡ 0 (mod 3)`, impossible when `a9 + b9 = 1`.
  have hnotHam : ¬ grinberg46Graph.IsHamiltonian := by
    intro hHam
    obtain ⟨v₀, w, hw⟩ := hHam (by decide)
    obtain ⟨Fin_set, Fout_set, hdisj, hunion, -, -, -, -, hZ⟩ :=
      grinberg_hamiltonian_face_identity grinberg46Rot hconn hg0 hw
    have himg_eq : (dartFaceSet grinberg46Rot).image Finset.card = {5, 8, 9} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨O, hO, rfl⟩
        obtain ⟨c, hc, -, hclen⟩ := hcov.face_eq O hO
        have hmem_c : ∀ c ∈ grinberg46Faces, c.length = 5 ∨ c.length = 8 ∨ c.length = 9 := by
          decide
        rw [hclen]
        exact hmem_c c hc
      · rintro (rfl | rfl | rfl)
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
        · obtain ⟨O, hO⟩ := Finset.card_pos.mp (by omega :
            0 < ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card)
          exact ⟨O, (Finset.mem_filter.mp hO).left, (Finset.mem_filter.mp hO).right⟩
    have hZ' : ∑ k ∈ ({5, 8, 9} : Finset ℕ),
        ((k : ℤ) - 2) *
          (((Fin_set.filter fun O => O.card = k).card : ℤ) -
            ((Fout_set.filter fun O => O.card = k).card : ℤ)) = 0 := himg_eq ▸ hZ
    have h5_not : (5 : ℕ) ∉ ({8, 9} : Finset ℕ) := by decide
    have h8_not : (8 : ℕ) ∉ ({9} : Finset ℕ) := by decide
    rw [Finset.sum_insert h5_not, Finset.sum_insert h8_not, Finset.sum_singleton] at hZ'
    have h9_sum : (Fin_set.filter fun O => O.card = 9).card +
        (Fout_set.filter fun O => O.card = 9).card = 1 := by
      have hdisj9 : Disjoint (Fin_set.filter fun O => O.card = 9)
          (Fout_set.filter fun O => O.card = 9) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc
        (Fin_set.filter fun O => O.card = 9).card +
            (Fout_set.filter fun O => O.card = 9).card
            = ((Fin_set.filter fun O => O.card = 9) ∪
                (Fout_set.filter fun O => O.card = 9)).card :=
              (Finset.card_union_of_disjoint hdisj9).symm
        _ = ((Fin_set ∪ Fout_set).filter fun O => O.card = 9).card := by rw [← Finset.filter_union]
        _ = ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card := by rw [hunion]
        _ = 1 := hf9
    generalize (Fin_set.filter fun O => O.card = 5).card = a5,
      (Fout_set.filter fun O => O.card = 5).card = b5,
      (Fin_set.filter fun O => O.card = 8).card = a8,
      (Fout_set.filter fun O => O.card = 8).card = b8,
      (Fin_set.filter fun O => O.card = 9).card = a9,
      (Fout_set.filter fun O => O.card = 9).card = b9 at hZ' h9_sum
    have hmul : (a9 : ℤ) - (b9 : ℤ) =
        3 * -(((a5 : ℤ) - b5) + 2 * ((a8 : ℤ) - b8) + 2 * ((a9 : ℤ) - b9)) := by
      have hlin : 3 * (((a5 : ℤ) - b5) + 2 * ((a8 : ℤ) - b8) + 2 * ((a9 : ℤ) - b9)) +
          ((a9 : ℤ) - b9) = 0 := by
        rw [← hZ']
        push_cast
        ring
      exact (eq_neg_of_add_eq_zero_right hlin).trans (by ring)
    have hmod : ((a9 : ℤ) - (b9 : ℤ)) % 3 = 0 := by rw [hmul, Int.mul_emod_right]
    rcases a9 with _ | _ | a9
    · rw [Nat.zero_add] at h9_sum
      subst h9_sum
      exact absurd hmod (by decide)
    · have hb0 : b9 = 0 := Nat.add_left_cancel (n := 1) h9_sum
      subst hb0
      exact absurd hmod (by decide)
    · have hle : 2 ≤ 1 := (Nat.le_add_left 2 a9).trans (h9_sum ▸ Nat.le_add_right (a9 + 2) b9)
      exact absurd hle (by decide)
  exact ⟨hconn, h3conn, hdeg, hE69, hg0, hF25, hf5, hf8, hf9, hcol5, hnotHam⟩

end Grinberg46

end Cslib.Combinatorics.PlanarAndRotationSystems
