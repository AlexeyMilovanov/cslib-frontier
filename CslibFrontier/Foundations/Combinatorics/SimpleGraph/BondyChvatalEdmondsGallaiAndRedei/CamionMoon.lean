/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Camion's Theorem and Moon's Vertex-Pancyclicity Theorem for Tournaments

Zero-`Real` formalization of Camion's (1959) characterization of strongly connected finite
tournaments by directed Hamiltonian cycles and Moon's (1966) theorem that every strongly connected
tournament on `n ≥ 3` vertices is vertex-pancyclic (every vertex lies on a simple directed cycle
of every length `3 ≤ ℓ ≤ n`).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsStronglyConnDigraph`: mutual reachability under
  `Relation.ReflTransGen`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleOfLength`: existence of a nonempty simple
  directed cycle of length `ℓ`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleThrough`: existence of a simple directed
  cycle of length `ℓ` containing a designated vertex `v`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.camion_and_moon_tournament_iff`: combined statement of
  Camion's strong-connectivity characterization and Moon's vertex-pancyclicity theorem.

## Implementation notes

Moon's vertex-pancyclicity induction keeps the target vertex `v0` pinned at index `0` of a simple
directed `m`-cycle `C` (`m = d + 3`). Starting from a `3`-cycle built via two applications of
`exists_arc_out_of_subset`, each inductive step either inserts a mixed external vertex `x` between
an in-neighbor and out-neighbor along `C`, or (when every external vertex uniformly dominates or is
dominated by `C`) uses strong connectivity to find an arc `b → a` from the dominated class `B` to
the dominating class `A` and replaces `C[1]` by `[b, a]` while keeping `C[0] = v0`.

## References

* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris
  **249** (1959), 2151–2152.
* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. **9** (1966), no. 3,
  297–301.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

universe u

/-- Strong connectivity of a directed relation `T`: every vertex reaches every vertex. -/
@[expose] def IsStronglyConnDigraph {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen T u v

/-- Existence of a nonempty simple directed cycle of length `ℓ` in `T`. -/
@[expose] def HasDirCycleOfLength {V : Type u} (T : V → V → Prop) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), l ≠ [] ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- Existence of a simple directed cycle of length `ℓ` passing through vertex `v` in `T`. -/
@[expose] def HasDirCycleThrough {V : Type u} (T : V → V → Prop) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), v ∈ l ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

private lemma exists_arc_out_of_subset {V : Type u} (T : V → V → Prop)
    (hconn : IsStronglyConnDigraph T) {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ T u v := by
  have hreach := hconn a b
  induction hreach with
  | refl => exact False.elim (hb ha)
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, hy, z, hb, hyz⟩
    · exact ih hy

/-- Simple directed cycle of length `m` pinned at vertex `v0` at index `0`. -/
private def IsPinnedDirCycle {V : Type u} (T : V → V → Prop) (v0 : V) (m : ℕ) (C : List V) : Prop :=
  ∃ hlen : C.length = m, (∃ hpos : 0 < C.length, C[0]'hpos = v0) ∧ C.Nodup ∧
    ∀ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (C[(i.val + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- A spanning directed cycle makes any finite digraph strongly connected. -/
private lemma isStronglyConn_of_hasDirCycleOfLength {V : Type u} [Fintype V]
    {T : V → V → Prop} (hcard : 1 ≤ Fintype.card V)
    (hham : HasDirCycleOfLength T (Fintype.card V)) :
    IsStronglyConnDigraph T := by
  classical
  obtain ⟨l, hlen, _, hnd, hadj⟩ := hham
  have hmem : ∀ v : V, v ∈ l := fun v =>
    List.mem_toFinset.mp
      ((Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)) ▸
        Finset.mem_univ v)
  intro u v
  obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp (hmem u)
  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
  let n := Fintype.card V
  let vert (t : ℕ) : V := l[t % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm)
  have hsteps : ∀ t : ℕ, Relation.ReflTransGen T (vert i) (vert (i + t)) := by
    intro t
    induction t with
    | zero => exact .refl
    | succ t iht =>
      refine iht.tail ?_
      have hstep := hadj ⟨(i + t) % n, Nat.mod_lt _ (by omega)⟩
      have hmod : (i + (t + 1)) % n = ((i + t) % n + 1) % n := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      dsimp only [vert]
      simpa only [hmod] using hstep
  have hi_eq : vert i = l[i]'hilt := by
    dsimp only [vert]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)
  have hj_eq : vert (i + (n - i + j)) = l[j]'hjlt := by
    dsimp only [vert]
    congr 1
    rw [show i + (n - i + j) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simpa only [hi_eq, hj_eq] using hsteps (n - i + j)

/-- Shared tail-adjacency step for `(m + 1)`-cycles built via `List.ofFn f` that preserve index `0`
and shift indices `t ≥ t0` by `f t = C[t - 1]`. -/
private lemma pinnedDirCycle_tail_adj {V : Type u} {T : V → V → Prop} {v0 : V} {m : ℕ}
    (h3m : 3 ≤ m) {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    (f : Fin (m + 1) → V) {t0 : ℕ} (ht0 : 1 ≤ t0)
    (hf0 : f ⟨0, by omega⟩ = C[0]'(by have := hC.choose; omega))
    (hshift : ∀ t (ht1 : t0 ≤ t) (ht2 : t < m + 1),
      f ⟨t, ht2⟩ = C[t - 1]'(by have := hC.choose; omega))
    {i : Fin (m + 1)} (hi : t0 ≤ i.val) :
    T (f i) (f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨hClen, _, _, hCadj⟩ := hC
  have hilt := i.isLt
  rw [show i = ⟨i.val, hilt⟩ from rfl, hshift i.val hi hilt]
  by_cases hlast : i.val = m
  · have hmod : (i.val + 1) % (m + 1) = 0 := by rw [hlast, Nat.mod_self]
    rw [show (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
      Fin.ext hmod, hf0]
    have hmodm : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simpa only [hlast, hmodm] using hCadj ⟨m - 1, by omega⟩
  · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [show (⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
        ⟨i.val + 1, by omega⟩ from Fin.ext hmod, hshift (i.val + 1) (by omega) (by omega)]
    have hmodm : (i.val - 1 + 1) % m = i.val := by
      rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
    simpa only [Nat.add_sub_cancel, hmodm] using hCadj ⟨i.val - 1, by omega⟩

/-- Base case of Moon's vertex-pancyclicity theorem: in a strongly connected tournament on at least
`3` vertices, every vertex lies on a directed `3`-cycle. -/
private lemma exists_dirTriangle_through {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V)
    (hconn : IsStronglyConnDigraph T) (v0 : V) :
    ∃ C : List V, IsPinnedDirCycle T v0 3 C := by
  classical
  have hpos : 0 < ((Finset.univ : Finset V).erase v0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
    omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
  obtain ⟨u1, hu1, x0, _, hux0⟩ :=
    exists_arc_out_of_subset T hconn (S := {v0}) (Set.mem_singleton v0) (Finset.mem_erase.mp hw0).1
  rw [Set.mem_singleton_iff.mp hu1] at hux0
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    exists_arc_out_of_subset T hconn (S := {z : V | T v0 z}) hux0 (hT.irrefl v0)
  have hxv0 : x ≠ v0 := fun h => hT.irrefl v0 (h ▸ hx)
  have hyne : y ≠ v0 := fun h => ((hT.complete v0 x hxv0.symm).mp hx) (h ▸ hxy)
  have hyv0 : T y v0 := (hT.complete y v0 hyne).mpr hy
  have hxyne : x ≠ y := fun h => hT.irrefl x (h ▸ hxy)
  refine ⟨[v0, x, y], rfl, ⟨Nat.zero_lt_succ 2, rfl⟩, ?_, fun i => ?_⟩
  · simp [hxv0.symm, hyne.symm, hxyne]
  · fin_cases i
    · exact hx
    · exact hxy
    · exact hyv0

/-- Case 1 of Moon's cycle-extension step: if an external vertex `x ∉ C` has both an in-neighbor
and an out-neighbor on a pinned `m`-cycle `C`, splice `x` between consecutive vertices of `C`. -/
private lemma extend_dirCycle_mixed {V : Type u} {T : V → V → Prop} (hT : IsTournament T)
    {v0 : V} {m : ℕ} (h3m : 3 ≤ m) {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    {x : V} (hxC : x ∉ C)
    (hin : ∃ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x)
    (hout : ∃ j : Fin m, T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm))) :
    ∃ C' : List V, IsPinnedDirCycle T v0 (m + 1) C' := by
  obtain ⟨hClen, ⟨_, hC0v⟩, hCnd, hCadj⟩ := hC
  obtain ⟨i0, hi0⟩ := hin
  obtain ⟨j0, hj0⟩ := hout
  let vert (t : ℕ) : V := C[t % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hClen.symm)
  have hex_k : ∃ k : Fin m,
      T (C[k.val]'(by omega)) x ∧
      T x (C[(k.val + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hClen.symm)) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ t : ℕ, T (vert (i0.val + t)) x := by
      intro t
      induction t with
      | zero =>
        dsimp only [vert]
        simpa only [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt] using hi0
      | succ t iht =>
        have hnot := hnone ⟨(i0.val + t) % m, Nat.mod_lt _ (by omega)⟩ iht
        have hne : vert (i0.val + (t + 1)) ≠ x := fun h => hxC (h ▸ List.getElem_mem _)
        have hmod : (i0.val + (t + 1)) % m = ((i0.val + t) % m + 1) % m := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        exact (hT.complete _ x hne).mpr (by simpa only [vert, hmod] using hnot)
    have hstep := hall (m - i0.val + j0.val)
    have hmod : (i0.val + (m - i0.val + j0.val)) % m = j0.val := by
      rw [show i0.val + (m - i0.val + j0.val) = m + j0.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt j0.isLt]
    have hTjx : T (C[j0.val]'(by omega)) x := by simpa only [vert, hmod] using hstep
    exact ((hT.complete _ x (fun h => hxC (h ▸ List.getElem_mem _))).mp hTjx) hj0
  obtain ⟨k, hk1, hk2⟩ := hex_k
  let f : Fin (m + 1) → V := fun i =>
    if h1 : i.val ≤ k.val then C[i.val]'(by omega)
    else if i.val = k.val + 1 then x
    else C[i.val - 1]'(by omega)
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hxC (hab ▸ List.getElem_mem _))
      | exact Fin.ext (by have := hCnd.getElem_inj_iff.mp hab; omega)
  refine ⟨List.ofFn f, List.length_ofFn, ⟨by rw [List.length_ofFn]; omega, ?_⟩,
    List.nodup_ofFn.mpr hfinj, fun i => ?_⟩
  · rw [List.getElem_ofFn]
    simpa only [f, Nat.zero_le, ↓reduceDIte] using hC0v
  · rw [List.getElem_ofFn, List.getElem_ofFn]
    have hklt := k.isLt
    have hilt := i.isLt
    by_cases h1 : i.val < k.val
    · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, hmod, show i.val ≤ k.val by omega, show i.val + 1 ≤ k.val by omega, ↓reduceDIte]
      simpa only [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] using hCadj ⟨i.val, by omega⟩
    · by_cases h2 : i.val = k.val
      · have hmod : (k.val + 1) % (m + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [f, h2, hmod, le_refl, show ¬ k.val + 1 ≤ k.val by omega, ↓reduceDIte, ↓reduceIte]
        exact hk1
      · by_cases h3 : i.val = k.val + 1
        · have hf1 : f i = x := by
            simp only [f, h3, show ¬ k.val + 1 ≤ k.val by omega, ↓reduceDIte, ↓reduceIte]
          rw [hf1]
          by_cases hlast : k.val + 1 = m
          · have hmod : (i.val + 1) % (m + 1) = 0 := by
              rw [show i.val + 1 = m + 1 by omega, Nat.mod_self]
            have hmodm : (k.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
            simp only [f, hmod, Nat.zero_le, ↓reduceDIte]
            simpa only [hmodm] using hk2
          · have hmod : (i.val + 1) % (m + 1) = k.val + 2 := by
              rw [show i.val + 1 = k.val + 2 by omega, Nat.mod_eq_of_lt (by omega)]
            have hmodm : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, hmod, show ¬ k.val + 2 ≤ k.val by omega,
              show k.val + 2 ≠ k.val + 1 by omega, ↓reduceDIte, ↓reduceIte,
              show k.val + 2 - 1 = k.val + 1 by omega]
            simpa only [hmodm] using hk2
        · exact pinnedDirCycle_tail_adj h3m ⟨hClen, ⟨by omega, hC0v⟩, hCnd, hCadj⟩ f
            (t0 := k.val + 2) (by omega) (by simp only [f, Nat.zero_le, ↓reduceDIte])
            (fun t ht1 ht2 => by
              simp only [f, show ¬ t ≤ k.val by omega, show t ≠ k.val + 1 by omega,
                ↓reduceDIte, ↓reduceIte])
            (i := i) (by omega)

/-- Case 2 of Moon's cycle-extension step: when every external vertex either dominates or is
dominated by the pinned `m`-cycle `C`, strong connectivity yields an arc `b → a` from the dominated
class `B` to the dominating class `A`, and replacing `C[1]` by `[b, a]` yields an `(m + 1)`-cycle
still pinned at `v0 = C[0]`. -/
private lemma extend_dirCycle_uniform {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hconn : IsStronglyConnDigraph T)
    {v0 : V} {m : ℕ} (h3m : 3 ≤ m) (hmlt : m < Fintype.card V)
    {C : List V} (hC : IsPinnedDirCycle T v0 m C)
    (hnomix : ¬ ∃ x : V, x ∉ C ∧
      (∃ i : Fin m, T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x) ∧
      (∃ j : Fin m, T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm)))) :
    ∃ C' : List V, IsPinnedDirCycle T v0 (m + 1) C' := by
  classical
  obtain ⟨hClen, ⟨_, hC0v⟩, hCnd, hCadj⟩ := hC
  have hex_out : ∃ x : V, x ∉ C := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (fun x _ => List.mem_toFinset.mpr (hall x) :
      (Finset.univ : Finset V) ⊆ C.toFinset)
    rw [Finset.card_univ, List.toFinset_card_of_nodup hCnd, hClen] at hle
    omega
  let A : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T x c}
  let B : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T c x}
  have hpart : ∀ x : V, x ∉ C → x ∈ A ∨ x ∈ B := by
    intro x hxC
    by_cases hex : ∃ i : Fin m, T (C[i.val]'(by omega)) x
    · refine Or.inr ⟨hxC, fun c hc => ?_⟩
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hT.complete _ x (fun h => hxC (h ▸ List.getElem_mem hjlt))).mpr
        (fun htx => hnomix ⟨x, hxC, hex, ⟨⟨j, by omega⟩, htx⟩⟩)
    · refine Or.inl ⟨hxC, fun c hc => ?_⟩
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hT.complete x _ (fun h => hxC (h.symm ▸ List.getElem_mem hjlt))).mpr
        (fun hcx => hex ⟨⟨j, by omega⟩, hcx⟩)
  obtain ⟨x0, hx0⟩ := hex_out
  have hC0 : C[0]'(by omega) ∈ C := List.getElem_mem (by omega)
  obtain ⟨c1, hc1, b0, hb0C, hc1b0⟩ :=
    exists_arc_out_of_subset T hconn (S := {v : V | v ∈ C}) hC0 hx0
  have hb0B : b0 ∈ B := (hpart b0 hb0C).resolve_left fun hA =>
    ((hT.complete b0 c1 (fun h => hb0C (h ▸ hc1))).mp (hA.2 c1 hc1)) hc1b0
  obtain ⟨b, hbB, a, haNotB, hba⟩ :=
    exists_arc_out_of_subset T hconn (S := B) hb0B (fun h => h.1 hC0)
  have haNotC : a ∉ C := fun haC =>
    ((hT.complete a b (fun h => hbB.1 (h ▸ haC))).mp (hbB.2 a haC)) hba
  have haA : a ∈ A := (hpart a haNotC).resolve_right haNotB
  have hne_ba : b ≠ a := fun h => hT.irrefl b (h ▸ hba)
  let f : Fin (m + 1) → V := fun i =>
    if i.val = 0 then C[0]'(by omega)
    else if i.val = 1 then b
    else if i.val = 2 then a
    else C[i.val - 1]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hne_ba hij)
      | exact False.elim (hne_ba hij.symm)
      | exact False.elim (hbB.1 (hij ▸ List.getElem_mem _))
      | exact False.elim (haA.1 (hij ▸ List.getElem_mem _))
      | exact Fin.ext (by have := hCnd.getElem_inj_iff.mp hij; omega)
  refine ⟨List.ofFn f, List.length_ofFn, ⟨by rw [List.length_ofFn]; omega, ?_⟩,
    List.nodup_ofFn.mpr hfinj, fun i => ?_⟩
  · rw [List.getElem_ofFn]
    exact hC0v
  · rw [List.getElem_ofFn, List.getElem_ofFn]
    have hilt := i.isLt
    by_cases h0 : i.val = 0
    · simp only [f, h0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m + 1),
        Nat.one_ne_zero]
      exact hbB.2 _ hC0
    · by_cases h1 : i.val = 1
      · simp only [f, h1, Nat.one_ne_zero, ↓reduceIte,
          show (1 + 1) % (m + 1) = 2 from Nat.mod_eq_of_lt (by omega), OfNat.ofNat_ne_zero,
          Nat.reduceEqDiff]
        exact hba
      · by_cases h2 : i.val = 2
        · simp only [f, h2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
            show (2 + 1) % (m + 1) = 3 from Nat.mod_eq_of_lt (by omega)]
          exact haA.2 _ (List.getElem_mem (by omega))
        · exact pinnedDirCycle_tail_adj h3m ⟨hClen, ⟨by omega, hC0v⟩, hCnd, hCadj⟩ f
            (t0 := 3) (by omega) rfl
            (fun t ht1 ht2 => by
              simp only [f, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega,
                ↓reduceIte])
            (i := i) (by omega)

/-- **Moon's vertex-pancyclicity theorem** (Moon 1966, Theorem 1): every vertex of a strongly
connected finite tournament on `n ≥ 3` vertices belongs to a simple directed cycle of every length
`3 ≤ ℓ ≤ n`. -/
private lemma moon_vertex_pancyclic {V : Type u} [Fintype V]
    {T : V → V → Prop} (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V)
    (hconn : IsStronglyConnDigraph T) (v0 : V) (ℓ : ℕ) (h3 : 3 ≤ ℓ) (hle : ℓ ≤ Fintype.card V) :
    HasDirCycleThrough T v0 ℓ := by
  classical
  have hind : ∀ d : ℕ, d + 3 ≤ Fintype.card V → ∃ C : List V, IsPinnedDirCycle T v0 (d + 3) C := by
    intro d
    induction d with
    | zero => intro _; exact exists_dirTriangle_through hT hcard hconn v0
    | succ d ih =>
      intro hd
      obtain ⟨C, hC⟩ := ih (by omega)
      by_cases hmixed : ∃ x : V, x ∉ C ∧
          (∃ i : Fin (d + 3), T (C[i.val]'(Nat.lt_of_lt_of_eq i.isLt hC.choose.symm)) x) ∧
          (∃ j : Fin (d + 3), T x (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt hC.choose.symm)))
      · obtain ⟨x, hxC, hin, hout⟩ := hmixed
        exact extend_dirCycle_mixed hT (by omega) hC hxC hin hout
      · exact extend_dirCycle_uniform hT hconn (by omega) (by omega) hC hmixed
  obtain ⟨C, hlen, ⟨hpos, hC0⟩, hnd, hadj⟩ := hind (ℓ - 3) (by omega)
  have heq : ℓ - 3 + 3 = ℓ := by omega
  rw [← heq]
  exact ⟨C, hlen, hC0 ▸ List.getElem_mem hpos, hnd, hadj⟩

/-- **Camion's theorem and Moon's vertex-pancyclicity theorem** (Camion 1959; Moon 1966,
Theorem 1; exact locators not verified offline): a finite tournament on at least `3` vertices is
strongly connected iff it has a directed Hamiltonian cycle, and in that case every vertex `v`
belongs to a simple directed cycle of every length `3 ≤ ℓ ≤ Fintype.card V`. -/
theorem camion_and_moon_tournament_iff {V : Type u} [Fintype V]
    (T : V → V → Prop) (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V) :
    (IsStronglyConnDigraph T ↔ HasDirCycleOfLength T (Fintype.card V)) ∧
      (IsStronglyConnDigraph T →
        ∀ (v : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v ℓ) := by
  refine ⟨⟨fun hconn => ?_, isStronglyConn_of_hasDirCycleOfLength (by omega)⟩,
    moon_vertex_pancyclic hT hcard⟩
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hlen, hv0, hnd, hadj⟩ := moon_vertex_pancyclic hT hcard hconn v0 _ hcard le_rfl
  exact ⟨l, hlen, List.ne_nil_of_mem hv0, hnd, hadj⟩

end Cslib.Combinatorics.HamiltonianAndGallai
