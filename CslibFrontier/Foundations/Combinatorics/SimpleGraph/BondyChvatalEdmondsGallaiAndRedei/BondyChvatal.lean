/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bondy–Chvátal Hamiltonian Closure, Ore's Theorem, and Dirac's Theorem

Zero-`Real` formalization of the Ore–Bondy–Chvátal 2-opt edge-addition invariance, the synchronous
iterated Bondy–Chvátal closure, and the classical degree-sum theorems of Ore (1960) and Dirac
(1952).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.addSingleEdge`: adding a single edge between two
  vertices of a `SimpleGraph`.
* `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalStep`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosureAux`,
  `Cslib.Combinatorics.HamiltonianAndGallai.bondyChvatalClosure`: synchronous Bondy–Chvátal
  closure step and iterated canonical closure.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_addSingleEdge`: Ore–Bondy–Chvátal
  2-opt edge-addition invariance.
* `Cslib.Combinatorics.HamiltonianAndGallai.isHamiltonian_iff_bondyChvatalClosure`: Bondy–Chvátal
  Hamiltonian closure fixed-point and equivalence theorem.
* `Cslib.Combinatorics.HamiltonianAndGallai.ore_isHamiltonian`,
  `Cslib.Combinatorics.HamiltonianAndGallai.dirac_isHamiltonian`: Ore's and Dirac's theorems.

## Implementation notes

Hamiltonian cycles on `n = Fintype.card V ≥ 3` vertices are manipulated via cyclic bijections
`f : Fin n ≃ V` with consecutive wrap-around adjacency (`isHamiltonian_iff_exists_cycEquiv`),
which avoids `SimpleGraph.Walk` path-surgery boilerplate during 2-opt suffix reversals. The
Bondy–Chvátal closure is defined computably by iterating `bondyChvatalStep` `n * n` times while
carrying its `DecidableRel` witness in a `PSigma`, ensuring stabilization because a simple graph on
`n` vertices has strictly fewer than `n * n` edges.

## References

* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. (3) **2** (1952),
  69–81.
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), no. 1, 55.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Cyclic Hamiltonian bijections -/

/-- A finite simple graph on at least `3` vertices is Hamiltonian iff its vertices admit a cyclic
bijection `f : Fin (Fintype.card V) ≃ V` with consecutive wrap-around edges. -/
lemma isHamiltonian_iff_exists_cycEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  set n := Fintype.card V with hn
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard,
    SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · -- Forward direction: extract a cyclic bijection from an embedding of `cycleGraph n`.
    rintro ⟨f, hle⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin n⟩
    refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
    have hadj : (SimpleGraph.cycleGraph n).Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hi := i.isLt
      simp only [Fin.val_sub]
      by_cases hlast : i.val + 1 = n
      · have hmod : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]
        have hsub : n - i.val + 0 = 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsum : n - i.val + (i.val + 1) = n + 1 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact hle hadj
  · -- Backward direction: a cyclic bijection embeds `cycleGraph n` into `G`.
    rintro ⟨f, hadj⟩
    refine ⟨f.toEmbedding, fun a b hab => ?_⟩
    rw [SimpleGraph.cycleGraph_adj'] at hab
    have hstep : ∀ x y : Fin n, (x - y).val = 1 →
        x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro x y hxy
      simp only [Fin.val_sub] at hxy
      have hy := y.isLt
      have hmod : x.val + (n - y.val) ≡ (y.val + 1) % n + (n - y.val) [MOD n] := by
        rw [Nat.ModEq, Nat.add_comm x.val, hxy, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : y.val + 1 + (n - y.val) = n + 1 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Fin.ext ((hmod.add_right_cancel' (n - y.val)).eq_of_lt_of_lt x.isLt
        (Nat.mod_lt _ (by omega)))
    rcases hab with h | h
    · rw [hstep a b h]
      exact (hadj b).symm
    · rw [hstep b a h]
      exact hadj a

/-! ### Single-edge addition and Ore–Bondy–Chvátal 2-opt invariance -/

/-- Adding a single edge between vertices `u` and `v` in `G`. -/
@[expose] def addSingleEdge {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelAddSingleEdgeAdj {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (addSingleEdge G u v).Adj :=
  fun _ _ => by
    unfold addSingleEdge
    dsimp only
    infer_instance

private lemma le_addSingleEdge {V : Type u} (G : SimpleGraph V) (u v : V) :
    G ≤ addSingleEdge G u v :=
  fun _ _ h => Or.inl h

/-- Cyclic rotation permutation `i ↦ (i + k + 1) % n` on `Fin n`. -/
private def cyclicShiftPerm {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : Equiv.Perm (Fin n) :=
  letI : NeZero n := ⟨by omega⟩
  Equiv.addRight (k + ⟨1, by omega⟩)

private lemma cyclicShiftPerm_apply {n : ℕ} (hn : 3 ≤ n) (k i : Fin n) :
    (cyclicShiftPerm hn k i).val = (i.val + k.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  change (i + (k + ⟨1, by omega⟩)).val = (i.val + k.val + 1) % n
  simp only [Fin.val_add]
  rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Break a cyclic bijection of `addSingleEdge G u v` at an index `k` whose step is not in `G` to
obtain a spanning path in `G` from `u` to `v`. -/
private lemma spanningPath_of_cycEquiv_addSingleEdge {V : Type u} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hcard : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V)
    (hf : ∀ i : Fin (Fintype.card V),
      (addSingleEdge G u v).Adj (f i)
        (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩))
    {k : Fin (Fintype.card V)}
    (hk : ¬ G.Adj (f k) (f ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)) :
    ∃ g : Fin (Fintype.card V) ≃ V,
      g ⟨0, by omega⟩ = u ∧ g ⟨Fintype.card V - 1, by omega⟩ = v ∧
      ∀ i : Fin (Fintype.card V - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := by
  let n := Fintype.card V
  have hk_new := (hf k).resolve_left hk
  have hother : ∀ j : Fin n, j ≠ k →
      G.Adj (f j) (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro j hjk
    rcases hf j with h | ⟨_, hpair⟩
    · exact h
    · exfalso
      have hno2 (h1 : j.val = (k.val + 1) % n) (h2 : (j.val + 1) % n = k.val) : False := by
        have h20 : 2 + k.val ≡ 0 + k.val [MOD n] := by
          rw [h1, Nat.mod_add_mod] at h2
          rw [Nat.ModEq, Nat.zero_add, Nat.mod_eq_of_lt k.isLt,
            show 2 + k.val = k.val + 1 + 1 by omega]
          exact h2
        have h2eq0 := (h20.add_right_cancel' k.val).eq_of_lt_of_lt (by omega) (by omega)
        omega
      rcases hk_new.right with ⟨hku, hkv⟩ | ⟨hkv, hku⟩ <;>
        rcases hpair with ⟨hju, hjv⟩ | ⟨hjv, hju⟩
      · exact hjk (f.injective (hju.trans hku.symm))
      · exact hno2 (congrArg Fin.val (f.injective (hjv.trans hkv.symm)))
          (congrArg Fin.val (f.injective (hju.trans hku.symm)))
      · exact hno2 (congrArg Fin.val (f.injective (hju.trans hku.symm)))
          (congrArg Fin.val (f.injective (hjv.trans hkv.symm)))
      · exact hjk (f.injective (hjv.trans hkv.symm))
  let rot : Equiv.Perm (Fin n) := cyclicShiftPerm hcard k
  let g0 : Fin n ≃ V := rot.trans f
  have hg0_step : ∀ i : Fin (n - 1), G.Adj (g0 ⟨i.val, by omega⟩) (g0 ⟨i.val + 1, by omega⟩) := by
    intro i
    have hne : rot ⟨i.val, by omega⟩ ≠ k := fun heq => by
      have hv : (i.val + k.val + 1) % n = k.val := by
        rw [← cyclicShiftPerm_apply hcard k ⟨i.val, by omega⟩]
        exact congrArg Fin.val heq
      have hmod : i.val + 1 + k.val ≡ 0 + k.val [MOD n] := by
        rw [Nat.ModEq, Nat.zero_add, Nat.mod_eq_of_lt k.isLt, Nat.add_right_comm]
        exact hv
      have h0 := (hmod.add_right_cancel' k.val).eq_of_lt_of_lt (by omega) (by omega)
      omega
    have hnext : rot ⟨i.val + 1, by omega⟩ =
        ⟨((rot ⟨i.val, by omega⟩).val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp only
      rw [cyclicShiftPerm_apply hcard, cyclicShiftPerm_apply hcard, Nat.mod_add_mod]
      exact congrArg (· % n) (by dsimp only; omega)
    change G.Adj (f (rot ⟨i.val, by omega⟩)) (f (rot ⟨i.val + 1, by omega⟩))
    rw [hnext]
    exact hother _ hne
  have hg0_zero : g0 ⟨0, by omega⟩ = f ⟨(k.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ := by
    change f (rot ⟨0, by omega⟩) = _
    refine congrArg f (Fin.ext ?_)
    rw [cyclicShiftPerm_apply hcard]
    simp only [Nat.zero_add]
  have hg0_last : g0 ⟨n - 1, by omega⟩ = f k := by
    change f (rot ⟨n - 1, by omega⟩) = _
    refine congrArg f (Fin.ext ?_)
    rw [cyclicShiftPerm_apply hcard, show n - 1 + k.val + 1 = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rcases hk_new.right with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
  · refine ⟨Fin.revPerm.trans g0, ?_, ?_, fun i => ?_⟩
    · change g0 (Fin.rev ⟨0, by omega⟩) = u
      rw [show Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp),
        hg0_last, hku]
    · change g0 (Fin.rev ⟨n - 1, by omega⟩) = v
      rw [show Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega), hg0_zero, hkv]
    · change G.Adj (g0 (Fin.rev ⟨i.val, by omega⟩)) (g0 (Fin.rev ⟨i.val + 1, by omega⟩))
      have hstep := hg0_step ⟨n - 2 - i.val, by omega⟩
      have h1 : (⟨n - 2 - i.val, by omega⟩ : Fin n) = Fin.rev ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have h2 : (⟨n - 2 - i.val + 1, by omega⟩ : Fin n) = Fin.rev ⟨i.val, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [h1, h2] at hstep
      exact hstep.symm
  · exact ⟨g0, hg0_zero.trans hku, hg0_last.trans hkv, hg0_step⟩

/-- **Ore's 2-opt path-closing lemma**: a spanning path `g` from `u` to `v` whose endpoints satisfy
`Fintype.card V ≤ G.degree u + G.degree v` closes into a cyclic Hamiltonian bijection via a suffix
reversal at a crossover index. -/
private lemma exists_cycEquiv_of_spanningPath {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    {u v : V} (hdeg : Fintype.card V ≤ G.degree u + G.degree v)
    (g : Fin (Fintype.card V) ≃ V)
    (hgu : g ⟨0, by omega⟩ = u) (hgv : g ⟨Fintype.card V - 1, by omega⟩ = v)
    (hg_step : ∀ i : Fin (Fintype.card V - 1),
      G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) :
    ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  let n := Fintype.card V
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj u (g ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj v (g ⟨i.val, by omega⟩)
  have hdeg_card (x : V) (idx₀ : Fin n) (φ : Fin (n - 1) → Fin n)
      (hgx : g idx₀ = x) (hφ_inj : Function.Injective φ)
      (hφ_surj : ∀ j : Fin n, j ≠ idx₀ → ∃ i : Fin (n - 1), φ i = j) :
      (Finset.univ.filter fun i : Fin (n - 1) => G.Adj x (g (φ i))).card = G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => g (φ i))
      (fun i hi => (G.mem_neighborFinset x _).mpr (Finset.mem_filter.mp hi).right)
      (fun _ _ _ _ h => hφ_inj (g.injective h)) fun w hw => ?_
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwne : g.symm w ≠ idx₀ := fun h0 =>
      G.loopless.irrefl x ((by rw [← g.apply_symm_apply w, h0, hgx] : w = x) ▸ hw)
    obtain ⟨i, hi⟩ := hφ_surj (g.symm w) hwne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi, g.apply_symm_apply]⟩,
      by rw [hi, g.apply_symm_apply]⟩
  have hAcard : A.card = G.degree u := by
    refine hdeg_card u ⟨0, by omega⟩ (fun i => ⟨i.val + 1, by omega⟩) hgu ?_ ?_
    · intro _ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j hj
      have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  have hBcard : B.card = G.degree v := by
    refine hdeg_card v ⟨n - 1, by omega⟩ (fun i => ⟨i.val, by omega⟩) hgv
      (fun _ _ h => Fin.ext (by simpa only using congrArg Fin.val h)) fun j hj => ?_
    have hne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
    exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
  have hinter : (A ∩ B).Nonempty := by finset_card [A, B]
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  have hiA : G.Adj u (g ⟨i.val + 1, by omega⟩) := hi.left.right
  have hiB : G.Adj v (g ⟨i.val, by omega⟩) := hi.right.right
  let σFun : Fin n → Fin n := fun j =>
    if j.val ≤ i.val then j else ⟨n - 1 - (j.val - (i.val + 1)), by omega⟩
  have hσ_invol : Function.Involutive σFun := fun j => by
    dsimp only [σFun]
    split_ifs with h1 h2
    · rfl
    · dsimp only at h2
      omega
    · exact Fin.ext (by dsimp only; omega)
  refine ⟨hσ_invol.toPerm.trans g, fun j => ?_⟩
  simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, σFun]
  have hjlt := j.isLt
  have hilt := i.isLt
  by_cases hlt : j.val < i.val
  · have hmod : (j.val + 1) % Fintype.card V = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod, show j.val ≤ i.val by omega, show j.val + 1 ≤ i.val by omega, ↓reduceIte]
    exact hg_step ⟨j.val, by omega⟩
  · by_cases heqi : j.val = i.val
    · have hmod : (j.val + 1) % Fintype.card V = i.val + 1 := by
        rw [heqi, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod, show j.val ≤ i.val by omega, show ¬ i.val + 1 ≤ i.val by omega, ↓reduceIte]
      have hj_eq : j = ⟨i.val, by omega⟩ := Fin.ext heqi
      rw [show (⟨n - 1 - (i.val + 1 - (i.val + 1)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
          Fin.ext (by dsimp only; omega), hgv, congrArg g hj_eq]
      exact hiB.symm
    · by_cases hlast : j.val = n - 1
      · have hmod : (j.val + 1) % Fintype.card V = 0 := by
          rw [show j.val + 1 = Fintype.card V by omega, Nat.mod_self]
        simp only [hmod, show ¬ j.val ≤ i.val by omega, Nat.zero_le, ↓reduceIte]
        rw [show (⟨n - 1 - (j.val - (i.val + 1)), by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ from
            Fin.ext (by dsimp only; omega), hgu]
        exact hiA.symm
      · have hmod : (j.val + 1) % Fintype.card V = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, show ¬ j.val ≤ i.val by omega, show ¬ j.val + 1 ≤ i.val by omega,
          ↓reduceIte]
        set t := n - 1 - (j.val + 1 - (i.val + 1))
        have hstep := hg_step ⟨t, by omega⟩
        rw [show (⟨t + 1, by omega⟩ : Fin n) = ⟨n - 1 - (j.val - (i.val + 1)), by omega⟩ from
          Fin.ext (by dsimp only; omega)] at hstep
        exact hstep.symm

/-- **Ore–Bondy–Chvátal edge-addition invariance** (Ore 1960; Bondy–Chvátal 1976; exact locators not
verified offline): for `3 ≤ Fintype.card V` and distinct `u, v` with
`Fintype.card V ≤ G.degree u + G.degree v`, `G` is Hamiltonian iff `addSingleEdge G u v` is
Hamiltonian. -/
theorem isHamiltonian_iff_addSingleEdge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian ↔ (addSingleEdge G u v).IsHamiltonian := by
  have _ := huv
  refine ⟨SimpleGraph.IsHamiltonian.mono (le_addSingleEdge G u v), fun hH => ?_⟩
  by_cases hadjuv : G.Adj u v
  · have hEq : addSingleEdge G u v = G := by
      ext x y
      simp only [addSingleEdge]
      exact ⟨fun h => h.elim id fun ⟨_, h⟩ => h.elim (fun ⟨hx, hy⟩ => hx ▸ hy ▸ hadjuv)
        (fun ⟨hx, hy⟩ => hx ▸ hy ▸ hadjuv.symm), Or.inl⟩
    rwa [hEq] at hH
  · rw [isHamiltonian_iff_exists_cycEquiv _ hcard] at hH ⊢
    obtain ⟨f, hf⟩ := hH
    by_cases hall : ∀ i : Fin (Fintype.card V),
        G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)
    · exact ⟨f, hall⟩
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨g, hgu, hgv, hg_step⟩ := spanningPath_of_cycEquiv_addSingleEdge hcard f hf hk
    exact exists_cycEquiv_of_spanningPath hcard hdeg g hgu hgv hg_step

/-! ### Bondy–Chvátal closure, Ore's theorem, and Dirac's theorem -/

section BondyChvatalClosure

variable {V : Type u} [Fintype V]

/-- One synchronous step of the Bondy–Chvátal closure, adjoining all pairs with degree sum at
least `Fintype.card V`. -/
@[expose] def bondyChvatalStep (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v)
  symm := ⟨fun _ _ h =>
    h.elim (fun a => Or.inl a.symm) (fun ⟨hne, hd⟩ => Or.inr ⟨hne.symm, by omega⟩)⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x) (fun ⟨hne, _⟩ => hne rfl)⟩

instance instDecidableRelBondyChvatalStepAdj [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalStep G).Adj :=
  fun _ _ => by
    unfold bondyChvatalStep
    dsimp only
    infer_instance

/-- Iterated Bondy–Chvátal step carrying its computable `DecidableRel` instance. -/
@[expose] def bondyChvatalClosureAux [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Σ' H : SimpleGraph V, DecidableRel H.Adj
  | 0 => ⟨G, inferInstance⟩
  | k + 1 =>
    let s := bondyChvatalClosureAux G k
    letI := s.snd
    ⟨bondyChvatalStep s.fst, inferInstance⟩

/-- The canonical Bondy–Chvátal closure of `G`, iterated `(Fintype.card V) ^ 2` steps. -/
@[expose] def bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).fst

instance instDecidableRelBondyChvatalClosureAdj [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (bondyChvatalClosure G).Adj :=
  (bondyChvatalClosureAux G (Fintype.card V * Fintype.card V)).snd

private lemma le_bondyChvatalStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ≤ bondyChvatalStep G :=
  fun _ _ h => Or.inl h

private lemma le_bondyChvatalClosureAux [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, G ≤ (bondyChvatalClosureAux G k).fst
  | 0 => le_rfl
  | k + 1 =>
    (le_bondyChvatalClosureAux G k).trans
      (@le_bondyChvatalStep V _ (bondyChvatalClosureAux G k).fst (bondyChvatalClosureAux G k).snd)

/-- Every graph is a subgraph of its Bondy–Chvátal closure. -/
lemma le_bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G ≤ bondyChvatalClosure G :=
  le_bondyChvatalClosureAux G _

private lemma bondyChvatalClosureAux_step_mono [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (bondyChvatalClosureAux G k).fst ≤ (bondyChvatalClosureAux G (k + 1)).fst :=
  @le_bondyChvatalStep V _ (bondyChvatalClosureAux G k).fst (bondyChvatalClosureAux G k).snd

private lemma bondyChvatalStep_congr
    {H₁ H₂ : SimpleGraph V} [d1 : DecidableRel H₁.Adj] [d2 : DecidableRel H₂.Adj] (h : H₁ = H₂) :
    @bondyChvatalStep V _ H₁ d1 = @bondyChvatalStep V _ H₂ d2 := by
  subst h
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hd
  rfl

private lemma bondyChvatalClosureAux_stationary [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hstat : (bondyChvatalClosureAux G (k + 1)).fst = (bondyChvatalClosureAux G k).fst) :
    ∀ j : ℕ, (bondyChvatalClosureAux G (k + j)).fst = (bondyChvatalClosureAux G k).fst
  | 0 => rfl
  | j + 1 => by
    have ih := bondyChvatalClosureAux_stationary G hstat j
    have heq : (bondyChvatalClosureAux G (k + (j + 1))).fst =
        (bondyChvatalClosureAux G (k + 1)).fst :=
      @bondyChvatalStep_congr V _
        (bondyChvatalClosureAux G (k + j)).fst (bondyChvatalClosureAux G k).fst
        (bondyChvatalClosureAux G (k + j)).snd (bondyChvatalClosureAux G k).snd ih
    exact heq.trans hstat

private lemma isHamiltonian_iff_bondyChvatalStep [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ (bondyChvatalStep G).IsHamiltonian := by
  -- Adjoin the new edges one at a time via induction on a finite edge set `E`.
  have haux : ∀ E : Finset (Sym2 V),
      (∀ e ∈ E, ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v) →
      (G.IsHamiltonian ↔ (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      have hbot : G ⊔ SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
        ext x y
        simp
      rw [hbot]
    | @insert e E he ih =>
      intro hE
      obtain ⟨u, v, rfl, huv, hdeg⟩ := hE e (Finset.mem_insert_self e E)
      have hE' : ∀ e' ∈ E,
          ∃ u' v' : V, e' = s(u', v') ∧ u' ≠ v' ∧ Fintype.card V ≤ G.degree u' + G.degree v' :=
        fun e' he' => hE e' (Finset.mem_insert_of_mem he')
      let H := G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      classical
      have hdegH : Fintype.card V ≤ H.degree u + H.degree v :=
        le_trans hdeg (Nat.add_le_add (G.degree_le_of_le le_sup_left)
          (G.degree_le_of_le le_sup_left))
      have hEq : G ⊔ SimpleGraph.fromEdgeSet ((insert s(u, v) E : Finset (Sym2 V)) : Set (Sym2 V)) =
          addSingleEdge H u v := by
        ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, addSingleEdge, H]
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Sym2.eq_iff]
        tauto
      rw [hEq, ih hE']
      exact isHamiltonian_iff_addSingleEdge H hcard huv hdegH
  let E := (bondyChvatalStep G).edgeFinset \ G.edgeFinset
  have hE : ∀ e ∈ E, ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ Fintype.card V ≤ G.degree u + G.degree v := by
    intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases he.left with h | ⟨hne, hd⟩
      · exact False.elim (he.right h)
      · exact ⟨x, y, rfl, hne, hd⟩
  have hEq : G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) = bondyChvatalStep G := by
    ext x y
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, E,
      Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro (h | ⟨⟨h1, _⟩, _⟩)
      · exact Or.inl h
      · exact h1
    · intro h
      by_cases hG : G.Adj x y
      · exact Or.inl hG
      · exact Or.inr ⟨⟨h, hG⟩, (bondyChvatalStep G).ne_of_adj h⟩
  rw [← hEq]
  exact haux E hE

private lemma bondyChvatalClosure_isFixedPoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    ∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  -- Since the graph has strictly fewer than `n^2` edges, some step `k < n^2` is stationary.
  have hex : ∃ k < n * n,
      (bondyChvatalClosureAux G (k + 1)).fst = (bondyChvatalClosureAux G k).fst := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ k ≤ n * n, k ≤ (bondyChvatalClosureAux G k).fst.edgeFinset.card := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hklt : k < n * n := by omega
        have hne := hnone k hklt
        set s := bondyChvatalClosureAux G k
        set s' := bondyChvatalClosureAux G (k + 1)
        have hsub : s.fst.edgeFinset ⊂ s'.fst.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => hne ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono (bondyChvatalClosureAux_step_mono G k) he
          · ext x y
            have hx : s(x, y) ∈ s.fst.edgeFinset ↔ s(x, y) ∈ s'.fst.edgeFinset := by rw [heq]
            simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hx.symm
        have hlt := Finset.card_lt_card hsub
        have ihk := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk hlt)
    have hbig := hgrow (n * n) le_rfl
    set s := bondyChvatalClosureAux G (n * n)
    have hsum : 2 * s.fst.edgeFinset.card = ∑ v : V, s.fst.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges s.fst).symm
    have hdeg_le : ∀ v : V, s.fst.degree v ≤ n - 1 := by
      intro v
      have h1 := s.fst.degree_lt_card_verts v
      omega
    have hsum_le : ∑ v : V, s.fst.degree v ≤ n * (n - 1) := by
      calc
        ∑ v : V, s.fst.degree v ≤ ∑ _v : V, (n - 1) :=
          Finset.sum_le_sum fun v _ => hdeg_le v
        _ = n * (n - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hle_sq : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hpos_sq : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    have hlt_sq : n * (n - 1) < 2 * (n * n) := by omega
    omega
  obtain ⟨k, hklt, hstat⟩ := hex
  have hcl : (bondyChvatalClosureAux G (n * n + 1)).fst = bondyChvatalClosure G := by
    have h1 := bondyChvatalClosureAux_stationary G hstat (n * n - k)
    have h2 := bondyChvatalClosureAux_stationary G hstat (n * n + 1 - k)
    have e1 : k + (n * n - k) = n * n := by omega
    have e2 : k + (n * n + 1 - k) = n * n + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1.symm
  intro u v huv hnot
  by_contra hge
  push Not at hge
  have hadj : (bondyChvatalClosureAux G (n * n + 1)).fst.Adj u v := Or.inr ⟨huv, hge⟩
  rw [hcl] at hadj
  exact hnot hadj

/-- **Bondy–Chvátal closure theorem** (Bondy–Chvátal 1976; exact locators not verified offline):
`bondyChvatalClosure G` has no non-adjacent pair of degree sum at least `Fintype.card V`, and for
`3 ≤ Fintype.card V`, `G` is Hamiltonian iff `bondyChvatalClosure G` is Hamiltonian. -/
theorem isHamiltonian_iff_bondyChvatalClosure [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    (∀ u v : V, u ≠ v → ¬ (bondyChvatalClosure G).Adj u v →
      (bondyChvatalClosure G).degree u + (bondyChvatalClosure G).degree v < Fintype.card V) ∧
    (G.IsHamiltonian ↔ (bondyChvatalClosure G).IsHamiltonian) := by
  refine ⟨bondyChvatalClosure_isFixedPoint G hcard, ?_⟩
  have haux : ∀ k : ℕ, G.IsHamiltonian ↔ (bondyChvatalClosureAux G k).fst.IsHamiltonian := by
    intro k
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      exact ih.trans (@isHamiltonian_iff_bondyChvatalStep V _ _
        (bondyChvatalClosureAux G k).fst (bondyChvatalClosureAux G k).snd hcard)
  exact haux (Fintype.card V * Fintype.card V)

/-- **Ore's theorem** (Ore 1960; exact locators not verified offline): a finite simple graph on
at least `3` vertices whose non-adjacent pairs have degree sum at least `Fintype.card V` is
Hamiltonian. -/
theorem ore_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  have ⟨hfix, hiff⟩ := isHamiltonian_iff_bondyChvatalClosure G hcard
  have htop : bondyChvatalClosure G = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h => (bondyChvatalClosure G).ne_of_adj h, fun huv => ?_⟩
    by_contra hnot
    have hle : G ≤ bondyChvatalClosure G := le_bondyChvatalClosure G
    have hGnot : ¬ G.Adj u v := fun h => hnot (hle h)
    have h1 := hore u v huv hGnot
    have h2 := hfix u v huv hnot
    have hdu : G.degree u ≤ (bondyChvatalClosure G).degree u := G.degree_le_of_le hle
    have hdv : G.degree v ≤ (bondyChvatalClosure G).degree v := G.degree_le_of_le hle
    omega
  rw [hiff, htop]
  exact SimpleGraph.isHamiltonian_top hcard

/-- **Dirac's theorem** (Dirac 1952; exact locators not verified offline): a finite simple graph
on at least `3` vertices satisfying `Fintype.card V ≤ 2 * G.degree v` for every vertex `v` (i.e.
minimum degree at least `⌈|V| / 2⌉`) is Hamiltonian. -/
theorem dirac_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hdir : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian :=
  ore_isHamiltonian G hcard fun u v _ _ => by
    have hu := hdir u
    have hv := hdir v
    omega

end BondyChvatalClosure

end Cslib.Combinatorics.HamiltonianAndGallai
