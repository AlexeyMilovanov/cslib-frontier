/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Simultaneous Cross-Edge Existence for Perfect Matchings

Proves `exists_perfectMatching_crossEdges_ge`: for any list `feet` of disjoint pairs `(A, B)` of
cardinality `≥ s` in `Fin (2 * m)` (`1 ≤ s ≤ m`, `1 ≤ r ≤ (s + 1) / 2`) satisfying the pure-`ℕ`
Chernoff-style union bound `feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
(8 * m) ^ ((s + 1) / 2)`, there exists a fixed-point-free involution `μ : Equiv.Perm (Fin (2 * m))`
having at least `r` cross-edges between `p.fst` and `p.snd` for every `p ∈ feet`.

## Main definitions

* `Cslib.BranchingPrograms.PerfMatch`: subtype of fixed-point-free involutions on `Fin (2 * m)`
  (perfect matchings).

## Main results

* `Cslib.BranchingPrograms.exists_perfectMatching_crossEdges_ge`: pure-`ℕ` probabilistic-method
  existence of a perfect matching with simultaneously many cross-edges across a list of balanced
  disjoint feet.

## Implementation notes

* Rather than using `Real` or `ENNReal` probabilities, the Chernoff moment bound is proved
  directly in `ℕ` by downward induction on the number of remaining greedy steps (`greedyCrossFrom`)
  over extension fibers `perfMatchExt V φ` (`greedyCross_exp_bound`).
* Swap conjugation (`card_perfMatch_ext_fiber_eq`) shows all partner fibers outside `V ∪ {a}` have
  equal cardinality, giving exact factor cancellation without division.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Fixed-point-free involutions (`PerfMatch`) and greedy cross-edge moment bound -/

/-- Fixed-point-free involutions (perfect matchings) on `Fin (2 * m)`. -/
abbrev PerfMatch (m : ℕ) :=
  {μ : Equiv.Perm (Fin (2 * m)) // ∀ u, μ (μ u) = u ∧ μ u ≠ u}

private theorem perfMatch_nonempty (m : ℕ) : Nonempty (PerfMatch m) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun u =>
    if h : u.val % 2 = 0 then ⟨u.val + 1, by omega⟩
    else ⟨u.val - 1, by omega⟩
  have hinv : Function.Involutive f := fun u => by
    dsimp only [f]
    by_cases h : u.val % 2 = 0
    · rw [dite_eq_left h]
      have h2 : ¬ (u.val + 1) % 2 = 0 := by omega
      rw [dite_eq_right h2]
      apply Fin.ext
      dsimp only
      omega
    · rw [dite_eq_right h]
      have h2 : (u.val - 1) % 2 = 0 := by omega
      rw [dite_eq_left h2]
      apply Fin.ext
      dsimp only
      omega
  have hne : ∀ u, f u ≠ u := fun u => by
    dsimp only [f]
    by_cases h : u.val % 2 = 0
    · rw [dite_eq_left h]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · rw [dite_eq_right h]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
  exact ⟨⟨hinv.toPerm f, fun u => ⟨hinv u, hne u⟩⟩⟩

section GreedyCross

variable {m : ℕ}

private noncomputable def perfMatchExt (V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) : Finset (PerfMatch m) := by
  classical
  exact univ.filter fun μ : PerfMatch m => ∀ u ∈ V, μ.val u = φ u

private noncomputable def greedyCrossFrom (A B : Finset (Fin (2 * m))) :
    ℕ → Finset (Fin (2 * m)) → PerfMatch m → ℕ
  | 0, _, _ => 0
  | d + 1, V, μ =>
    if h : (A \ V).Nonempty then
      let a := (A \ V).min' h
      (if μ.val a ∈ B then 1 else 0) + greedyCrossFrom A B d (V ∪ {a, μ.val a}) μ
    else 0

private theorem greedyCrossFrom_le_steps (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ d
  | 0, _, _ => le_rfl
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    by_cases h : (A \ V).Nonempty
    · rw [dite_eq_left h]
      have ih := greedyCrossFrom_le_steps A B d (V ∪ {(A \ V).min' h, μ.val ((A \ V).min' h)}) μ
      split_ifs <;> omega
    · rw [dite_eq_right h]
      exact Nat.zero_le _

private theorem greedyCrossFrom_le_cross_outside (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ #((A \ V).filter fun u => μ.val u ∈ B)
  | 0, _, _ => Nat.zero_le _
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    by_cases h : (A \ V).Nonempty
    · rw [dite_eq_left h]
      set a := (A \ V).min' h
      have ha_mem : a ∈ A \ V := Finset.min'_mem (A \ V) h
      have ih := greedyCrossFrom_le_cross_outside A B d (V ∪ {a, μ.val a}) μ
      have hsub : ((A \ (V ∪ {a, μ.val a})).filter fun u => μ.val u ∈ B) ⊆
          ((A \ V).filter fun u => μ.val u ∈ B).erase a := by
        intro u hu
        rw [mem_filter, Finset.mem_sdiff] at hu
        rw [Finset.mem_erase, mem_filter, Finset.mem_sdiff]
        have hu_notV : u ∉ V := fun hV => hu.left.right (Finset.mem_union_left _ hV)
        have hu_nea : u ≠ a := fun heq =>
          hu.left.right (Finset.mem_union_right _ (heq ▸ Finset.mem_insert_self _ _))
        exact ⟨hu_nea, ⟨hu.left.left, hu_notV⟩, hu.right⟩
      by_cases hB : μ.val a ∈ B
      · rw [ite_eq_left hB]
        have ha_in : a ∈ (A \ V).filter fun u => μ.val u ∈ B := mem_filter.mpr ⟨ha_mem, hB⟩
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_erase_add_one ha_in
        omega
      · rw [ite_eq_right hB, zero_add]
        exact ih.trans ((Finset.card_le_card hsub).trans Finset.card_erase_le)
    · rw [dite_eq_right h]
      exact Nat.zero_le _

/-- Swap conjugation preserves `PerfMatch m` and shows all partner fibers outside `V ∪ {a}` have
identical cardinality. -/
private theorem card_perfMatch_ext_fiber_eq (V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) (hVclosed : ∀ u ∈ V, φ u ∈ V)
    (a : Fin (2 * m)) {v₁ v₂ : Fin (2 * m)} (hv₁ : v₁ ∉ V ∪ {a}) (hv₂ : v₂ ∉ V ∪ {a}) :
    #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₁) =
      #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₂) := by
  classical
  let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap v₁ v₂
  have hτ_inv : ∀ u, τ (τ u) = u := fun u => Equiv.swap_apply_self v₁ v₂ u
  have hτ_fix_V : ∀ u ∈ V, τ u = u := fun u hu =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hv₁ (Finset.mem_union_left _ (h ▸ hu)))
      (fun h => hv₂ (Finset.mem_union_left _ (h ▸ hu)))
  have hτ_fix_a : τ a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hv₁ (Finset.mem_union_right _ (by simp [h])))
      (fun h => hv₂ (Finset.mem_union_right _ (by simp [h])))
  have hconj_pm : ∀ μ : PerfMatch m, ∀ u, (τ * μ.val * τ) ((τ * μ.val * τ) u) = u ∧
      (τ * μ.val * τ) u ≠ u := fun μ u => by
    refine ⟨?_, ?_⟩
    · change τ (μ.val (τ (τ (μ.val (τ u))))) = u
      rw [hτ_inv, (μ.property (τ u)).left, hτ_inv]
    · intro heq
      have h1 : τ (μ.val (τ u)) = u := heq
      have h2 : μ.val (τ u) = τ u := by
        have := congrArg τ h1
        rwa [hτ_inv] at this
      exact (μ.property (τ u)).right h2
  let conj (μ : PerfMatch m) : PerfMatch m := ⟨τ * μ.val * τ, hconj_pm μ⟩
  have hconj_invol : ∀ μ : PerfMatch m, conj (conj μ) = μ := fun μ => by
    apply Subtype.ext
    apply Equiv.ext
    intro u
    change τ (τ (μ.val (τ (τ u)))) = μ.val u
    rw [hτ_inv, hτ_inv]
  refine Finset.card_bij (fun μ _ => conj μ) (fun μ hμ => ?_)
    (fun μ₁ _ μ₂ _ heq => by rw [← hconj_invol μ₁, ← hconj_invol μ₂, heq])
    (fun μ hμ => ⟨conj μ, ?_, hconj_invol μ⟩)
  · rcases (mem_filter.mp hμ).right with ⟨hV, ha1⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun u hu => ?_, ?_⟩
    · change τ (μ.val (τ u)) = φ u
      rw [hτ_fix_V u hu, hV u hu, hτ_fix_V (φ u) (hVclosed u hu)]
    · change τ (μ.val (τ a)) = v₂
      rw [hτ_fix_a, ha1]
      exact Equiv.swap_apply_left v₁ v₂
  · rcases (mem_filter.mp hμ).right with ⟨hV, ha2⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun u hu => ?_, ?_⟩
    · change τ (μ.val (τ u)) = φ u
      rw [hτ_fix_V u hu, hV u hu, hτ_fix_V (φ u) (hVclosed u hu)]
    · change τ (μ.val (τ a)) = v₁
      rw [hτ_fix_a, ha2]
      exact Equiv.swap_apply_right v₁ v₂

/-- Single-partner extension properties for `V' = V ∪ {a, v}` and `φ' = update (update φ a v) v a`
used inside the induction step of `greedyCross_exp_bound`. -/
private theorem perfMatchExt_insert_pair (B V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) {a v : Fin (2 * m)} {t c : ℕ}
    (haV : a ∉ V) (haB : a ∉ B) (hvV : v ∉ V) (hva : v ≠ a)
    (hVcard : V.card = 2 * t) (hVcl : ∀ u ∈ V, φ u ∈ V) (hBVcard : (B ∩ V).card = c) :
    (V ∪ {a, v}).card = 2 * (t + 1) ∧
    (∀ u ∈ V ∪ {a, v}, Function.update (Function.update φ a v) v a u ∈ V ∪ {a, v}) ∧
    (B ∩ (V ∪ {a, v})).card = c + (if v ∈ B then 1 else 0) ∧
    (univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v) =
      perfMatchExt (V ∪ {a, v}) (Function.update (Function.update φ a v) v a) := by
  classical
  have hdisj : Disjoint V ({a, v} : Finset (Fin (2 * m))) :=
    Finset.disjoint_right.mpr fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact haV
      · rw [Finset.mem_singleton.mp hu']
        exact hvV
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hVcard, Finset.card_pair hva.symm]
    omega
  · intro u hu
    rcases Finset.mem_union.mp hu with huV | huav
    · have hne1 : u ≠ v := fun h => hvV (h ▸ huV)
      have hne2 : u ≠ a := fun h => haV (h ▸ huV)
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
      exact Finset.mem_union_left _ (hVcl u huV)
    · rcases Finset.mem_insert.mp huav with rfl | huv
      · rw [Function.update_of_ne hva.symm, Function.update_self]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [Finset.mem_singleton.mp huv, Function.update_self]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · have hdisjB : Disjoint (B ∩ V) (B ∩ {a, v}) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjB, hBVcard]
    congr 1
    by_cases hvB : v ∈ B
    · have heq : B ∩ {a, v} = {v} := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huB, rfl | rfl⟩
          · exact absurd huB haB
          · rfl
        · rintro rfl
          exact ⟨hvB, Or.inr rfl⟩
      rw [ite_eq_left hvB, heq, Finset.card_singleton]
    · have heq : B ∩ {a, v} = ∅ := by
        ext u
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨huB, huv⟩ => ?_, fun h => absurd h (notMem_empty _)⟩
        rcases huv with rfl | rfl
        · exact False.elim (haB huB)
        · exact False.elim (hvB huB)
      rw [ite_eq_right hvB, heq, Finset.card_empty]
  · ext μ
    simp only [perfMatchExt, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hV, hav⟩ u hu
      rcases Finset.mem_union.mp hu with huV | huav
      · have hne1 : u ≠ v := fun h => hvV (h ▸ huV)
        have hne2 : u ≠ a := fun h => haV (h ▸ huV)
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hV u huV
      · rcases Finset.mem_insert.mp huav with rfl | huv
        · rw [Function.update_of_ne hva.symm, Function.update_self]
          exact hav
        · rw [Finset.mem_singleton.mp huv, Function.update_self, ← hav]
          exact (μ.property a).left
    · intro hV'
      refine ⟨fun u hu => ?_, ?_⟩
      · have h1 := hV' u (Finset.mem_union_left _ hu)
        have hne1 : u ≠ v := fun h => hvV (h ▸ hu)
        have hne2 : u ≠ a := fun h => haV (h ▸ hu)
        rwa [Function.update_of_ne hne1, Function.update_of_ne hne2] at h1
      · have h1 := hV' a (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        rwa [Function.update_of_ne hva.symm, Function.update_self] at h1

/-- Pure-`ℕ` exponential moment bound for `greedyCrossFrom` on any partial-matching extension
fiber `perfMatchExt V φ`. -/
private theorem greedyCross_exp_bound {s : ℕ} (hsm : s ≤ m)
    (A B : Finset (Fin (2 * m))) (hAB : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card) :
    ∀ (d t c : ℕ), t + d = (s + 1) / 2 →
      ∀ (V : Finset (Fin (2 * m))) (φ : Fin (2 * m) → Fin (2 * m)),
        V.card = 2 * t → (∀ u ∈ V, φ u ∈ V) → (B ∩ V).card = c → c ≤ t →
        (4 * m) ^ d * ∑ μ ∈ perfMatchExt V φ, 2 ^ (d - greedyCrossFrom A B d V μ) ≤
          (8 * m - s) ^ d * (perfMatchExt V φ).card := by
  classical
  intro d
  induction d with
  | zero =>
    intro t c _ V φ _ _ _ _
    simp [greedyCrossFrom]
  | succ d ih =>
    intro t c htd V φ hVcard hVcl hBVcard hct
    set Ext : Finset (PerfMatch m) := perfMatchExt V φ
    have h2t_lt_s : 2 * t < s := by omega
    have hAV_ne : (A \ V).Nonempty := by
      have hcard : 0 < (A \ V).card := by
        have h1 := Finset.le_card_sdiff V A
        omega
      exact Finset.card_pos.mp hcard
    set a := (A \ V).min' hAV_ne
    have ha_mem : a ∈ A \ V := Finset.min'_mem (A \ V) hAV_ne
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha_mem).left
    have haV : a ∉ V := (Finset.mem_sdiff.mp ha_mem).right
    have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
    set Rem : Finset (Fin (2 * m)) := (V ∪ {a})ᶜ
    have hRem_card : Rem.card = 2 * m - 2 * t - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_right.mpr haV), hVcard, Finset.card_singleton]
      omega
    have hRem_ne : Rem.Nonempty := by
      have hpos : 0 < Rem.card := by
        rw [hRem_card, Nat.sub_sub]
        exact Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.le_trans h2t_lt_s hsm) (by omega))
      exact Finset.card_pos.mp hpos
    -- Partition `Ext` uniformly by the partner `μ.val a ∈ Rem`.
    let Fib (v : Fin (2 * m)) : Finset (PerfMatch m) :=
      univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v
    have hmap_mem : ∀ μ ∈ Ext, μ.val a ∈ Rem := fun μ hμ => by
      have hV := (mem_filter.mp hμ).right
      rw [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
      rintro (hmemV | heq)
      · have h1 : μ.val (μ.val a) = a := (μ.property a).left
        have h2 : μ.val (μ.val a) = φ (μ.val a) := hV (μ.val a) hmemV
        exact haV (h1 ▸ h2 ▸ hVcl (μ.val a) hmemV)
      · exact (μ.property a).right heq
    have hFib_eq : ∀ v ∈ Rem, Fib v = Ext.filter fun μ => μ.val a = v := fun v _ => by
      ext μ
      simp [Fib, Ext, perfMatchExt]
    obtain ⟨v₀, hv₀⟩ := hRem_ne
    set K := (Fib v₀).card
    have hFib_card : ∀ v ∈ Rem, (Fib v).card = K := fun v hv =>
      card_perfMatch_ext_fiber_eq V φ hVcl a (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hv₀)
    have hExt_card : Ext.card = Rem.card * K := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun μ : PerfMatch m => μ.val a)
        (s := Ext) (t := Rem) hmap_mem
      rw [hpart]
      calc ∑ v ∈ Rem, #(Ext.filter fun μ => μ.val a = v)
          = ∑ v ∈ Rem, #(Fib v) := Finset.sum_congr rfl fun v hv => by rw [← hFib_eq v hv]
        _ = ∑ _v ∈ Rem, K := Finset.sum_congr rfl fun v hv => hFib_card v hv
        _ = Rem.card * K := by simp
    -- Apply the induction hypothesis to each partner fiber `Fib v`.
    have hstep_v : ∀ v ∈ Rem,
        (4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) ≤
          (if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K := by
      intro v hv
      have hv_not : v ∉ V ∪ {a} := Finset.mem_compl.mp hv
      have hvV : v ∉ V := fun h => hv_not (Finset.mem_union_left _ h)
      have hva : v ≠ a := fun h => hv_not (Finset.mem_union_right _ (by simp [h]))
      let V' : Finset (Fin (2 * m)) := V ∪ {a, v}
      let φ' : Fin (2 * m) → Fin (2 * m) := Function.update (Function.update φ a v) v a
      obtain ⟨hV'_card, hV'_cl, hBV'_card, hFib_eq_Ext'⟩ :=
        perfMatchExt_insert_pair B V φ haV haB hvV hva hVcard hVcl hBVcard
      have hih := ih (t + 1) (c + if v ∈ B then 1 else 0) (by omega) V' φ'
        hV'_card hV'_cl hBV'_card (by split_ifs <;> omega)
      rw [← hFib_eq_Ext', hFib_card v hv] at hih
      have hterm : ∀ μ ∈ Fib v,
          2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
            (if v ∈ B then 1 else 2) * 2 ^ (d - greedyCrossFrom A B d V' μ) := by
        intro μ hμ
        have hav : μ.val a = v := (mem_filter.mp hμ).right.right
        have hgc : greedyCrossFrom A B (d + 1) V μ =
            (if v ∈ B then 1 else 0) + greedyCrossFrom A B d V' μ := by
          dsimp only [greedyCrossFrom]
          rw [dite_eq_left hAV_ne]
          simp only [a, hav, V']
        have hle_d : greedyCrossFrom A B d V' μ ≤ d := greedyCrossFrom_le_steps A B d V' μ
        rw [hgc]
        by_cases hvB : v ∈ B
        · simp only [hvB, ↓reduceIte, one_mul]
          congr 1
          omega
        · simp only [hvB, ↓reduceIte, zero_add]
          have hsub : d + 1 - greedyCrossFrom A B d V' μ =
              (d - greedyCrossFrom A B d V' μ) + 1 := by omega
          rw [hsub, pow_succ']
      calc (4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)
          = (4 * m) ^ d * ∑ μ ∈ Fib v,
              (if v ∈ B then 1 else 2) * 2 ^ (d - greedyCrossFrom A B d V' μ) := by
            congr 1
            exact Finset.sum_congr rfl hterm
        _ = (if v ∈ B then 1 else 2) *
              ((4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d - greedyCrossFrom A B d V' μ)) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ (if v ∈ B then 1 else 2) * ((8 * m - s) ^ d * K) := Nat.mul_le_mul_left _ hih
        _ = (if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K := by ring
    -- Sum over `v ∈ Rem` and combine with `h := #(Rem ∩ B) ≥ s - c ≥ s / 2`.
    have hsplit_sum : ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
        ∑ v ∈ Rem, ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      exact Finset.sum_congr rfl fun v hv => by rw [← hFib_eq v hv]
    set h := (Rem ∩ B).card
    have hh_ge : s - c ≤ h := by
      have h1 : B \ V ⊆ Rem ∩ B := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
        refine ⟨?_, hu.left⟩
        rintro (huV | rfl)
        · exact hu.right huV
        · exact haB hu.left
      have h2 : (B \ V).card = B.card - (B ∩ V).card := by
        have := Finset.card_sdiff_add_card_inter B V
        omega
      have h3 := Finset.card_le_card h1
      omega
    have h2h : s ≤ 2 * h := by omega
    have hwt_sum : ∑ v ∈ Rem, (if v ∈ B then (1 : ℕ) else 2) = 2 * Rem.card - h := by
      have h1 : ∑ v ∈ Rem, (if v ∈ B then (1 : ℕ) else 2) + h = 2 * Rem.card := by
        have h2 : h = ∑ v ∈ Rem, if v ∈ B then (1 : ℕ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.filter_mem_eq_inter]
        rw [h2, ← Finset.sum_add_distrib]
        calc ∑ v ∈ Rem, ((if v ∈ B then (1 : ℕ) else 2) + if v ∈ B then 1 else 0)
            = ∑ _v ∈ Rem, 2 := Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
          _ = 2 * Rem.card := by simp [Nat.mul_comm]
      omega
    have hRem_le_2m : Rem.card ≤ 2 * m := by
      have := Finset.card_le_univ Rem
      simpa using this
    have hlin : 4 * m * (2 * Rem.card - h) ≤ (8 * m - s) * Rem.card := by
      have hh_le_Rem : h ≤ Rem.card := Finset.card_le_card Finset.inter_subset_left
      have h1 : s * Rem.card ≤ 4 * m * h := by
        calc s * Rem.card ≤ (2 * h) * (2 * m) := Nat.mul_le_mul h2h hRem_le_2m
          _ = 4 * m * h := by ring
      have h2 : 4 * m * (2 * Rem.card - h) + 4 * m * h = 8 * m * Rem.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        ring
      have h3 : (8 * m - s) * Rem.card + s * Rem.card = 8 * m * Rem.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    calc (4 * m) ^ (d + 1) * ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)
        = 4 * m * ∑ v ∈ Rem,
            ((4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)) := by
          rw [hsplit_sum, pow_succ', mul_assoc, Finset.mul_sum]
      _ ≤ 4 * m * ∑ v ∈ Rem, ((if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hstep_v)
      _ = 4 * m * ((∑ v ∈ Rem, if v ∈ B then (1 : ℕ) else 2) * ((8 * m - s) ^ d * K)) := by
          sum_ring
      _ = (4 * m * (2 * Rem.card - h)) * ((8 * m - s) ^ d * K) := by
          rw [hwt_sum]
          ring
      _ ≤ ((8 * m - s) * Rem.card) * ((8 * m - s) ^ d * K) := Nat.mul_le_mul_right _ hlin
      _ = (8 * m - s) ^ (d + 1) * Ext.card := by
          rw [hExt_card, pow_succ']
          ring

end GreedyCross

/-! ### Main simultaneous cross-edge existence theorem -/

/-- **Pure-`ℕ` simultaneous cross-edge existence for fixed-point-free involutions**: for any list
`feet` of disjoint pairs `(A, B)` of cardinality `≥ s` in `Fin (2 * m)` (`s ≤ m`, `1 ≤ r ≤
(s + 1) / 2`), if `feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
(8 * m) ^ ((s + 1) / 2)`, there exists a fixed-point-free involution `μ : Equiv.Perm (Fin (2 * m))`
(`∀ u, μ (μ u) = u ∧ μ u ≠ u`) satisfying `r ≤ #{u ∈ p.fst | μ u ∈ p.snd}` for every
`p ∈ feet`. -/
theorem exists_perfectMatching_crossEdges_ge {m s r : ℕ}
    (hsm : s ≤ m) (hr1 : 1 ≤ r) (hrs : r ≤ (s + 1) / 2)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (hdisj : ∀ p ∈ feet, Disjoint p.fst p.snd)
    (hleft : ∀ p ∈ feet, s ≤ p.fst.card)
    (hright : ∀ p ∈ feet, s ≤ p.snd.card)
    (hlen : feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
      (8 * m) ^ ((s + 1) / 2)) :
    ∃ μ : Equiv.Perm (Fin (2 * m)),
      (∀ u, μ (μ u) = u ∧ μ u ≠ u) ∧
      ∀ p ∈ feet, r ≤ #(p.fst.filter fun u => μ u ∈ p.snd) := by
  classical
  set T := (s + 1) / 2
  have hPM_pos : 0 < Fintype.card (PerfMatch m) := by
    let := perfMatch_nonempty m
    exact Fintype.card_pos
  let Bad (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) : Finset (PerfMatch m) :=
    univ.filter fun μ => #(p.fst.filter fun u => μ.val u ∈ p.snd) < r
  -- Markov bound on each bad event `Bad p` using `greedyCross_exp_bound` at `V = ∅`.
  have hbad_bound : ∀ p ∈ feet,
      (8 * m) ^ T * #(Bad p) ≤ 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by
    intro p hp
    have hexp := greedyCross_exp_bound hsm p.fst p.snd (hdisj p hp) (hleft p hp) (hright p hp)
      T 0 0 (by omega) ∅ id rfl (fun _ hu => absurd hu (notMem_empty _)) (by simp) le_rfl
    have hExt_univ : perfMatchExt (m := m) ∅ id = univ := by
      ext μ
      simp [perfMatchExt]
    rw [hExt_univ, Finset.card_univ] at hexp
    have hbad_sum : 2 ^ (T - (r - 1)) * #(Bad p) ≤
        ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) := by
      calc 2 ^ (T - (r - 1)) * #(Bad p)
          = ∑ _μ ∈ Bad p, 2 ^ (T - (r - 1)) := by simp [Nat.mul_comm]
        _ ≤ ∑ μ ∈ Bad p, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) := by
            refine Finset.sum_le_sum fun μ hμ => Nat.pow_le_pow_right two_pos ?_
            have hlt : #(p.fst.filter fun u => μ.val u ∈ p.snd) < r := (mem_filter.mp hμ).right
            have hgc := greedyCrossFrom_le_cross_outside p.fst p.snd T ∅ μ
            rw [Finset.sdiff_empty] at hgc
            omega
        _ ≤ ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h8pow : (8 * m) ^ T = 2 ^ (r - 1) * (2 ^ (T - (r - 1)) * (4 * m) ^ T) := by
      have h1 : 2 ^ (r - 1) * 2 ^ (T - (r - 1)) = 2 ^ T := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc (8 * m) ^ T = (2 * (4 * m)) ^ T := by ring
        _ = 2 ^ T * (4 * m) ^ T := Nat.mul_pow 2 (4 * m) T
        _ = 2 ^ (r - 1) * (2 ^ (T - (r - 1)) * (4 * m) ^ T) := by rw [← h1, mul_assoc]
    calc (8 * m) ^ T * #(Bad p)
        = 2 ^ (r - 1) * ((4 * m) ^ T * (2 ^ (T - (r - 1)) * #(Bad p))) := by
            rw [h8pow]
            ring
      _ ≤ 2 ^ (r - 1) * ((4 * m) ^ T * ∑ μ : PerfMatch m,
            2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad_sum)
      _ ≤ 2 ^ (r - 1) * ((8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
          Nat.mul_le_mul_left _ hexp
      _ = 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by ring
  -- Union bound over `p ∈ feet` leaves at least one good perfect matching.
  let AllBad : Finset (PerfMatch m) := feet.toFinset.biUnion Bad
  have hAllBad_lt : AllBad.card < Fintype.card (PerfMatch m) := by
    have hmul_lt : (8 * m) ^ T * AllBad.card < (8 * m) ^ T * Fintype.card (PerfMatch m) := by
      calc (8 * m) ^ T * AllBad.card
          ≤ (8 * m) ^ T * ∑ p ∈ feet.toFinset, #(Bad p) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ feet.toFinset, (8 * m) ^ T * #(Bad p) := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ feet.toFinset, (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
            Finset.sum_le_sum fun p hp => hbad_bound p (List.mem_toFinset.mp hp)
        _ = feet.toFinset.card * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) := by
            simp
        _ ≤ feet.length * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le feet)
        _ = (feet.length * 2 ^ (r - 1) * (8 * m - s) ^ T) * Fintype.card (PerfMatch m) := by ring
        _ < (8 * m) ^ T * Fintype.card (PerfMatch m) := Nat.mul_lt_mul_of_pos_right hlen hPM_pos
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hex_good : ∃ μ : PerfMatch m, μ ∉ AllBad := by
    by_contra hall
    push Not at hall
    have huniv : AllBad = univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hAllBad_lt
    exact lt_irrefl _ hAllBad_lt
  obtain ⟨μ, hμ⟩ := hex_good
  refine ⟨μ.val, μ.property, fun p hp => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hμ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, mem_filter.mpr ⟨mem_univ μ, hlt⟩⟩)

end Cslib.BranchingPrograms
