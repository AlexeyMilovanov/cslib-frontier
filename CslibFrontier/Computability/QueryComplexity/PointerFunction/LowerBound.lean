/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.PointerFunction.Grid
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deterministic Query Lower Bound for the Pointer Function

This module proves that any deterministic decision tree computing `pointerFn m` has depth at
least `m * (m + 3) / 2` (`Cslib.QueryComplexity.le_complexity_depth_pointerFn`)
[GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017].

An adversary maintains an invariant on eliminated columns and touched rows: on the first queried
bit in cell `(i, a)` of an alive column `a`, it commits `val = true` pointing to an eliminated
column's `0`-cell while fewer than `|elim|` rows of `a` are touched, and eliminates `a` with
`val = false` only on the `(|elim| + 1)`-th touched row.

## Main results

* `Cslib.QueryComplexity.le_complexity_depth_pointerFn`: `m * (m + 3) / 2 ≤ t.depth` for
  any decision tree `t` computing `pointerFn m`.

## References

* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree

/-! ### Quadratic deterministic query lower bound (`D(pointerFn m) ≥ m * (m + 3) / 2`) -/

section DeterministicLowerBound

variable {m : ℕ}

/-- State of the deterministic adversary for `pointerFn m`. Cell values and row pointers on touched
cells are determined from `(elim, zeroRow, colPtr)`: `(i, j)` has value `false` iff `j ∈ elim` and
`i = zeroRow j`, and its row pointer is `zeroRow (colPtr i j)`. -/
private structure AdvState (m : ℕ) where
  elim : Finset (Fin (m + 1))
  zeroRow : Fin (m + 1) → Fin m
  touched : Fin (m + 1) → Finset (Fin m)
  colPtr : Fin m → Fin (m + 1) → Fin (m + 1)

/-- Committed value of cell `(i, j)` in adversary state `st`. -/
private def AdvState.val (st : AdvState m) (i : Fin m) (j : Fin (m + 1)) : Bool :=
  !decide (j ∈ st.elim ∧ i = st.zeroRow j)

/-- Committed row pointer of cell `(i, j)` in adversary state `st`. -/
private def AdvState.rowPtr (st : AdvState m) (i : Fin m) (j : Fin (m + 1)) : Fin m :=
  st.zeroRow (st.colPtr i j)

/-- Invariant maintained by the deterministic adversary. -/
private structure AdvValid (st : AdvState m) : Prop where
  elim_card : st.elim.card ≤ m
  elim_zero : ∀ c ∈ st.elim, st.zeroRow c ∈ st.touched c
  touched_col : ∀ j, ∀ i ∈ st.touched j, st.colPtr i j ∈ st.elim
  alive_inj : ∀ a ∉ st.elim, Set.InjOn (fun i => st.colPtr i a) (st.touched a)
  elim_sum : st.elim.card * (st.elim.card + 1) / 2 ≤ ∑ c ∈ st.elim, (st.touched c).card

/-- Total number of touched cells in `st`. -/
private def AdvState.totalTouched (st : AdvState m) : ℕ :=
  ∑ a : Fin (m + 1), (st.touched a).card

/-- Input `x` agrees with `st` on every bit of every touched cell. -/
private def AdvState.Agrees (st : AdvState m) (x : BitString (pointerBits m)) : Prop :=
  ∀ i j, i ∈ st.touched j →
    ∀ off : Fin (cellBits m),
      x (pointerIndexEquiv m ((i, j), off)) =
        encodeCell (st.val i j) (st.rowPtr i j) (st.colPtr i j) off

/-- Every `mkGridInput` matching `st` on touched cells satisfies `st.Agrees`. -/
private theorem agrees_mkGridInput {st : AdvState m}
    {v : Fin m → Fin (m + 1) → Bool} {r : Fin m → Fin (m + 1) → Fin m}
    {c : Fin m → Fin (m + 1) → Fin (m + 1)}
    (hv : ∀ i j, i ∈ st.touched j → v i j = st.val i j)
    (hr : ∀ i j, i ∈ st.touched j → r i j = st.rowPtr i j)
    (hc : ∀ i j, i ∈ st.touched j → c i j = st.colPtr i j) :
    st.Agrees (mkGridInput v r c) := fun i j hij off => by
  rw [mkGridInput_apply, hv i j hij, hr i j hij, hc i j hij]

/-- Every alive column has at most `st.elim.card` touched rows. -/
private theorem AdvValid.card_touched_alive_le {st : AdvState m} (h : AdvValid st)
    {a : Fin (m + 1)} (ha : a ∉ st.elim) : (st.touched a).card ≤ st.elim.card := by
  have himg_sub : (st.touched a).image (fun i => st.colPtr i a) ⊆ st.elim :=
    Finset.image_subset_iff.2 fun i hi => h.touched_col a i hi
  calc (st.touched a).card
      = ((st.touched a).image (fun i => st.colPtr i a)).card :=
        (Finset.card_image_of_injOn (h.alive_inj a ha)).symm
    _ ≤ st.elim.card := Finset.card_le_card himg_sub

/-- Every valid adversary state admits a consistent completion where `pointerFn m` is `true`. -/
private theorem AdvValid.exists_true_completion (hm : 1 ≤ m) {st : AdvState m} (h : AdvValid st) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = true := by
  classical
  obtain ⟨jstar, -, hjstar⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show st.elim.card < (Finset.univ : Finset (Fin (m + 1))).card by
      simpa using Nat.lt_succ_of_le h.elim_card)
  have hfree : ∀ c : Fin (m + 1), c ∉ st.elim → c ≠ jstar → ∃ i : Fin m, i ∉ st.touched c := by
    intro c hc hne
    have hcard_elim : st.elim.card < m := by
      have : (insert jstar (insert c st.elim)).card ≤ m + 1 := by
        simpa using Finset.card_le_univ (insert jstar (insert c st.elim))
      rw [Finset.card_insert_of_notMem (by simp [hjstar, Ne.symm hne]),
        Finset.card_insert_of_notMem hc] at this
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (st.touched c).card < (Finset.univ : Finset (Fin m)).card by
        simpa using (h.card_touched_alive_le hc).trans_lt hcard_elim)
    exact ⟨i, hi⟩
  let zRow (c : Fin (m + 1)) : Fin m :=
    if hc : c ∈ st.elim then st.zeroRow c
    else if hne : c = jstar then ⟨0, hm⟩ else (hfree c hc hne).choose
  let U : Finset (Fin m) := Finset.univ \ st.touched jstar
  let usedCols : Finset (Fin (m + 1)) := (st.touched jstar).image (fun i => st.colPtr i jstar)
  let R : Finset (Fin (m + 1)) := (Finset.univ.erase jstar) \ usedCols
  have hused_sub : usedCols ⊆ Finset.univ.erase jstar := Finset.image_subset_iff.2 fun i hi =>
    Finset.mem_erase.2 ⟨fun heq => hjstar (heq ▸ h.touched_col jstar i hi), Finset.mem_univ _⟩
  have hcard_UR : U.card = R.card := by
    have h2 : usedCols.card = (st.touched jstar).card :=
      Finset.card_image_of_injOn (h.alive_inj jstar hjstar)
    finset_card
  let e : U ≃ R := Finset.equivOfCardEq hcard_UR
  let cJ (i : Fin m) : Fin (m + 1) :=
    if hi : i ∈ st.touched jstar then st.colPtr i jstar
    else (e ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩⟩).val
  have hcJ_ne (i : Fin m) : cJ i ≠ jstar := by
    by_cases hi : i ∈ st.touched jstar
    · simpa only [cJ, hi, ↓reduceDIte] using
        fun (heq : st.colPtr i jstar = jstar) => hjstar (heq ▸ h.touched_col jstar i hi)
    · simpa only [cJ, hi, ↓reduceDIte] using
        (Finset.mem_erase.1 (Finset.mem_sdiff.1 (e ⟨i, _⟩).property).1).1
  let v (i : Fin m) (j : Fin (m + 1)) : Bool :=
    if i ∈ st.touched j then st.val i j else decide (j = jstar)
  let cPtr (i : Fin m) (j : Fin (m + 1)) : Fin (m + 1) :=
    if j = jstar then cJ i else st.colPtr i j
  let rPtr (i : Fin m) (j : Fin (m + 1)) : Fin m :=
    if j = jstar then zRow (cJ i) else st.rowPtr i j
  refine ⟨mkGridInput v rPtr cPtr, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun i j hij => by
      rcases eq_or_ne j jstar with rfl | hj
      · simp [rPtr, cJ, hij, zRow, h.touched_col j i hij, AdvState.rowPtr]
      · simp [rPtr, hj])
    (fun i j hij => by
      rcases eq_or_ne j jstar with rfl | hj
      · simp [cPtr, cJ, hij]
      · simp [cPtr, hj]), ?_⟩
  rw [pointerFn_eq_true_iff]
  refine ⟨jstar, ⟨fun i => by
      by_cases hi : i ∈ st.touched jstar <;> simp [v, hi, AdvState.val, hjstar],
    fun i => by simpa [cPtr] using hcJ_ne i,
    fun i₁ i₂ heq => ?_,
    fun i => ?_⟩⟩
  · simp only [cellColPtr_mkGridInput, cPtr, ↓reduceIte, cJ] at heq
    by_cases h₁ : i₁ ∈ st.touched jstar <;> by_cases h₂ : i₂ ∈ st.touched jstar <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · exact h.alive_inj jstar hjstar h₁ h₂ heq
    · exact absurd (heq ▸ Finset.mem_image_of_mem (fun r => st.colPtr r jstar) h₁)
        (Finset.mem_sdiff.1 (e ⟨i₂, _⟩).property).2
    · exact absurd (heq.symm ▸ Finset.mem_image_of_mem (fun r => st.colPtr r jstar) h₂)
        (Finset.mem_sdiff.1 (e ⟨i₁, _⟩).property).2
    · exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · simp only [cellRowPtr_mkGridInput, cellColPtr_mkGridInput, cellVal_mkGridInput,
      cPtr, rPtr, ↓reduceIte]
    by_cases hc : cJ i ∈ st.elim
    · simp [zRow, hc, v, AdvState.val, h.elim_zero _ hc]
    · have hnot : (hfree (cJ i) hc (hcJ_ne i)).choose ∉ st.touched (cJ i) :=
        (hfree (cJ i) hc (hcJ_ne i)).choose_spec
      simp [zRow, hc, hcJ_ne i, v, hnot]

/-- Whenever `totalTouched st < m * (m + 3) / 2`, there is a consistent completion where
`pointerFn m` is `false`. -/
private theorem AdvValid.exists_false_completion {st : AdvState m} (h : AdvValid st)
    (hlt : st.totalTouched < m * (m + 3) / 2) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = false := by
  classical
  let v (i : Fin m) (j : Fin (m + 1)) : Bool := if i ∈ st.touched j then st.val i j else false
  refine ⟨mkGridInput v st.rowPtr st.colPtr, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl), (pointerFn_eq_false_iff _).2 fun j hj => ?_⟩
  by_cases hje : j ∈ st.elim
  · have htrue := hj.all_true (st.zeroRow j)
    simp [v, h.elim_zero j hje, AdvState.val, hje] at htrue
  · have hltm : (st.touched j).card < m := by
      have hle := h.card_touched_alive_le hje
      by_contra hge
      have heq_m : (st.touched j).card = m :=
        le_antisymm (by simpa using Finset.card_le_univ (st.touched j)) (by omega)
      have helim_m : st.elim.card = m := by have := h.elim_card; omega
      have htot : (st.touched j).card + ∑ c ∈ st.elim, (st.touched c).card ≤ st.totalTouched := by
        rw [← Finset.sum_insert (f := fun c => (st.touched c).card) hje]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hsum := h.elim_sum
      rw [helim_m] at hsum
      have harith : m * (m + 3) / 2 = m + m * (m + 1) / 2 := by
        rw [show m * (m + 3) = 2 * m + m * (m + 1) by ring, Nat.mul_add_div (by omega)]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (st.touched j).card < (Finset.univ : Finset (Fin m)).card by simpa using hltm)
    have htrue := hj.all_true i
    simp [v, hi] at htrue

/-- Updating column `a`'s touched set by inserting an untouched row `i` increments `totalTouched`
by `1`. -/
private theorem sum_card_update_insert {touched : Fin (m + 1) → Finset (Fin m)}
    {a : Fin (m + 1)} {i : Fin m} (hi : i ∉ touched a) :
    ∑ c : Fin (m + 1), (Function.update touched a (insert i (touched a)) c).card =
      (∑ c : Fin (m + 1), (touched c).card) + 1 := by
  classical
  have hsplit (f : Fin (m + 1) → ℕ) :
      ∑ c : Fin (m + 1), f c = f a + ∑ c ∈ Finset.univ.erase a, f c :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  rw [hsplit, hsplit]
  have hrest : ∑ c ∈ Finset.univ.erase a,
      (Function.update touched a (insert i (touched a)) c).card =
      ∑ c ∈ Finset.univ.erase a, (touched c).card :=
    Finset.sum_congr rfl fun c hc => by simp [Function.update_of_ne (Finset.mem_erase.1 hc).1]
  rw [hrest, Function.update_self, Finset.card_insert_of_notMem hi]
  omega

/-- Shared validity and backward-agreement wrapper for an adversary step touching `(i, a)`. -/
private theorem AdvValid.step_of_update {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a)
    (elim' : Finset (Fin (m + 1))) (zeroRow' : Fin (m + 1) → Fin m) (target : Fin (m + 1))
    (hsub : st.elim ⊆ elim') (htarget : target ∈ elim') (hcard : elim'.card ≤ m)
    (hzero_eq : ∀ c ∈ st.elim, zeroRow' c = st.zeroRow c)
    (hval_eq : ∀ r c, r ∈ st.touched c →
      decide (c ∈ elim' ∧ r = zeroRow' c) = decide (c ∈ st.elim ∧ r = st.zeroRow c))
    (helim_zero : ∀ c ∈ elim',
      zeroRow' c ∈ Function.update st.touched a (insert i (st.touched a)) c)
    (halive_a : a ∉ elim' →
      Set.InjOn (fun r => if r = i then target else st.colPtr r a)
        ((insert i (st.touched a) : Finset (Fin m)) : Set (Fin m)))
    (hsum : elim'.card * (elim'.card + 1) / 2 ≤
      ∑ c ∈ elim', (Function.update st.touched a (insert i (st.touched a)) c).card) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  let st' : AdvState m :=
    { elim := elim'
      zeroRow := zeroRow'
      touched := Function.update st.touched a (insert i (st.touched a))
      colPtr := fun r c => if r = i ∧ c = a then target else st.colPtr r c }
  refine ⟨st', ⟨hcard, helim_zero, ?_, ?_, hsum⟩, sum_card_update_insert hi, by simp [st'], ?_⟩
  · intro c r hr
    by_cases hca : c = a
    · subst hca
      simp only [st', Function.update_self, Finset.mem_insert] at hr ⊢
      rcases hr with rfl | hr
      · simp [htarget]
      · have hne : r ≠ i := fun heq => hi (heq ▸ hr)
        simp [hne, hsub (h.touched_col c r hr)]
    · simp only [st', Function.update_of_ne hca] at hr ⊢
      simp [hca, hsub (h.touched_col c r hr)]
  · intro b hb r₁ hr₁ r₂ hr₂ heq
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, and_true] at hr₁ hr₂ heq
      exact halive_a hb hr₁ hr₂ heq
    · simp only [st', Function.update_of_ne hba, hba, and_false, ↓reduceIte] at hr₁ hr₂ heq
      exact h.alive_inj b (fun hm => hb (hsub hm)) hr₁ hr₂ heq
  · intro x hx r c hrc off
    have hmem' : r ∈ st'.touched c := by
      by_cases hca : c = a
      · subst hca; simp [st', hrc]
      · simp [st', Function.update_of_ne hca, hrc]
    have hne : ¬ (r = i ∧ c = a) := fun ⟨hr, hc⟩ => hi (hr ▸ hc ▸ hrc)
    have hcol : st'.colPtr r c = st.colPtr r c := by simp [st', hne]
    have hrow : st'.rowPtr r c = st.rowPtr r c := by
      simp only [AdvState.rowPtr, hcol]
      exact hzero_eq _ (h.touched_col c r hrc)
    have hval : st'.val r c = st.val r c := by simp [AdvState.val, st', hval_eq r c hrc]
    simpa only [hval, hrow, hcol] using hx r c hmem' off

/-- One adversary step on an untouched cell `(i, a)`: advances to a valid state `st'` with
`st'.totalTouched = st.totalTouched + 1` and backward agreement. -/
private theorem AdvValid.step_untouched {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  by_cases ha : a ∈ st.elim
  · exact h.step_of_update hi st.elim st.zeroRow a subset_rfl ha h.elim_card (fun _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun c hc => by
        rcases eq_or_ne c a with rfl | hca
        · simp [h.elim_zero c hc]
        · simp [hca, h.elim_zero c hc])
      (fun hna => absurd ha hna)
      (h.elim_sum.trans (Finset.sum_le_sum fun c _ => by
        rcases eq_or_ne c a with rfl | hca
        · simp [Finset.card_insert_of_notMem hi]
        · simp [hca]))
  · by_cases hlt : (st.touched a).card < st.elim.card
    · obtain ⟨cstar, hcstar_elim, hcstar_fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_image_le.trans_lt hlt :
          ((st.touched a).image fun r => st.colPtr r a).card < st.elim.card)
      refine h.step_of_update hi st.elim st.zeroRow cstar subset_rfl hcstar_elim h.elim_card
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun c hc => by simp [show c ≠ a from fun e => ha (e ▸ hc), h.elim_zero c hc])
        (fun _ => ?_)
        (h.elim_sum.trans (le_of_eq (Finset.sum_congr rfl fun c hc => by
          simp [show c ≠ a from fun e => ha (e ▸ hc)])))
      rw [Finset.coe_insert, Set.injOn_insert (Finset.mem_coe.not.2 hi)]
      refine ⟨(h.alive_inj a ha).congr fun r hr => by
          simp [show r ≠ i from fun e => hi (e ▸ hr)],
        fun himg => ?_⟩
      obtain ⟨r, hr, hr_eq⟩ := himg
      have hne : r ≠ i := fun e => hi (e ▸ hr)
      simp only [hne, ↓reduceIte] at hr_eq
      exact hcstar_fresh (hr_eq ▸ Finset.mem_image_of_mem (fun r => st.colPtr r a) hr)
    · have heq_len : (st.touched a).card = st.elim.card :=
        le_antisymm (h.card_touched_alive_le ha) (Nat.not_lt.1 hlt)
      have hlt_m : st.elim.card < m := by
        have := Finset.card_lt_card
          (Finset.ssubset_univ_iff.2 fun (hu : st.touched a = Finset.univ) =>
            hi (hu ▸ Finset.mem_univ i))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      refine h.step_of_update hi (insert a st.elim) (Function.update st.zeroRow a i) a
        (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
        (by rw [Finset.card_insert_of_notMem ha]; omega)
        (fun c hc => Function.update_of_ne (show c ≠ a from fun e => ha (e ▸ hc)) _ _)
        (fun r c hrc => by
          rcases eq_or_ne c a with rfl | hca
          · simp [ha, show r ≠ i from fun e => hi (e ▸ hrc)]
          · simp [hca])
        (fun c hc => by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · simp
          · simp [show c ≠ a from fun e => ha (e ▸ hc), h.elim_zero c hc])
        (fun hna => absurd (Finset.mem_insert_self _ _) hna) ?_
      have hrest : ∑ c ∈ st.elim,
          (Function.update st.touched a (insert i (st.touched a)) c).card =
          ∑ c ∈ st.elim, (st.touched c).card :=
        Finset.sum_congr rfl fun c hc => by simp [show c ≠ a from fun e => ha (e ▸ hc)]
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Function.update_self,
        Finset.card_insert_of_notMem hi, heq_len, hrest]
      have hsum := h.elim_sum
      set k := st.elim.card
      have htri : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
        rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) by ring,
          Nat.mul_add_div (by omega)]
      omega

/-- Core induction: any subtree computing `pointerFn m` on all inputs agreeing with a valid
adversary state `st` satisfies `m * (m + 3) / 2 ≤ t.depth + st.totalTouched`. -/
private theorem adv_depth_add_touched (hm : 1 ≤ m) :
    ∀ (t : DecisionTree (Fin (pointerBits m)) Bool) (st : AdvState m),
      AdvValid st →
      (∀ x, st.Agrees x → t.eval x = pointerFn m x) →
      m * (m + 3) / 2 ≤ t.depth + st.totalTouched
  | .leaf _, st, hvalid, heval => by
    by_contra hlt
    simp only [depth, zero_add, not_le] at hlt
    obtain ⟨xT, hAT, hT⟩ := hvalid.exists_true_completion hm
    obtain ⟨xF, hAF, hF⟩ := hvalid.exists_false_completion hlt
    exact Bool.noConfusion (((heval xT hAT).trans hT).symm.trans ((heval xF hAF).trans hF))
  | .node idx t₀ t₁, st, hvalid, heval => by
    rcases hdec : (pointerIndexEquiv m).symm idx with ⟨⟨i, a⟩, off⟩
    have hidx : idx = pointerIndexEquiv m ((i, a), off) := by rw [← hdec, Equiv.apply_symm_apply]
    obtain ⟨st', hvalid', htot', hmem', hagree⟩ : ∃ st' : AdvState m, AdvValid st' ∧
        st'.totalTouched ≤ st.totalTouched + 1 ∧ i ∈ st'.touched a ∧
        (∀ x, st'.Agrees x → st.Agrees x) := by
      by_cases hmem : i ∈ st.touched a
      · exact ⟨st, hvalid, Nat.le_succ _, hmem, fun _ hx => hx⟩
      · obtain ⟨st', hv, ht, hm', ha⟩ := hvalid.step_untouched hmem
        exact ⟨st', hv, ht.le, hm', ha⟩
    let bit := encodeCell (st'.val i a) (st'.rowPtr i a) (st'.colPtr i a) off
    have hval (b : Bool) (hbit : bit = b) (x) (hx : st'.Agrees x) :
        (cond b t₁ t₀).eval x = pointerFn m x := by
      have hxi : x idx = b := by rw [hidx, ← hbit]; exact hx i a hmem' off
      cases b <;> simpa [eval, hxi] using heval x (hagree x hx)
    have ih : m * (m + 3) / 2 ≤ (cond bit t₁ t₀).depth + st'.totalTouched := by
      cases hbit : bit
      · exact adv_depth_add_touched hm t₀ st' hvalid' (hval false hbit)
      · exact adv_depth_add_touched hm t₁ st' hvalid' (hval true hbit)
    have hdepth : (cond bit t₁ t₀).depth + 1 ≤ (DecisionTree.node idx t₀ t₁).depth := by
      cases bit <;> simp [depth]
    omega

/-- Any deterministic decision tree computing `pointerFn m` has depth at least
`m * (m + 3) / 2`. -/
theorem le_complexity_depth_pointerFn {m : ℕ}
    (t : DecisionTree (Fin (pointerBits m)) Bool) (ht : ∀ x, t.eval x = pointerFn m x) :
    m * (m + 3) / 2 ≤ t.depth := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let st₀ : AdvState m :=
    { elim := ∅
      zeroRow := fun _ => ⟨0, hm⟩
      touched := fun _ => ∅
      colPtr := fun _ _ => 0 }
  have hvalid₀ : AdvValid st₀ :=
    ⟨by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀]⟩
  have h := adv_depth_add_touched hm t st₀ hvalid₀ (fun x _ => ht x)
  have htot₀ : st₀.totalTouched = 0 := by simp [AdvState.totalTouched, st₀]
  omega

end DeterministicLowerBound

end Cslib.QueryComplexity
