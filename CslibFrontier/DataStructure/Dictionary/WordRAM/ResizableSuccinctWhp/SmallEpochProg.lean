/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.FeistelQuotient
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Pool Refinement and Unified Small-Regime Epoch (`SmallEpochProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]). It does
not yet expose the top-level dual-epoch dictionary state or large-epoch hash-table operations;
downstream `LargeBlockPoolProg`, `LargeFallbackBase`, `LargeEpoch`, and `DualEpoch` migration
modules under `#3167` and `#5356` consume `PoolItemsRefines` and `SmallEpochLayout` directly.

1. **Bijective quotient-value pool refinement (`PoolItemsRefines`):**
   A shared invariant coupling a dense `[0, nSide)` array of `(ownerFn, pairFn)` entries under
   one-round Feistel quotienting (`feistelBucket` / `keyQuotient` / `feistelReconstruct`) to an
   abstract dictionary `s_abs : Fin U → Option (Fin V)`. Both the small regime (`bBits = 0`) and
   upcoming large/fallback pools instantiate this structure.
2. **Unified small-regime epoch (`SmallEpochLayout`, `N = 0`) over `SlotIoLayout`:**
   Backs small epochs across all three `SlotIoLayout` modes (direct, split-pair, and shared
   two-sided `PageUnpermState` arenas) behind a 15-word `word_enc_structure` layout, certifying
   `smallEpochInitProg`, `smallEpochQueryProg`, `smallEpochInsertProg`, `smallEpochDeleteProg`,
   and `smallEpochPopAnyProg` with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`,
   and `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PoolItemsRefines`: bijective
  quotient-value pool invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochLayout`,
  `encSmallEpochLayout`, `SmallEpochLayout.ownedSet`, `SmallEpochLayout.inFrontier`,
  `SmallEpochLayout.Valid`, `SmallEpochLayout.StateInv`: 15-word small-epoch layout and
  invariants.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.smallEpochInitProg`,
  `smallEpochQueryProg`, `smallEpochInsertProg`, `smallEpochDeleteProg`,
  `smallEpochPopAnyProg`: width-oblivious Word-RAM small-epoch operations.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PoolItemsRefines.empty`,
  `congr`, `comp_perm`, `comp_involution`, `apply_swap`, `slot_key_val`, `slot_val_lt`,
  `lookup_eq_some`, `lookup_eq_none`, `update_at`, `append_new`, `pop_last`, `card_eq`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochLayout.congr_of_outside`,
  `SmallEpochLayout.inFrontier.mem_owned_lt`, `SmallEpochLayout.StateInv.nSide_le_nCap`,
  `SmallEpochLayout.StateInv.mono_slack`, `SmallEpochLayout.StateInv.nSide_eq_card`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_smallEpochInit`,
  `rwConfined_smallEpochInitProg`, `smallEpochInitProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_smallEpochQuery`,
  `rwConfined_smallEpochQueryProg`, `smallEpochQueryProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_smallEpochInsert`,
  `rwConfined_smallEpochInsertProg`, `smallEpochInsertProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_smallEpochDelete`,
  `rwConfined_smallEpochDeleteProg`, `smallEpochDeleteProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_smallEpochPopAny`,
  `rwConfined_smallEpochPopAnyProg`, `smallEpochPopAnyProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Shared Bijective Quotient-Value Pool Refinement (`PoolItemsRefines`) -/

/-- Bijective refinement between `[0, nSide)` `(ownerFn p, pairFn p)` entries under `bBits`-bit
Feistel quotienting (`hBkt`) and an abstract dictionary `s_abs : Fin U → Option (Fin V)`. -/
structure PoolItemsRefines (U V bBits : ℕ) (hBkt : ℕ → ℕ) (nSide : ℕ)
    (ownerFn : ℕ → ℕ) (pairFn : ℕ → ℕ × ℕ) (s_abs : Fin U → Option (Fin V)) : Prop where
  /-- Every slot `p < nSide` holds a `< V` value and a valid key `< U`. -/
  slot_valid : ∀ p < nSide,
    (pairFn p).2 < V ∧
    ∃ u : Fin U,
      feistelBucket bBits hBkt u.val = ownerFn p ∧
      keyQuotient bBits u.val = (pairFn p).1
  /-- Distinct slots `p₁, p₂ < nSide` hold distinct `(bucket, quotient)` pairs. -/
  slot_inj : ∀ p₁ < nSide, ∀ p₂ < nSide,
    ownerFn p₁ = ownerFn p₂ → (pairFn p₁).1 = (pairFn p₂).1 → p₁ = p₂
  /-- Exact key-value correspondence with `s_abs`. -/
  models : ∀ (u : Fin U) (v : Fin V),
    s_abs u = some v ↔
      ∃ p < nSide,
        ownerFn p = feistelBucket bBits hBkt u.val ∧
        (pairFn p).1 = keyQuotient bBits u.val ∧
        (pairFn p).2 = v.val

namespace PoolItemsRefines

/-- The empty `nSide = 0` pool refines `fun _ => none`. -/
theorem empty (U V bBits : ℕ) (hBkt : ℕ → ℕ) (ownerFn : ℕ → ℕ) (pairFn : ℕ → ℕ × ℕ) :
    PoolItemsRefines U V bBits hBkt 0 ownerFn pairFn (fun _ => none) where
  slot_valid _ hp := absurd hp (Nat.not_lt_zero _)
  slot_inj _ hp := absurd hp (Nat.not_lt_zero _)
  models _ _ := ⟨by rintro ⟨⟩, fun ⟨_, hp, _⟩ => absurd hp (Nat.not_lt_zero _)⟩

/-- Extensionality of `PoolItemsRefines` on `[0, nSide)`. -/
theorem congr {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow₁ ow₂ : ℕ → ℕ} {pr₁ pr₂ : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow₁ pr₁ s_abs)
    (how : ∀ p < nSide, ow₂ p = ow₁ p) (hpr : ∀ p < nSide, pr₂ p = pr₁ p) :
    PoolItemsRefines U V bBits hBkt nSide ow₂ pr₂ s_abs where
  slot_valid p hp := by
    rw [how p hp, hpr p hp]
    exact h.slot_valid p hp
  slot_inj p₁ hp₁ p₂ hp₂ he1 he2 := by
    rw [how p₁ hp₁, how p₂ hp₂] at he1
    rw [hpr p₁ hp₁, hpr p₂ hp₂] at he2
    exact h.slot_inj p₁ hp₁ p₂ hp₂ he1 he2
  models u v := by
    rw [h.models u v]
    exact ⟨fun ⟨p, hp, h1, h2, h3⟩ =>
        ⟨p, hp, (how p hp).trans h1, (hpr p hp).symm ▸ h2, (hpr p hp).symm ▸ h3⟩,
      fun ⟨p, hp, h1, h2, h3⟩ =>
        ⟨p, hp, (how p hp).symm.trans h1, (hpr p hp) ▸ h2, (hpr p hp) ▸ h3⟩⟩

/-- Transport `PoolItemsRefines` along an injective self-map `σ` on `[0, nSide)`. -/
theorem comp_perm {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    (σ : ℕ → ℕ) (hlt : ∀ p < nSide, σ p < nSide)
    (hinj : ∀ p₁ < nSide, ∀ p₂ < nSide, σ p₁ = σ p₂ → p₁ = p₂)
    (how : ∀ p < nSide, ow' p = ow (σ p))
    (hpr : ∀ p < nSide, pr' p = pr (σ p)) :
    PoolItemsRefines U V bBits hBkt nSide ow' pr' s_abs where
  slot_valid p hp := how p hp ▸ hpr p hp ▸ h.slot_valid (σ p) (hlt p hp)
  slot_inj p₁ hp₁ p₂ hp₂ he1 he2 :=
    hinj p₁ hp₁ p₂ hp₂ (h.slot_inj (σ p₁) (hlt p₁ hp₁) (σ p₂) (hlt p₂ hp₂)
      ((how p₁ hp₁).symm.trans (he1.trans (how p₂ hp₂)))
      (congrArg Prod.fst (hpr p₁ hp₁) ▸ congrArg Prod.fst (hpr p₂ hp₂) ▸ he2))
  models u v := (h.models u v).trans
    ⟨fun ⟨q, hq, h1, h2, h3⟩ => by
      have hsurj : (Finset.range nSide).image σ = Finset.range nSide :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun p hp => Finset.mem_range.mpr
            (hlt p (Finset.mem_range.mp hp)))
          (by rw [Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ heq =>
            hinj p₁ (Finset.mem_range.mp (Finset.mem_coe.mp h₁))
              p₂ (Finset.mem_range.mp (Finset.mem_coe.mp h₂)) heq])
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (hsurj ▸ Finset.mem_range.mpr hq)
      have hp' := Finset.mem_range.mp hp
      exact ⟨p, hp', by rwa [how p hp', hpeq], by rwa [hpr p hp', hpeq],
        by rwa [hpr p hp', hpeq]⟩,
    fun ⟨p, hp, h1, h2, h3⟩ =>
      ⟨σ p, hlt p hp, (how p hp) ▸ h1, (hpr p hp) ▸ h2, (hpr p hp) ▸ h3⟩⟩

/-- Reindexing `ownerFn` and `pairFn` by an involution `σ` on `[0, nSide)` preserves
`PoolItemsRefines`. -/
theorem comp_involution {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    (σ : ℕ → ℕ) (hinv : ∀ p < nSide, σ (σ p) = p) (hlt : ∀ p < nSide, σ p < nSide)
    (how : ∀ p < nSide, ow' p = ow (σ p))
    (hpr : ∀ p < nSide, pr' p = pr (σ p)) :
    PoolItemsRefines U V bBits hBkt nSide ow' pr' s_abs :=
  h.comp_perm σ hlt
    (fun p₁ hp₁ p₂ hp₂ heq => (hinv p₁ hp₁).symm.trans ((congrArg σ heq).trans (hinv p₂ hp₂)))
    how hpr

/-- Simultaneous `PhysSwap` on `ownerFn` and `pairFn` at `p₁, p₂ < nSide` preserves
`PoolItemsRefines`. -/
theorem apply_swap {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    {sw : PhysSwap} (hp₁ : sw.p₁ < nSide) (hp₂ : sw.p₂ < nSide) :
    PoolItemsRefines U V bBits hBkt nSide (sw.apply ow) (sw.apply pr) s_abs :=
  h.comp_involution (Equiv.swap sw.p₁ sw.p₂)
    (fun p _ => Equiv.swap_apply_self ..)
    (fun p hp => by
      dsimp only [Equiv.swap_apply_def]
      split_ifs <;> assumption)
    (fun p _ => sw.apply_eq_swap ow p) (fun p _ => sw.apply_eq_swap pr p)

/-- Reconstruct the unique live key-value pair `(u, v)` at `p < nSide`. -/
theorem slot_key_val {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs) {p : ℕ} (hp : p < nSide) :
    let u_val := feistelReconstruct bBits hBkt (ow p) (pr p).1
    ∃ (hu : u_val < U) (hv : (pr p).2 < V),
      feistelBucket bBits hBkt u_val = ow p ∧
      keyQuotient bBits u_val = (pr p).1 ∧
      s_abs ⟨u_val, hu⟩ = some ⟨(pr p).2, hv⟩ := by
  dsimp only
  obtain ⟨hv, ⟨u, hfb, hkq⟩⟩ := h.slot_valid p hp
  have hrec : feistelReconstruct bBits hBkt (ow p) (pr p).1 = u.val := by
    rw [← hfb, ← hkq, feistelReconstruct_feistelBucket]
  refine ⟨hrec ▸ u.isLt, hv, hrec ▸ hfb, hrec ▸ hkq, ?_⟩
  refine (h.models ⟨feistelReconstruct bBits hBkt (ow p) (pr p).1, hrec ▸ u.isLt⟩
    ⟨(pr p).2, hv⟩).mpr ⟨p, hp, ?_, ?_, rfl⟩
  · dsimp only
    rw [hrec]
    exact hfb.symm
  · dsimp only
    rw [hrec]
    exact hkq.symm

/-- Every live slot `p < nSide` holds a value `< V`. -/
theorem slot_val_lt {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs) {p : ℕ} (hp : p < nSide) :
    (pr p).2 < V :=
  (h.slot_valid p hp).1

/-- Lookup hit characterization from `PoolItemsRefines`. -/
theorem lookup_eq_some {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    {u : Fin U} {p : ℕ} (hp : p < nSide)
    (hfb : ow p = feistelBucket bBits hBkt u.val)
    (hkq : (pr p).1 = keyQuotient bBits u.val) :
    s_abs u = some ⟨(pr p).2, h.slot_val_lt hp⟩ :=
  (h.models u ⟨(pr p).2, h.slot_val_lt hp⟩).mpr ⟨p, hp, hfb, hkq, rfl⟩

/-- Lookup miss characterization from `PoolItemsRefines`. -/
theorem lookup_eq_none {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs) {u : Fin U}
    (hmiss : ∀ p < nSide, ¬(ow p = feistelBucket bBits hBkt u.val ∧
      (pr p).1 = keyQuotient bBits u.val)) :
    s_abs u = none := by
  cases hs : s_abs u with
  | none => rfl
  | some v =>
    obtain ⟨p, hp, h1, h2, _⟩ := (h.models u v).mp hs
    exact absurd ⟨h1, h2⟩ (hmiss p hp)

/-- Overwriting `(pr p)` with `(keyQuotient u, v.val)` at matching `p < nSide` refines
`Function.update s_abs u (some v)`. -/
theorem update_at {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    {u : Fin U} (v : Fin V) {p : ℕ} (hp : p < nSide)
    (hfb : ow p = feistelBucket bBits hBkt u.val)
    (hkq : (pr p).1 = keyQuotient bBits u.val)
    (hpr_self : pr' p = (keyQuotient bBits u.val, v.val))
    (hpr_ne : ∀ q < nSide, q ≠ p → pr' q = pr q) :
    PoolItemsRefines U V bBits hBkt nSide ow pr' (Function.update s_abs u (some v)) where
  slot_valid q hq := by
    by_cases hqp : q = p
    · subst hqp
      rw [hpr_self]
      exact ⟨v.isLt, ⟨u, hfb.symm, rfl⟩⟩
    · rw [hpr_ne q hq hqp]
      exact h.slot_valid q hq
  slot_inj q₁ hq₁ q₂ hq₂ he1 he2 := by
    have hfst : ∀ q < nSide, (pr' q).1 = (pr q).1 := fun q hq => by
      by_cases hqp : q = p
      · subst hqp
        rw [hpr_self, hkq]
      · rw [hpr_ne q hq hqp]
    rw [hfst q₁ hq₁, hfst q₂ hq₂] at he2
    exact h.slot_inj q₁ hq₁ q₂ hq₂ he1 he2
  models u' v' := by
    by_cases hu : u' = u
    · subst hu
      rw [Function.update_self, Option.some.injEq]
      refine ⟨fun hev => ⟨p, hp, hfb, by rw [hpr_self], by rw [hpr_self, hev]⟩, ?_⟩
      rintro ⟨q, hq, h1, h2, h3⟩
      have hfst : (pr' q).1 = (pr q).1 := by
        by_cases he : q = p
        · subst he
          rw [hpr_self, hkq]
        · rw [hpr_ne q hq he]
      have hqp : q = p :=
        h.slot_inj q hq p hp (h1.trans hfb.symm) (by rw [← hfst, h2, hkq])
      subst hqp
      rw [hpr_self] at h3
      exact Fin.ext h3
    · rw [Function.update_of_ne hu, h.models u' v']
      have hne_p : ∀ q < nSide, ow q = feistelBucket bBits hBkt u'.val →
          (pr q).1 = keyQuotient bBits u'.val → q ≠ p := by
        intro q _ h1 h2 rfl
        exact hu (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
          (h1.symm.trans hfb) (h2.symm.trans hkq)))
      refine ⟨fun ⟨q, hq, h1, h2, h3⟩ => ?_, fun ⟨q, hq, h1, h2, h3⟩ => ?_⟩
      · have hqp := hne_p q hq h1 h2
        rw [← hpr_ne q hq hqp] at h2 h3
        exact ⟨q, hq, h1, h2, h3⟩
      · have hqp : q ≠ p := by
          rintro rfl
          rw [hpr_self] at h2
          exact hu (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
            (h1.symm.trans hfb) h2.symm))
        rw [hpr_ne q hq hqp] at h2 h3
        exact ⟨q, hq, h1, h2, h3⟩

/-- Appending an absent key `(u, v)` at `nSide` refines `Function.update s_abs u (some v)`. -/
theorem append_new {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    {u : Fin U} (v : Fin V) (habs : s_abs u = none)
    (how_new : ow' nSide = feistelBucket bBits hBkt u.val)
    (hpr_new : pr' nSide = (keyQuotient bBits u.val, v.val))
    (how_old : ∀ p < nSide, ow' p = ow p)
    (hpr_old : ∀ p < nSide, pr' p = pr p) :
    PoolItemsRefines U V bBits hBkt (nSide + 1) ow' pr' (Function.update s_abs u (some v)) := by
  have hno : ∀ p < nSide, ¬(ow p = feistelBucket bBits hBkt u.val ∧
      (pr p).1 = keyQuotient bBits u.val) := fun p hp ⟨h1, h2⟩ => by
    have hs := h.lookup_eq_some hp h1 h2
    rw [habs] at hs
    cases hs
  refine
    { slot_valid := fun p hp => by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
        · rw [how_new, hpr_new]
          exact ⟨v.isLt, ⟨u, rfl, rfl⟩⟩
        · rw [how_old p hlt, hpr_old p hlt]
          exact h.slot_valid p hlt
      slot_inj := fun p₁ hp₁ p₂ hp₂ he1 he2 => by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp₁) with rfl | hlt₁ <;>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp₂) with rfl | hlt₂
        · rfl
        · rw [how_new, how_old p₂ hlt₂] at he1
          rw [hpr_new, hpr_old p₂ hlt₂] at he2
          exact absurd ⟨he1.symm, he2.symm⟩ (hno p₂ hlt₂)
        · rw [how_old p₁ hlt₁, how_new] at he1
          rw [hpr_old p₁ hlt₁, hpr_new] at he2
          exact absurd ⟨he1, he2⟩ (hno p₁ hlt₁)
        · rw [how_old p₁ hlt₁, how_old p₂ hlt₂] at he1
          rw [hpr_old p₁ hlt₁, hpr_old p₂ hlt₂] at he2
          exact h.slot_inj p₁ hlt₁ p₂ hlt₂ he1 he2
      models := fun u' v' => by
        by_cases hu : u' = u
        · subst hu
          rw [Function.update_self, Option.some.injEq]
          refine ⟨fun hev => ⟨nSide, Nat.lt_succ_self _, how_new, by rw [hpr_new],
            by rw [hpr_new, hev]⟩, ?_⟩
          rintro ⟨p, hp, h1, h2, h3⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
          · rw [hpr_new] at h3
            exact Fin.ext h3
          · rw [how_old p hlt] at h1
            rw [hpr_old p hlt] at h2
            exact absurd ⟨h1, h2⟩ (hno p hlt)
        · rw [Function.update_of_ne hu, h.models u' v']
          refine ⟨fun ⟨p, hp, h1, h2, h3⟩ =>
              ⟨p, Nat.lt_succ_of_lt hp, (how_old p hp).symm ▸ h1,
                (hpr_old p hp).symm ▸ h2, (hpr_old p hp).symm ▸ h3⟩, ?_⟩
          rintro ⟨p, hp, h1, h2, h3⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
          · rw [how_new] at h1
            rw [hpr_new] at h2
            exact absurd (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq h1.symm h2.symm)) hu
          · rw [how_old p hlt] at h1
            rw [hpr_old p hlt] at h2 h3
            exact ⟨p, hlt, h1, h2, h3⟩ }

/-- Popping slot `nSide - 1` (`0 < nSide`) refines `Function.update s_abs u_top none`. -/
theorem pop_last {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs) (hpos : 0 < nSide)
    {u_top : Fin U}
    (hfb : ow (nSide - 1) = feistelBucket bBits hBkt u_top.val)
    (hkq : (pr (nSide - 1)).1 = keyQuotient bBits u_top.val)
    (how_old : ∀ p < nSide - 1, ow' p = ow p)
    (hpr_old : ∀ p < nSide - 1, pr' p = pr p) :
    PoolItemsRefines U V bBits hBkt (nSide - 1) ow' pr' (Function.update s_abs u_top none) where
  slot_valid p hp := by
    rw [how_old p hp, hpr_old p hp]
    exact h.slot_valid p (hp.trans_le (Nat.sub_le _ 1))
  slot_inj p₁ hp₁ p₂ hp₂ he1 he2 := by
    rw [how_old p₁ hp₁, how_old p₂ hp₂] at he1
    rw [hpr_old p₁ hp₁, hpr_old p₂ hp₂] at he2
    exact h.slot_inj p₁ (hp₁.trans_le (Nat.sub_le _ 1)) p₂ (hp₂.trans_le (Nat.sub_le _ 1)) he1 he2
  models u' v' := by
    have hlast_lt : nSide - 1 < nSide := Nat.sub_lt hpos Nat.one_pos
    by_cases hu : u' = u_top
    · subst hu
      rw [Function.update_self]
      refine ⟨by rintro ⟨⟩, fun ⟨p, hp, h1, h2, _⟩ => ?_⟩
      rw [how_old p hp] at h1
      rw [hpr_old p hp] at h2
      have heq := h.slot_inj p (hp.trans_le (Nat.sub_le _ 1)) (nSide - 1) hlast_lt
        (h1.trans hfb.symm) (h2.trans hkq.symm)
      omega
    · rw [Function.update_of_ne hu, h.models u' v']
      refine ⟨fun ⟨p, hp, h1, h2, h3⟩ => ?_, fun ⟨p, hp, h1, h2, h3⟩ => ?_⟩
      · have hne : p ≠ nSide - 1 := by
          rintro rfl
          exact hu (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
            (h1.symm.trans hfb) (h2.symm.trans hkq)))
        have hlt : p < nSide - 1 := by omega
        exact ⟨p, hlt, (how_old p hlt).trans h1, (hpr_old p hlt).symm ▸ h2,
          (hpr_old p hlt).symm ▸ h3⟩
      · rw [how_old p hp] at h1
        rw [hpr_old p hp] at h2 h3
        exact ⟨p, hp.trans_le (Nat.sub_le _ 1), h1, h2, h3⟩

/-- Physical slot count `nSide` equals the live domain cardinality of `s_abs`. -/
theorem card_eq {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow : ℕ → ℕ} {pr : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    [DecidablePred fun u : Fin U => s_abs u ≠ none]
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs) :
    nSide = (Finset.univ.filter fun u : Fin U => s_abs u ≠ none).card := by
  classical
  have key_of : ∀ p, p < nSide →
      { u : Fin U // feistelBucket bBits hBkt u.val = ow p ∧
        keyQuotient bBits u.val = (pr p).1 ∧ s_abs u ≠ none } := fun p hp => by
    obtain ⟨hv, hex⟩ := h.slot_valid p hp
    have hu := Classical.choose_spec hex
    refine ⟨Classical.choose hex, hu.1, hu.2, ?_⟩
    have hsome := (h.models (Classical.choose hex) ⟨(pr p).2, hv⟩).mpr
      ⟨p, hp, hu.1.symm, hu.2.symm, rfl⟩
    rw [hsome]
    exact Option.some_ne_none _
  rw [← Finset.card_range nSide]
  refine Finset.card_bij (fun p hp => (key_of p (Finset.mem_range.mp hp)).val) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (key_of p (Finset.mem_range.mp hp)).property.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hk1 := (key_of p₁ (Finset.mem_range.mp hp₁)).property
    have hk2 := (key_of p₂ (Finset.mem_range.mp hp₂)).property
    exact h.slot_inj p₁ (Finset.mem_range.mp hp₁) p₂ (Finset.mem_range.mp hp₂)
      (by rw [← hk1.1, ← hk2.1, heq]) (by rw [← hk1.2.1, ← hk2.2.1, heq])
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases hsu : s_abs u with
    | none => exact absurd hsu hu
    | some v =>
      obtain ⟨p, hp, ho, hq, _⟩ := (h.models u v).mp hsu
      refine ⟨p, Finset.mem_range.mpr hp, Fin.ext ?_⟩
      have hk := (key_of p hp).property
      rw [← feistelReconstruct_feistelBucket bBits hBkt (key_of p hp).val.val,
        ← feistelReconstruct_feistelBucket bBits hBkt u.val, hk.1, hk.2.1, ho, hq]

end PoolItemsRefines

/-! ## Section 2: `SmallEpochLayout`, Validity, and Memory-Coupled State Invariant -/

private theorem feistelBucket_zero (hBkt : ℕ → ℕ) (x : ℕ) :
    feistelBucket 0 hBkt x = 0 := by
  simp [feistelBucket, keyLow, Nat.mod_one]

private theorem keyQuotient_zero (x : ℕ) :
    keyQuotient 0 x = x := by
  simp [keyQuotient]

private theorem feistelReconstruct_zero (hBkt : ℕ → ℕ) (x : ℕ) :
    feistelReconstruct 0 hBkt 0 x = x := by
  simp [feistelReconstruct, Nat.mod_one]

/-- Named 15-word layout descriptor for a small-regime epoch (`N = 0`, `nSide ≤ io.pgL.nCap`)
backed by `SlotIoLayout` (supporting direct, split, and two-sided paged arenas). -/
structure SmallEpochLayout where
  /-- Base word address of the 2-word epoch header (`+0` holds `N = 0`, `+1` holds `nSide`). -/
  metaBase : ℕ
  /-- Underlying `[0, nSide)` pair-slot array (`qBits` and `vBits` cover `U` and `V`). -/
  io : SlotIoLayout
  deriving DecidableEq

/-- Faithful 15-word register encoding of `SmallEpochLayout`. -/
word_enc_structure encSmallEpochLayout : SmallEpochLayout where
  metaBase : wordWords, io : slotIoLayoutWords

instance : WordEncoding SmallEpochLayout := ⟨15, encSmallEpochLayout⟩

namespace SmallEpochLayout

/-- Word-address footprint modified by `SmallEpochLayout` operations. -/
@[expose] def ownedSet (L : SmallEpochLayout) : Set ℕ :=
  Set.Ico L.metaBase (L.metaBase + 2) ∪ L.io.ownedSet

/-- Frontier upper-bound predicate for `SmallEpochLayout`. -/
@[expose] def inFrontier (L : SmallEpochLayout) (fr : ℕ) : Prop :=
  L.metaBase + 2 ≤ fr ∧ L.io.inFrontier fr

/-- Static frontier and capacity validity for `SmallEpochLayout` at machine width `w`. -/
structure Valid (L : SmallEpochLayout) (w : ℕ) : Prop where
  /-- Underlying `SlotIoLayout` is valid at word width `w`. -/
  hio : L.io.Valid w
  /-- Pair capacity fits in a machine word. -/
  hnCap : L.io.pgL.nCap < 2 ^ w
  /-- Epoch header `[metaBase, metaBase + 2)` is disjoint from `L.io.ownedSet`. -/
  hdisj : Disjoint (Set.Ico L.metaBase (L.metaBase + 2)) L.io.ownedSet

private theorem Valid.hdr_not_in_io {L : SmallEpochLayout} {w addr : ℕ} (hv : L.Valid w)
    (hmem : addr = L.metaBase ∨ addr = L.metaBase + 1) : addr ∉ L.io.ownedSet :=
  Set.disjoint_left.mp hv.hdisj (by rcases hmem with rfl | rfl <;> exact ⟨by omega, by omega⟩)

/-- Every word address in `L.ownedSet` lies strictly below `fr` under `L.inFrontier fr`. -/
theorem inFrontier.mem_owned_lt {L : SmallEpochLayout} {fr a : ℕ}
    (hfr : L.inFrontier fr) (ha : a ∈ L.ownedSet) : a < fr := by
  rcases ha with ⟨_, _⟩ | hio
  · have := hfr.1
    omega
  · exact hfr.2.mem_owned_lt hio

/-- Dynamic state invariant of a small-regime epoch (`N = 0`) for key/value bounds `U, V`,
reusing `PoolItemsRefines` at `bBits = 0` and `L.io.StateInvWithSlack`. -/
@[expose] def StateInv (L : SmallEpochLayout) (U V slack : ℕ) (mem : ℕ → ℕ)
    (s_abs : Fin U → Option (Fin V)) : Prop :=
  mem L.metaBase = 0 ∧
  L.io.StateInvWithSlack mem (mem (L.metaBase + 1)) slack ∧
  PoolItemsRefines U V 0 (fun _ => 0) (mem (L.metaBase + 1)) (fun _ => 0)
    (slotIoPairAt L.io mem) s_abs

/-- Physical slot count `mem (L.metaBase + 1)` never exceeds `L.io.pgL.nCap`. -/
theorem StateInv.nSide_le_nCap {L : SmallEpochLayout} {U V slack : ℕ} {mem : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} (h : L.StateInv U V slack mem s_abs) :
    mem (L.metaBase + 1) ≤ L.io.pgL.nCap :=
  h.2.1.len_le_nCap

/-- Enlarging the `PageUnpermState` drift slack preserves `StateInv`. -/
theorem StateInv.mono_slack {L : SmallEpochLayout} {U V s₁ s₂ : ℕ} {mem : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} (h : L.StateInv U V s₁ mem s_abs) (hle : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ 24) : L.StateInv U V s₂ mem s_abs :=
  ⟨h.1, h.2.1.mono hle hs₂, h.2.2⟩

/-- Physical slot count `mem (L.metaBase + 1)` equals the live domain cardinality of `s_abs`. -/
theorem StateInv.nSide_eq_card {L : SmallEpochLayout} {U V slack : ℕ}
    {mem : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)}
    [DecidablePred fun u : Fin U => s_abs u ≠ none]
    (h : L.StateInv U V slack mem s_abs) :
    mem (L.metaBase + 1) = (Finset.univ.filter fun u : Fin U => s_abs u ≠ none).card :=
  h.2.2.card_eq

/-- Memories agreeing on `L.ownedSet` preserve `L.StateInv`. -/
theorem congr_of_outside {L : SmallEpochLayout} {U V slack : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)}
    (hw : 0 < L.io.pgL.w) (hinv : L.StateInv U V slack mem₁ s_abs)
    (hout : ∀ a ∈ L.ownedSet, mem₂ a = mem₁ a) :
    L.StateInv U V slack mem₂ s_abs := by
  have hm0 : mem₂ L.metaBase = mem₁ L.metaBase :=
    hout L.metaBase (Or.inl ⟨le_rfl, by omega⟩)
  have hm1 : mem₂ (L.metaBase + 1) = mem₁ (L.metaBase + 1) :=
    hout (L.metaBase + 1) (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨hio₂, harr₂⟩ := L.io.congr_of_outside hw hinv.2.1 (fun a ha => hout a (Or.inr ha))
  unfold StateInv
  rw [hm0, hm1]
  exact ⟨hinv.1, hio₂, hinv.2.2.congr (fun _ _ => rfl) harr₂⟩

end SmallEpochLayout

/-! ## Section 3: Shared Paged-Partner & Header-Write Frame Helpers -/

/-- Updating `mem (L.metaBase + 1) := len'` after `L.io` preserves `Memory.WellFormed`, establishes
`L.StateInv`, and preserves exact `extractPageUnperm` and paged partner state. -/
private theorem write_nSide_stateInv {L : SmallEpochLayout} {U V len' slack : ℕ}
    {t : Memory.State} {s_abs : Fin U → Option (Fin V)}
    (hwf : Memory.WellFormed L.io.pgL.w t) (hv : L.Valid L.io.pgL.w)
    (hfr : L.metaBase + 2 ≤ t.frontier)
    (hm0 : t.mem L.metaBase = 0) (hlen : len' ≤ L.io.pgL.nCap)
    (hio : L.io.StateInvWithSlack t.mem len' slack)
    (href : PoolItemsRefines U V 0 (fun _ => 0) len' (fun _ => 0)
      (slotIoPairAt L.io t.mem) s_abs) :
    let t' : Memory.State := ⟨Function.update t.mem (L.metaBase + 1) len', t.frontier⟩
    Memory.WellFormed L.io.pgL.w t' ∧ L.StateInv U V slack t'.mem s_abs ∧
    (L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL t'.mem = extractPageUnperm L.io.pgL t.mem ∧
      ∀ idx < (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner t'.mem idx = slotIoPairAt L.io.partner t.mem idx) := by
  dsimp only
  have hfit : Fits L.io.pgL.w len' := hlen.trans_lt hv.hnCap
  have hout : ∀ a ∈ L.io.ownedSet, Function.update t.mem (L.metaBase + 1) len' a = t.mem a :=
    fun a ha => Function.update_of_ne (fun heq => hv.hdr_not_in_io (Or.inr heq) (heq ▸ ha)) _ _
  have hw : 0 < L.io.pgL.w := hv.hio.hwEq ▸ hv.hio.hw
  obtain ⟨hio', harr'⟩ := L.io.congr_of_outside hw hio hout
  have hm0' : Function.update t.mem (L.metaBase + 1) len' L.metaBase = 0 :=
    (Function.update_of_ne (by omega) ..).trans hm0
  have hm1' : Function.update t.mem (L.metaBase + 1) len' (L.metaBase + 1) = len' :=
    Function.update_self ..
  refine ⟨hwf.step (o := .write (L.metaBase + 1) len') ⟨by omega, hfit⟩, ⟨hm0', ?_, ?_⟩,
    L.io.partner_congr_of_outside hw hio hout⟩
  · rw [hm1']
    exact hio'
  · rw [hm1']
    exact href.congr (fun _ _ => rfl) harr'

/-- Lift a `L.io.ownedSet`-confined `FramedTriple` to `L.ownedSet`, tracking that the 2-word
epoch header `[metaBase, metaBase + 2)` is preserved. -/
private theorem framedTriple_keepHdr {L : SmallEpochLayout} {α : Type} {s : Memory.State}
    {prog : Memory.Prog α} {cost : ℕ} {P : α → Memory.State → Prop}
    (hv : L.Valid L.io.pgL.w) (hfr : L.metaBase + 2 ≤ s.frontier)
    (ht : Memory.FramedTriple L.io.pgL.w s prog cost L.io.ownedSet P) :
    Memory.FramedTriple L.io.pgL.w s prog cost L.ownedSet fun r t =>
      P r t ∧ t.mem L.metaBase = s.mem L.metaBase ∧
      t.mem (L.metaBase + 1) = s.mem (L.metaBase + 1) :=
  (ht.weaken le_rfl fun _ _ hp hmod =>
    ⟨hp, hmod.2 L.metaBase (by omega) (hv.hdr_not_in_io (Or.inl rfl)),
      hmod.2 (L.metaBase + 1) (by omega) (hv.hdr_not_in_io (Or.inr rfl))⟩).frame_mono
    Set.subset_union_right

/-! ## Section 4: `smallEpochInitProg` -/

/-- Initialize an empty small-regime epoch (`mem metaBase := 0`, `mem (metaBase + 1) := 0`). -/
def smallEpochInitProg (L : SmallEpochLayout) : Memory.Prog Unit := do
  Memory.write L.metaBase 0
  Memory.write (L.metaBase + 1) 0

/-- Confine `smallEpochInitProg` to `L.ownedSet` (`R = ∅`, `W ⊇ [metaBase, metaBase + 2)`). -/
theorem rwConfined_smallEpochInitProg {L : SmallEpochLayout} {R W : Set ℕ} {s : Memory.State}
    (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (smallEpochInitProg L) := by
  unfold smallEpochInitProg
  exact Memory.RWConfined.write_bind (hW (Or.inl ⟨le_rfl, by omega⟩))
    (Memory.RWConfined.write (hW (Or.inl ⟨by omega, by omega⟩)))

/-- Parameter-free `RealizesBounded .exact` certificate for `smallEpochInitProg` (`¬ReadsWidth`). -/
theorem realizesBounded_smallEpochInit :
    RealizesBounded .exact smallEpochInitProg
      (WordEncoding.encode (α := SmallEpochLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize
  obtain ⟨hv, hfr⟩ := h
  have hfr_m := hfr.1
  have hfr_w := hmem.frontier_fits
  have h1 : Fits w 0 := Nat.two_pow_pos _
  wram_omega

/-- `Memory.FramedTriple` specification for `smallEpochInitProg` (`cost ≤ 2`, modifies at most
`L.ownedSet`). -/
theorem smallEpochInitProg_framedTriple {L : SmallEpochLayout} {U V slack : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.io.pgL.w s) (hv : L.Valid L.io.pgL.w)
    (hfr : L.inFrontier s.frontier) (hio0 : L.io.StateInvWithSlack s.mem 0 slack) :
    Memory.FramedTriple L.io.pgL.w s (smallEpochInitProg L) 2 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.io.pgL.w t ∧ t.frontier = s.frontier ∧
      L.StateInv U V slack t.mem (fun _ => none) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s.mem ∧
        ∀ idx < (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s.mem idx) := by
  have hfr_m := hfr.1
  have h0 : Fits L.io.pgL.w 0 := Nat.two_pow_pos _
  let tFin : Memory.State :=
    ⟨Function.update (Function.update s.mem L.metaBase 0) (L.metaBase + 1) 0, s.frontier⟩
  have hio_eq : ∀ a ∈ L.io.ownedSet, tFin.mem a = s.mem a := fun a ha => by
    dsimp only [tFin]
    rw [Function.update_of_ne (fun heq => hv.hdr_not_in_io (Or.inr heq) (heq ▸ ha)),
      Function.update_of_ne (fun heq => hv.hdr_not_in_io (Or.inl heq) (heq ▸ ha))]
  have hw : 0 < L.io.pgL.w := hv.hio.hwEq ▸ hv.hio.hw
  obtain ⟨hio', _⟩ := L.io.congr_of_outside hw hio0 hio_eq
  have hm0 : tFin.mem L.metaBase = 0 := by
    dsimp only [tFin]
    update_simp
  have hm1 : Function.update (Function.update s.mem L.metaBase 0) (L.metaBase + 1) 0
      (L.metaBase + 1) = 0 := Function.update_self ..
  have hmem_t : Function.update (Function.update s.mem L.metaBase 0) (L.metaBase + 1) 0 =
      tFin.mem := rfl
  unfold smallEpochInitProg
  refine Memory.FramedTriple.write_bind_of_mem (by omega) h0 (Or.inl ⟨le_rfl, by omega⟩) ?_
  refine Memory.FramedTriple.write (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfr_m) h0
    (Or.inl ⟨by omega, by omega⟩) ?_
  dsimp only
  refine ⟨rfl, (hwf.step (o := .write L.metaBase 0) ⟨by omega, h0⟩).step
    (o := .write (L.metaBase + 1) 0) ⟨by simp only [Memory.step]; omega, h0⟩, rfl, ⟨hm0, ?_, ?_⟩,
    L.io.partner_congr_of_outside hw hio0 hio_eq⟩
  · rw [hm1, hmem_t]
    exact hio'
  · rw [hm1, hmem_t]
    exact PoolItemsRefines.empty ..

/-! ## Section 5: Linear Scan & `smallEpochQueryProg` -/

private def smallEpochScanStepProg :
    (SmallEpochLayout × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((L, (nSide, uKey)), ((cur, found), (hitIdx, hitVal))) => do
    let _ ← Memory.read L.metaBase
    if cur < nSide then do
      let qv ← slotIoReadProg (L.io, cur)
      if found = 0 ∧ qv.1 = uKey then
        pure ((cur + 1, 1), (cur, qv.2))
      else
        pure ((cur + 1, found), (hitIdx, hitVal))
    else
      pure ((cur, found), (hitIdx, hitVal))

private theorem rwConfined_smallEpochScanStepProg {L : SmallEpochLayout} {nSide uKey : ℕ}
    {acc : (ℕ × ℕ) × (ℕ × ℕ)} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < L.io.pgL.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (smallEpochScanStepProg ((L, (nSide, uKey)), acc)) := by
  unfold smallEpochScanStepProg
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨le_rfl, by omega⟩)) ?_
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  exact Memory.RWConfined.bind_same (rwConfined_slotIoReadProg hw fun _ ha => hR (Or.inr ha))
    (Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun _ => Memory.RWConfined.pure _))

private theorem memoryCost_smallEpochScanStepProg_pos
    (x : (SmallEpochLayout × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (smallEpochScanStepProg x) s := by
  rcases x with ⟨⟨L, ⟨nSide, uKey⟩⟩, ⟨⟨cur, found⟩, ⟨hitIdx, hitVal⟩⟩⟩
  unfold smallEpochScanStepProg
  dsimp only
  rw [Realization.memoryCost_bind']
  change 1 ≤ 1 + _
  omega

private def SmallEpochScanStepPre (w : ℕ) :
    (SmallEpochLayout × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop
  | ((L, (nSide, _)), ((cur, _), (_, _))), s =>
    L.Valid w ∧ L.inFrontier s.frontier ∧ cur ≤ nSide ∧ Fits w nSide

private theorem realizesBounded_smallEpochScanStep :
    RealizesBounded .exact smallEpochScanStepProg
      (WordEncoding.encode (α := (SmallEpochLayout × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      SmallEpochScanStepPre (fun _ _ => 0) := by
  have hrr := realizesBounded_slotIoRead
  realize
  all_goals
    rcases d with ⟨⟨L, ⟨nSide, uKey⟩⟩, ⟨⟨cur, found⟩, ⟨hitIdx, hitVal⟩⟩⟩
    obtain ⟨hv, hfr, hcur, hns⟩ := h
    have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow hv.hio.hw.ne'
    have hfr_m := hfr.1
    have hfr_w := hmem.frontier_fits
    dsimp only [Fits] at *
    first | exact hv.hio | exact hfr.2 | omega

private def smallEpochScanProg : SmallEpochLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, uKey) => do
    let nSide ← Memory.read (L.metaBase + 1)
    let res ← iterate smallEpochScanStepProg (L, (nSide, uKey)) nSide ((0, 0), (0, 0))
    pure (res.1.2, res.2)

private theorem rwConfined_smallEpochScanProg {L : SmallEpochLayout} {uKey : ℕ}
    {R : Set ℕ} {s : Memory.State} (hw : 0 < L.io.pgL.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (smallEpochScanProg (L, uKey)) := by
  unfold smallEpochScanProg
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨by omega, by omega⟩)) ?_
  exact Memory.RWConfined.bind_same
    (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
      (fun _ _ _ _ _ => ⟨rwConfined_smallEpochScanStepProg hw hR, trivial⟩))
    (Memory.RWConfined.pure _)

private theorem smallEpochScanLoop_framed {L : SmallEpochLayout} {U V slack : ℕ}
    {s_abs : Fin U → Option (Fin V)} {s : Memory.State} (hv : L.Valid L.io.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInv U V slack s.mem s_abs) (u : Fin U) :
    let nSide := s.mem (L.metaBase + 1)
    iterationSafe smallEpochScanStepProg SmallEpochScanStepPre L.io.pgL.w
      (L, (nSide, u.val)) nSide ((0, 0), (0, 0)) s ∧
    Memory.FramedTriple L.io.pgL.w s
      (iterate smallEpochScanStepProg (L, (nSide, u.val)) nSide ((0, 0), (0, 0)))
      (20 * nSide) ∅ fun r t =>
      t = s ∧
      ((r.1.2 = 0 ∧ r.2 = (0, 0) ∧ ∀ i < nSide, (slotIoPairAt L.io s.mem i).1 ≠ u.val) ∨
       (r.1.2 = 1 ∧ r.2.1 < nSide ∧ slotIoPairAt L.io s.mem r.2.1 = (u.val, r.2.2))) := by
  dsimp only
  set nSide := s.mem (L.metaBase + 1)
  have hns_fit : Fits L.io.pgL.w nSide := hinv.nSide_le_nCap.trans_lt hv.hnCap
  refine (Memory.FramedTriple.iterate (w := L.io.pgL.w) (s := s) (c := 20) (S := ∅)
    (fun k r t => t = s ∧ r.1.1 = k ∧
      ((r.1.2 = 0 ∧ r.2 = (0, 0) ∧ ∀ i < k, (slotIoPairAt L.io s.mem i).1 ≠ u.val) ∨
       (r.1.2 = 1 ∧ r.2.1 < k ∧ slotIoPairAt L.io s.mem r.2.1 = (u.val, r.2.2))))
    ⟨rfl, rfl, Or.inl ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
    (fun k hk ⟨⟨cur, found⟩, ⟨hitIdx, hitVal⟩⟩ t ⟨ht_s, hcur, hacc⟩ _ => ?_)
    fun r t ⟨ht_s, _, hacc⟩ _ => ⟨ht_s, hacc⟩)
  subst ht_s
  dsimp only at hcur hacc
  subst hcur
  refine ⟨⟨hv, hfr, hk.le, hns_fit⟩, ?_⟩
  have hrd := slotIoReadProg_framedTriple hv.hio hfr.2 hinv.2.1 hk
  have hfr_m := hfr.1
  refine (Memory.FramedTriple.read_bind (c := 19) (by omega) ?_).mono (by decide : 19 + 1 ≤ 20)
    fun _ _ h => h
  rw [ite_eq_left hk]
  refine ((hrd.call_eq (c₂ := 0) (Set.empty_subset _) ?_).mono (by decide : 18 + 0 ≤ 19)
    fun _ _ h => h)
  set qv := slotIoPairAt L.io t.mem cur
  by_cases hhit : found = 0 ∧ qv.1 = u.val
  · rw [ite_eq_left hhit]
    exact Memory.FramedTriple.pure ⟨rfl, rfl, Or.inr ⟨rfl, Nat.lt_succ_self _, Prod.ext hhit.2 rfl⟩⟩
  · rw [ite_eq_right hhit]
    refine Memory.FramedTriple.pure ⟨rfl, rfl, ?_⟩
    rcases hacc with ⟨hf0, hr0, hall⟩ | ⟨hf1, hlt, hpair⟩
    · refine Or.inl ⟨hf0, hr0, fun i hi => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · exact fun heq => hhit ⟨hf0, heq⟩
      · exact hall i hlt
    · exact Or.inr ⟨hf1, Nat.lt_succ_of_lt hlt, hpair⟩

private theorem realizesBounded_smallEpochScan :
    RealizesBounded .exact smallEpochScanProg
      (WordEncoding.encode (α := SmallEpochLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsl := realizesBounded_smallEpochScanStep
  have hiter := (RealizesBounded.iterate₀
    (WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ)))
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    hsl memoryCost_smallEpochScanStepProg_pos).consequence
    (safe' := fun w (((L, (nSide, _)), ((cur, _), _)), fuel) s =>
      L.Valid w ∧ L.inFrontier s.frontier ∧ cur + fuel ≤ nSide ∧ Fits w nSide)
    (work' := fun _ _ => 0)
    (fun w (((L, (nSide, uKey)), acc), fuel) s _ _ ⟨hv, hfr, hle, hns⟩ =>
      iterationSafe_of_stepInv smallEpochScanStepProg SmallEpochScanStepPre w (L, (nSide, uKey))
        (fun rem ((cur, _), _) t => L.Valid w ∧ L.inFrontier t.frontier ∧ cur + rem ≤ nSide ∧
          Fits w nSide)
        (fun rem ⟨⟨cur, found⟩, ⟨hitIdx, hitVal⟩⟩ t ⟨hv', hfr', hsum, hns'⟩ => by
          refine ⟨⟨hv', hfr', by omega, hns'⟩, hv', ?_, ?_, hns'⟩
          · rw [(rwConfined_smallEpochScanStepProg (hv'.hio.hwEq ▸ hv'.hio.hw)
              Set.Subset.rfl).frontier_eq]
            exact hfr'
          · unfold smallEpochScanStepProg
            dsimp only
            change ((Memory.spec 0).clientResult t
              (Memory.read L.metaBase >>= fun (_ : ℕ) =>
                if cur < nSide then
                  slotIoReadProg (L.io, cur) >>= fun qv =>
                    if found = 0 ∧ qv.1 = uKey then pure ((cur + 1, 1), (cur, qv.2))
                    else pure ((cur + 1, found), (hitIdx, hitVal))
                else pure ((cur, found), (hitIdx, hitVal)))).1.1 + rem ≤ nSide
            rw [Cslib.WordRAM.Realization.clientResult_bind_read]
            split_ifs with hlt
            · rw [StateTransitionSpec.clientResult_bind]
              split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
              · dsimp only
                omega
              · dsimp only
                omega
            · rw [StateTransitionSpec.clientResult_pure]
              omega)
        ⟨hv, hfr, hle, hns⟩)
    (fun _ _ => le_rfl)
  realize
  all_goals
    dsimp only at *
    have hw := h.1.hio.hw
    have hfr_m := h.2.1
    have hfr_w := hmem.frontier_fits
    have hns_fit : Fits w (s.mem (d.1.metaBase + 1)) := hmem.mem_fits _
    first | exact h.1 | exact h.2 | omega | wram_omega

private theorem smallEpochScanProg_framedTriple {L : SmallEpochLayout} {U V slack : ℕ}
    {s_abs : Fin U → Option (Fin V)} {s : Memory.State} (hv : L.Valid L.io.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInv U V slack s.mem s_abs) (u : Fin U) :
    Memory.FramedTriple L.io.pgL.w s (smallEpochScanProg (L, u.val))
      (20 * s.mem (L.metaBase + 1) + 1) ∅ fun r t =>
      t = s ∧
      match s_abs u with
      | none => r = (0, (0, 0))
      | some v =>
        r.1 = 1 ∧ r.2.1 < s.mem (L.metaBase + 1) ∧ r.2.2 = v.val ∧
        slotIoPairAt L.io s.mem r.2.1 = (u.val, v.val) := by
  have hloop := (smallEpochScanLoop_framed hv hfr hinv u).2
  have hfr_m := hfr.1
  unfold smallEpochScanProg
  refine (Memory.FramedTriple.read_bind (c := 20 * s.mem (L.metaBase + 1)) (by omega) ?_).mono
    (by omega) fun _ _ h => h
  refine hloop.call (c₂ := 0) (Set.empty_subset _) fun r t ⟨ht, hres⟩ _ =>
    Memory.FramedTriple.pure ⟨ht, ?_⟩
  rcases hres with ⟨hf0, hp0, hall⟩ | ⟨hf1, hlt, hpair⟩
  · have hnone : s_abs u = none := hinv.2.2.lookup_eq_none fun p hp ⟨_, hkq⟩ =>
      hall p hp (keyQuotient_zero u.val ▸ hkq)
    rw [hnone]
    exact Prod.ext hf0 hp0
  · have hsome := hinv.2.2.lookup_eq_some hlt (feistelBucket_zero _ u.val).symm
      ((congrArg Prod.fst hpair).trans (keyQuotient_zero u.val).symm)
    rw [hsome]
    dsimp only
    have hfst : (slotIoPairAt L.io s.mem r.2.1).1 = u.val := congrArg Prod.fst hpair
    exact ⟨hf1, hlt, (congrArg Prod.snd hpair).symm, Prod.ext hfst rfl⟩

/-- Small-regime `query(u)` returning `(0, 0)` for `none` and `(1, v)` for `some v` (`¬ReadsWidth`).
-/
def smallEpochQueryProg : SmallEpochLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, uKey) => do
    let (found, (_, hitVal)) ← smallEpochScanProg (L, uKey)
    pure (found, hitVal)

/-- Confine `smallEpochQueryProg` to reads within `L.ownedSet` (`W = ∅`). -/
theorem rwConfined_smallEpochQueryProg {L : SmallEpochLayout} {uKey : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.io.pgL.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R W s (smallEpochQueryProg (L, uKey)) := by
  unfold smallEpochQueryProg
  exact Memory.RWConfined.bind_same
    ((rwConfined_smallEpochScanProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
    (Memory.RWConfined.pure _)

/-- Parameter-free `RealizesBounded .exact` certificate for `smallEpochQueryProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_smallEpochQuery :
    RealizesBounded .exact smallEpochQueryProg
      (WordEncoding.encode (α := SmallEpochLayout × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsc := realizesBounded_smallEpochScan
  realize
  all_goals first | exact h.1 | exact h.2

/-- `Memory.FramedTriple` specification for `smallEpochQueryProg` (`cost ≤ 20 * nSide + 1`,
read-only `S = ∅`). -/
theorem smallEpochQueryProg_framedTriple {L : SmallEpochLayout} {U V slack : ℕ} {s : Memory.State}
    {s_abs : Fin U → Option (Fin V)} (hv : L.Valid L.io.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv U V slack s.mem s_abs) (u : Fin U) :
    Memory.FramedTriple L.io.pgL.w s (smallEpochQueryProg (L, u.val))
      (20 * s.mem (L.metaBase + 1) + 1) ∅ fun r t =>
      t = s ∧
      r = match s_abs u with
          | none => (0, 0)
          | some v => (1, v.val) := by
  unfold smallEpochQueryProg
  refine (smallEpochScanProg_framedTriple hv hfr hinv u).call (c₂ := 0) (Set.empty_subset _)
    fun r t ⟨ht, hres⟩ _ => Memory.FramedTriple.pure ⟨ht, ?_⟩
  subst ht
  cases hs : s_abs u with
  | none =>
    simp only [hs] at hres
    exact congrArg (fun p : ℕ × (ℕ × ℕ) => (p.1, p.2.2)) hres
  | some v =>
    simp only [hs] at hres
    exact Prod.ext hres.1 hres.2.2.1

/-! ## Section 6: `smallEpochInsertProg` -/

/-- Small-regime `insert(u, v)` (`¬ReadsWidth`, overwrites in-place on hit or appends via
`slotIoAppendProg` on miss when `nSide < nCap`). -/
def smallEpochInsertProg : SmallEpochLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (uKey, vVal)) => do
    let (found, (hitIdx, _)) ← smallEpochScanProg (L, uKey)
    if found = 1 then do
      slotIoWriteProg (L.io, (hitIdx, (uKey, vVal)))
    else do
      let nSide ← Memory.read (L.metaBase + 1)
      if nSide < L.io.pgL.nCap then do
        slotIoAppendProg (L.io, (nSide, (uKey, vVal)))
        Memory.write (L.metaBase + 1) (nSide + 1)
      else
        pure ()

/-- Confine `smallEpochInsertProg` to `L.ownedSet`. -/
theorem rwConfined_smallEpochInsertProg {L : SmallEpochLayout} {uKey vVal : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.io.pgL.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (smallEpochInsertProg (L, (uKey, vVal))) := by
  unfold smallEpochInsertProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_smallEpochScanProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
    (Memory.RWConfined.ite (fun _ => rwConfined_slotIoWriteProg hw (fun _ ha => hR (Or.inr ha))
      (fun _ ha => hW (Or.inr ha))) fun _ => ?_)
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨by omega, by omega⟩))
    (Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
  exact Memory.RWConfined.bind_same
    (rwConfined_slotIoAppendProg hw (fun _ ha => hR (Or.inr ha)) (fun _ ha => hW (Or.inr ha)))
    (Memory.RWConfined.write (hW (Or.inl ⟨by omega, by omega⟩)))

/-- Parameter-free `RealizesBounded .exact` certificate for `smallEpochInsertProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_smallEpochInsert :
    RealizesBounded .exact smallEpochInsertProg
      (WordEncoding.encode (α := SmallEpochLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsc := realizesBounded_smallEpochScan
  have hwr := realizesBounded_slotIoWrite
  have hap := realizesBounded_slotIoAppend
  realize
  all_goals
    rcases d with ⟨L, uKey, vVal⟩
    obtain ⟨hv, hfr⟩ := h
    have hfr_m := hfr.1
    have hfr_w := hmem.frontier_fits
    have hn_cap_w := hv.hnCap
    have hfr_sc : (Memory.spec 0).clientState s (smallEpochScanProg (L, uKey)) = s :=
      (rwConfined_smallEpochScanProg (hv.hio.hwEq ▸ hv.hio.hw)
        Set.Subset.rfl).clientState_eq_of_empty
    have hns_fit : Fits w (s.mem (L.metaBase + 1)) := hmem.mem_fits _
    have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow hv.hio.hw.ne'
    dsimp only [Fits] at *
    simp only [hfr_sc] at *
    first | exact hv.hio | exact hfr.2 | omega

private theorem appendCap_lt_nCap {L : SmallEpochLayout} {U V slack : ℕ} {mem : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} (hinv : L.StateInv U V slack mem s_abs)
    (hcap : L.io.AppendCap mem (mem (L.metaBase + 1))) :
    mem (L.metaBase + 1) < L.io.pgL.nCap := by
  have hio := hinv.2.1
  unfold SlotIoLayout.AppendCap at hcap
  unfold SlotIoLayout.StateInvWithSlack at hio
  split_ifs at hcap hio
  · exact hcap
  · have hvl := hio.2.2.2.1
    have hle : (extractPageUnperm L.io.pgL mem).st.virtLen L.io.side ≤
        (extractPageUnperm L.io.pgL mem).st.totalItems := by
      cases L.io.side <;> simp only [PagePairState.totalItems] <;> omega
    exact lt_of_le_of_lt (hvl ▸ hle) hcap

/-- `Memory.FramedTriple` specification for `smallEpochInsertProg` (`cost ≤ 20 * nSide + 1403`,
modifies at most `L.ownedSet`), preserving exact `extractPageUnperm`, `cleanPhase`, and
hit-branch `slack = 0`. -/
theorem smallEpochInsertProg_framedTriple {L : SmallEpochLayout} {U V : ℕ} {s : Memory.State}
    {s_abs : Fin U → Option (Fin V)} (hwf : Memory.WellFormed L.io.pgL.w s)
    (hv : L.Valid L.io.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv U V 0 s.mem s_abs)
    (hqBits : U ≤ 2 ^ L.io.pgL.qBits) (hvBits : V ≤ 2 ^ L.io.pgL.vBits)
    (u : Fin U) (v : Fin V)
    (hcap : s_abs u = none → L.io.AppendCap s.mem (s.mem (L.metaBase + 1))) :
    let slack' :=
      if s_abs u ≠ none ∨ L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then
        0
      else 24
    Memory.FramedTriple L.io.pgL.w s (smallEpochInsertProg (L, (u.val, v.val)))
      (20 * s.mem (L.metaBase + 1) + 1403) L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.io.pgL.w t ∧ t.frontier = s.frontier ∧
      L.StateInv U V slack' t.mem (Function.update s_abs u (some v)) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem =
          (match s_abs u with
           | some _ => extractPageUnperm L.io.pgL s.mem
           | none => ((extractPageUnperm L.io.pgL s.mem).appendSlot L.io.side).1) ∧
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side ∧
        ∀ idx < (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s.mem idx) := by
  dsimp only
  set slack' :=
    if s_abs u ≠ none ∨ L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then
      0
    else 24
  have hq : u.val < 2 ^ L.io.pgL.qBits := u.isLt.trans_le hqBits
  have hv_v : v.val < 2 ^ L.io.pgL.vBits := v.isLt.trans_le hvBits
  have hsc := smallEpochScanProg_framedTriple hv hfr hinv u
  unfold smallEpochInsertProg
  refine (hsc.call (c₂ := 1402) (Set.empty_subset _) fun r t₀ ⟨ht, hres⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst t₀
  dsimp only
  cases hs_u : s_abs u with
  | some v_old =>
    simp only [hs_u] at hres
    obtain ⟨hr1, hidx, _, hpair⟩ := hres
    rw [ite_eq_left hr1]
    have hwr := framedTriple_keepHdr hv hfr.1
      (slotIoWriteProg_framedTriple hwf hv.hio hfr.2 hinv.2.1 hidx hq hv_v)
    refine (hwr.mono (by decide : 22 ≤ 1402) fun _ _ h => h).weaken le_rfl
      fun _ t ⟨⟨hr, hwft, hft, hio', harr', hpart'⟩, hm0', hm1'⟩ _ => ?_
    have href' := hinv.2.2.update_at (pr' := slotIoPairAt L.io t.mem) v hidx
      (feistelBucket_zero _ u.val).symm
      ((congrArg Prod.fst hpair).trans (keyQuotient_zero u.val).symm)
      (by rw [harr' _ hidx, ite_eq_left rfl, keyQuotient_zero])
      fun q hq_lt hne => by rw [harr' q hq_lt, ite_eq_right hne]
    have hsl0 : slack' = 0 := by simp [slack', hs_u]
    exact ⟨hr, hwft, hft, hsl0 ▸ ⟨hm0'.trans hinv.1, hm1' ▸ hio', hm1' ▸ href'⟩,
      fun hnz => ⟨(hpart' hnz).1, congrArg (fun p => p.st.virtLen L.io.partner.side) (hpart' hnz).1,
        (hpart' hnz).2⟩⟩
  | none =>
    simp only [hs_u] at hres
    have hn_lt := appendCap_lt_nCap hinv (hcap hs_u)
    have hfr_m := hfr.1
    have hn_fit1 : Fits L.io.pgL.w _ := (Nat.succ_le_of_lt hn_lt).trans_lt hv.hnCap
    obtain ⟨_, t₁, _, _, hap_eq, _, ⟨_, hwft1, hft1, hio₁, harr₁, hpart₁⟩, hm0_1, _⟩ :=
      (framedTriple_keepHdr hv hfr_m
        (slotIoAppendProg_framedTriple hwf hv.hio hfr.2 hinv.2.1 (hcap hs_u) hq hv_v)).exists_eq
    rw [ite_eq_right (ne_of_eq_of_ne (congrArg Prod.fst hres) (by decide))]
    framed_walk [hn_lt]
    · exact Or.inl ⟨by omega, by omega⟩
    dsimp only
    have href' := hinv.2.2.append_new (ow' := fun _ => 0) (pr' := slotIoPairAt L.io t₁.mem) v
      hs_u (feistelBucket_zero _ u.val).symm (by rw [harr₁ _ (Nat.lt_succ_self _), ite_eq_left rfl,
        keyQuotient_zero]) (fun _ _ => rfl) fun p hp => by
      rw [harr₁ p (Nat.lt_succ_of_lt hp), ite_eq_right (Nat.ne_of_lt hp)]
    have hsl_a : (if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then 0
        else 24) = slack' := by simp [slack', hs_u]
    obtain ⟨hwf_f, hinv_f, hpart_f⟩ := write_nSide_stateInv hwft1 hv (hft1 ▸ hfr_m)
      (hm0_1.trans hinv.1) hn_lt (hsl_a ▸ hio₁) href'
    exact ⟨rfl, hwf_f, hft1, hinv_f, fun hnz => ⟨(hpart_f hnz).1.trans (hpart₁ hnz).1,
      (congrArg (fun p => p.st.virtLen L.io.partner.side) (hpart_f hnz).1).trans (hpart₁ hnz).2.1,
      fun idx hidx => ((hpart_f hnz).2 idx ((hpart₁ hnz).2.1.symm ▸ hidx)).trans
        ((hpart₁ hnz).2.2.2 idx hidx)⟩⟩

/-! ## Section 7: `smallEpochDeleteProg` and `smallEpochPopAnyProg` -/

/-- Small-regime `delete(u)` (`¬ReadsWidth`, swap-removes matching slot via `slotIoSwapProg` +
`slotIoPopBackProg` and decrements `mem (L.metaBase + 1)`). -/
def smallEpochDeleteProg : SmallEpochLayout × ℕ → Memory.Prog Unit
  | (L, uKey) => do
    let (found, (hitIdx, _)) ← smallEpochScanProg (L, uKey)
    if found = 1 then do
      let nSide ← Memory.read (L.metaBase + 1)
      if 0 < nSide then do
        let last := nSide - 1
        slotIoSwapProg (L.io, (hitIdx, last))
        slotIoPopBackProg L.io
        Memory.write (L.metaBase + 1) last
      else
        pure ()
    else
      pure ()

/-- Confine `smallEpochDeleteProg` to `L.ownedSet`. -/
theorem rwConfined_smallEpochDeleteProg {L : SmallEpochLayout} {uKey : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.io.pgL.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (smallEpochDeleteProg (L, uKey)) := by
  unfold smallEpochDeleteProg
  refine Memory.RWConfined.bind_same
    ((rwConfined_smallEpochScanProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
    (Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨by omega, by omega⟩))
    (Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
  refine Memory.RWConfined.bind_same
    (rwConfined_slotIoSwapProg hw (fun _ ha => hR (Or.inr ha)) (fun _ ha => hW (Or.inr ha))) ?_
  exact Memory.RWConfined.bind_same
    (rwConfined_slotIoPopBackProg hw (fun _ ha => hR (Or.inr ha)) (fun _ ha => hW (Or.inr ha)))
    (Memory.RWConfined.write (hW (Or.inl ⟨by omega, by omega⟩)))

/-- Parameter-free `RealizesBounded .exact` certificate for `smallEpochDeleteProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_smallEpochDelete :
    RealizesBounded .exact smallEpochDeleteProg
      (WordEncoding.encode (α := SmallEpochLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsc := realizesBounded_smallEpochScan
  have hsw := realizesBounded_slotIoSwap
  have hpb := realizesBounded_slotIoPopBack
  realize
  all_goals
    rcases d with ⟨L, uKey⟩
    obtain ⟨hv, hfr⟩ := h
    have hfr_m := hfr.1
    have hfr_w := hmem.frontier_fits
    have hfr_sc : (Memory.spec 0).clientState s (smallEpochScanProg (L, uKey)) = s :=
      (rwConfined_smallEpochScanProg (hv.hio.hwEq ▸ hv.hio.hw)
        Set.Subset.rfl).clientState_eq_of_empty
    set r₁ := (Memory.spec 0).clientResult s (smallEpochScanProg (L, uKey))
    have hfr_sw := (rwConfined_slotIoSwapProg (L := L.io) (p₁ := r₁.2.1)
      (p₂ := ((Memory.spec 0).clientState s (smallEpochScanProg (L, uKey))).mem
        (L.metaBase + 1) - 1)
      (hv.hio.hwEq ▸ hv.hio.hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0) (s := (Memory.spec 0).clientState s (smallEpochScanProg (L, uKey)))
    have hfr_pb := (rwConfined_slotIoPopBackProg (L := L.io)
      (hv.hio.hwEq ▸ hv.hio.hw) Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
      (s := (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (smallEpochScanProg (L, uKey)))
        (slotIoSwapProg (L.io, (r₁.2.1, ((Memory.spec 0).clientState s
          (smallEpochScanProg (L, uKey))).mem (L.metaBase + 1) - 1))))
    have hns_fit : Fits w (s.mem (L.metaBase + 1)) := hmem.mem_fits _
    have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow hv.hio.hw.ne'
    dsimp only [Fits] at *
    try rw [hfr_sw]
    simp only [hfr_sc] at *
    first | exact hv.hio | exact hfr.2 | omega

/-- `Memory.FramedTriple` specification for `smallEpochDeleteProg` (`cost ≤ 20 * nSide + 1483`,
modifies at most `L.ownedSet`), preserving exact `extractPageUnperm`, `cleanPhase`, and
absent-branch `slack = 0`. -/
theorem smallEpochDeleteProg_framedTriple {L : SmallEpochLayout} {U V : ℕ} {s : Memory.State}
    {s_abs : Fin U → Option (Fin V)} (hwf : Memory.WellFormed L.io.pgL.w s)
    (hv : L.Valid L.io.pgL.w) (hfr : L.inFrontier s.frontier) (hinv : L.StateInv U V 0 s.mem s_abs)
    (u : Fin U) :
    let slack' :=
      if s_abs u = none ∨ L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then
        0
      else 24
    Memory.FramedTriple L.io.pgL.w s (smallEpochDeleteProg (L, u.val))
      (20 * s.mem (L.metaBase + 1) + 1483) L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.io.pgL.w t ∧ t.frontier = s.frontier ∧
      L.StateInv U V slack' t.mem (Function.update s_abs u none) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem =
          (match s_abs u with
           | none => extractPageUnperm L.io.pgL s.mem
           | some _ => ((extractPageUnperm L.io.pgL s.mem).popBackSlot L.io.side).1) ∧
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side ∧
        ∀ idx < (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s.mem idx) := by
  dsimp only
  set slack' :=
    if s_abs u = none ∨ L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then
      0
    else 24
  have hsc := smallEpochScanProg_framedTriple hv hfr hinv u
  unfold smallEpochDeleteProg
  refine (hsc.call (c₂ := 1482) (Set.empty_subset _) fun r t₀ ⟨ht, hres⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst t₀
  dsimp only
  cases hs_u : s_abs u with
  | none =>
    simp only [hs_u] at hres
    rw [ite_eq_right (ne_of_eq_of_ne (congrArg Prod.fst hres) (by decide)),
      Function.update_eq_self_iff.mpr hs_u.symm]
    have hsl0 : slack' = 0 := by simp [slack', hs_u]
    exact (Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hsl0 ▸ hinv,
      fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩).mono (by decide : 0 ≤ 1482) fun _ _ h => h
  | some v_old =>
    simp only [hs_u] at hres
    obtain ⟨hr1, hidx, _, hpair⟩ := hres
    rw [ite_eq_left hr1]
    set nSide := s.mem (L.metaBase + 1)
    have hpos : 0 < s.mem (L.metaBase + 1) := Nat.zero_lt_of_lt hidx
    have hlast_lt : nSide - 1 < nSide := Nat.sub_lt hpos Nat.one_pos
    have hfr_m := hfr.1
    obtain ⟨_, t₁, _, _, hsw_eq, _, ⟨_, hwft1, hft1, hio₁, harr₁, hpart₁⟩, hm0_1, _⟩ :=
      (framedTriple_keepHdr hv hfr_m
        (slotIoSwapProg_framedTriple hwf hv.hio hfr.2 hinv.2.1 hidx hlast_lt)).exists_eq
    have hsl_eq : (if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL t₁.mem).cleanPhase = 0
        then 0 else 24) = slack' := by
      by_cases h0 : L.io.usePaged = 0
      · simp [slack', hs_u, h0]
      · simp [slack', hs_u, h0, (hpart₁ h0).1]
    obtain ⟨_, t₂, _, _, hpb_eq, _, ⟨_, hwft2, hft2, hio₂, harr₂, hpart₂⟩, hm0_2, _⟩ :=
      (framedTriple_keepHdr hv (hft1 ▸ hfr_m)
        (slotIoPopBackProg_framedTriple hwft1 hv.hio (hft1 ▸ hfr.2) hio₁ hpos)).exists_eq
    have hns_fit2 : Fits L.io.pgL.w (nSide - 1) :=
      ((Nat.sub_le _ 1).trans hinv.nSide_le_nCap).trans_lt hv.hnCap
    framed_walk [hpos]
    · exact Or.inl ⟨by omega, by omega⟩
    dsimp only
    have href₁ := (hinv.2.2.apply_swap (sw := ⟨r.2.1, nSide - 1⟩) hidx hlast_lt).congr
      (ow₂ := fun _ => 0) (pr₂ := slotIoPairAt L.io t₁.mem) (fun p _ => by
        unfold PhysSwap.apply
        split_ifs <;> simp) harr₁
    have htop_u : (slotIoPairAt L.io t₁.mem (nSide - 1)).1 = keyQuotient 0 u.val := by
      rw [harr₁ (nSide - 1) hlast_lt, PhysSwap.apply_p₂, hpair, keyQuotient_zero]
    have href' := href₁.pop_last (ow' := fun _ => 0) (pr' := slotIoPairAt L.io t₂.mem)
      hpos (feistelBucket_zero _ u.val).symm htop_u (fun _ _ => rfl) harr₂
    obtain ⟨hwf_f, hinv_f, hpart_f⟩ := write_nSide_stateInv hwft2 hv (hft2 ▸ hft1 ▸ hfr_m)
      (hm0_2.trans (hm0_1.trans hinv.1)) ((Nat.sub_le _ 1).trans hinv.nSide_le_nCap) (hsl_eq ▸ hio₂)
      href'
    refine ⟨rfl, hwf_f, hft2.trans hft1, hinv_f, fun hnz => ?_⟩
    obtain ⟨hu₁, hp₁⟩ := hpart₁ hnz
    obtain ⟨hu₂, hvl₂, _, hp₂⟩ := hpart₂ hnz
    have hst₁ : extractPagePair L.io.pgL t₁.mem = extractPagePair L.io.pgL s.mem :=
      congrArg PageUnpermState.st hu₁
    exact ⟨(hpart_f hnz).1.trans (hu₂.trans (congrArg (fun p => (p.popBackSlot L.io.side).1) hu₁)),
      (congrArg (fun p => p.st.virtLen L.io.partner.side) (hpart_f hnz).1).trans
        (hvl₂.trans (congrArg (fun p => p.virtLen L.io.partner.side) hst₁)),
      fun idx₂ hidx₂ => ((hpart_f hnz).2 idx₂ ((hvl₂.trans (congrArg (fun p =>
        p.virtLen L.io.partner.side) hst₁)) ▸ hidx₂)).trans
          ((hp₂ idx₂ (hst₁.symm ▸ hidx₂)).trans (hp₁ idx₂ hidx₂))⟩

/-- Small-regime `popAny` (`0 < nSide`), popping `(u, v)` from slot `nSide - 1` (`¬ReadsWidth`). -/
def smallEpochPopAnyProg (L : SmallEpochLayout) : Memory.Prog (ℕ × ℕ) := do
  let nSide ← Memory.read (L.metaBase + 1)
  if 0 < nSide then do
    let last := nSide - 1
    let qv ← slotIoReadProg (L.io, last)
    slotIoPopBackProg L.io
    Memory.write (L.metaBase + 1) last
    pure qv
  else
    pure (0, 0)

/-- Confine `smallEpochPopAnyProg` to `L.ownedSet`. -/
theorem rwConfined_smallEpochPopAnyProg {L : SmallEpochLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.io.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (smallEpochPopAnyProg L) := by
  unfold smallEpochPopAnyProg
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨by omega, by omega⟩))
    (Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _))
  refine Memory.RWConfined.bind_same
    ((rwConfined_slotIoReadProg hw fun _ ha => hR (Or.inr ha)).mono Set.Subset.rfl
      (Set.empty_subset _)) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_slotIoPopBackProg hw (fun _ ha => hR (Or.inr ha)) (fun _ ha => hW (Or.inr ha))) ?_
  exact Memory.RWConfined.write_bind (hW (Or.inl ⟨by omega, by omega⟩)) (Memory.RWConfined.pure _)

/-- Parameter-free `RealizesBounded .exact` certificate for `smallEpochPopAnyProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_smallEpochPopAny :
    RealizesBounded .exact smallEpochPopAnyProg
      (WordEncoding.encode (α := SmallEpochLayout)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrr := realizesBounded_slotIoRead
  have hpb := realizesBounded_slotIoPopBack
  realize
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hfr_m := hfr.1
    have hfr_w := hmem.frontier_fits
    have hns_fit : Fits w (s.mem (d.metaBase + 1)) := hmem.mem_fits _
    have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow hv.hio.hw.ne'
    have hfr_rd : (Memory.spec 0).clientState s
        (slotIoReadProg (d.io, s.mem (d.metaBase + 1) - 1)) = s :=
      (rwConfined_slotIoReadProg (L := d.io) (idx := s.mem (d.metaBase + 1) - 1)
        (hv.hio.hwEq ▸ hv.hio.hw) Set.Subset.rfl).clientState_eq_of_empty
    dsimp only [Fits] at *
    try rw [hfr_rd]
    first | exact hv.hio | exact hfr.2 | omega

/-- `Memory.FramedTriple` specification for `smallEpochPopAnyProg` (`cost ≤ 1420`, modifies at most
`L.ownedSet`), preserving exact `extractPageUnperm` and `cleanPhase`. -/
theorem smallEpochPopAnyProg_framedTriple {L : SmallEpochLayout} {U V : ℕ} {s : Memory.State}
    {s_abs : Fin U → Option (Fin V)} (hwf : Memory.WellFormed L.io.pgL.w s)
    (hv : L.Valid L.io.pgL.w) (hfr : L.inFrontier s.frontier) (hinv : L.StateInv U V 0 s.mem s_abs)
    (hpos : 0 < s.mem (L.metaBase + 1)) :
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.io.pgL.w s (smallEpochPopAnyProg L) 1420 L.ownedSet fun uv t =>
      t.frontier = s.frontier ∧ Memory.WellFormed L.io.pgL.w t ∧
      t.mem (L.metaBase + 1) = s.mem (L.metaBase + 1) - 1 ∧
      (∃ (u : Fin U) (v : Fin V),
        uv = (u.val, v.val) ∧ s_abs u = some v ∧
        L.StateInv U V slack' t.mem (Function.update s_abs u none)) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem =
          ((extractPageUnperm L.io.pgL s.mem).popBackSlot L.io.side).1 ∧
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL t.mem).totalItems =
          (extractPagePair L.io.pgL s.mem).totalItems - 1 ∧
        ∀ idx < (extractPagePair L.io.pgL s.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s.mem idx) := by
  dsimp only
  set nSide := s.mem (L.metaBase + 1)
  have hpos' : 0 < s.mem (L.metaBase + 1) := hpos
  have hlast_lt : nSide - 1 < nSide := Nat.sub_lt hpos Nat.one_pos
  have hfr_m := hfr.1
  have hrd := slotIoReadProg_framedTriple hv.hio hfr.2 hinv.2.1 hlast_lt
  obtain ⟨_, t₂, _, _, hpb_eq, _, ⟨_, hwft2, hft2, hio₂, harr₂, hpart₂⟩, hm0_2, _⟩ :=
    (framedTriple_keepHdr hv hfr_m
      (slotIoPopBackProg_framedTriple hwf hv.hio hfr.2 hinv.2.1 hpos)).exists_eq
  have hns_fit2 : Fits L.io.pgL.w (nSide - 1) :=
    ((Nat.sub_le _ 1).trans hinv.nSide_le_nCap).trans_lt hv.hnCap
  unfold smallEpochPopAnyProg
  framed_walk [hpos']
  · exact Or.inl ⟨by omega, by omega⟩
  dsimp only
  have hsk := hinv.2.2.slot_key_val hlast_lt
  dsimp only at hsk
  simp only [feistelReconstruct_zero] at hsk
  obtain ⟨hu_lt, hv_lt, _, _, hs_top⟩ := hsk
  let u_top : Fin U := ⟨(slotIoPairAt L.io s.mem (nSide - 1)).1, hu_lt⟩
  let v_top : Fin V := ⟨(slotIoPairAt L.io s.mem (nSide - 1)).2, hv_lt⟩
  have href' := hinv.2.2.pop_last (ow' := fun _ => 0) (pr' := slotIoPairAt L.io t₂.mem)
    (u_top := u_top) hpos (feistelBucket_zero _ _).symm (keyQuotient_zero _).symm
    (fun _ _ => rfl) harr₂
  obtain ⟨hwf_f, hinv_f, hpart_f⟩ := write_nSide_stateInv hwft2 hv (hft2 ▸ hfr_m)
    (hm0_2.trans hinv.1) ((Nat.sub_le _ 1).trans hinv.nSide_le_nCap) hio₂ href'
  refine ⟨hft2, hwf_f, Function.update_self .., ⟨u_top, v_top, rfl, hs_top, hinv_f⟩, fun hnz => ?_⟩
  obtain ⟨hu₂, hvl₂, hti₂, hp₂⟩ := hpart₂ hnz
  obtain ⟨hu_f, hp_f⟩ := hpart_f hnz
  have hst_f : extractPagePair L.io.pgL (Function.update t₂.mem (L.metaBase + 1) (nSide - 1)) =
      extractPagePair L.io.pgL t₂.mem := congrArg PageUnpermState.st hu_f
  refine ⟨hu_f.trans hu₂, by rw [hst_f, hvl₂], ?_, fun idx hidx =>
      (hp_f idx (hvl₂.symm ▸ hidx)).trans (hp₂ idx hidx)⟩
  rw [hst_f]
  omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
