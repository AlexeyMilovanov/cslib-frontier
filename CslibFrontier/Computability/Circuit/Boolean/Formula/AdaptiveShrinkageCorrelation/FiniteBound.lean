/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.KaneWilliamsB
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree
import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.SmallBias.Correlation
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-parameter adaptive-shrinkage correlation bound on `kaneWilliamsB`

This module combines the adaptive heavy-variable restriction tree and its two finite-tree
supermartingales (`AdaptiveTree`), prefix-free Polish formula counting (`PolishCounting`), and the
small-bias Johnson list-decoding bound (`Probability.SmallBias.Correlation`) to prove the
explicit-parameter Komargodski–Raz average-case correlation upper bound for `DMFormula` on the
Kane–Williams parity-block function `kaneWilliamsB` [KomargodskiRaz2013], [KaneWilliams2016].

## Main results

* `Cslib.Circuits.Boolean.card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`: finite-parameter
  adaptive-shrinkage correlation upper bound on `kaneWilliamsB` [KomargodskiRaz2013].

## Implementation notes

* Helper `blockCoords k ℓ j` names the coordinate finset of the `j`-th parity block,
  `zeroOn S y` zeroes out a chosen set of block-representative coordinates in a cylinder basepoint,
  and `agreeIndicator` encapsulates the pointwise agreement indicator between a prefix-substituted
  formula and `kaneWilliamsB`.
* For each message `x`, the formula `substPrefix x F` is driven through `adaptiveExpect`; terminal
  leaves that both shrink to leaf size `≤ L_T` and preserve at least one live variable per block
  project to `k`-variable formulas `projectBlocks σ z' F_T` whose correlation with shifted rows is
  controlled outside the Johnson bad-message set `BadX`.

## References

* [KaneWilliams2016]
* [KomargodskiRaz2013]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Probability
open Cslib.Circuits.Boolean.AdaptiveShrinkage
open Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Circuits.Formula.Hastad

/-! ### Formula projections and cylinder decomposition -/

/-- Substitute the first `n` prefix inputs `x : BitString n` into a `DMFormula (n + m)`. -/
private def substPrefix {n m : ℕ} (x : BitString n) : DMFormula (n + m) → DMFormula m
  | .const c => .const c
  | .lit i pos =>
      Fin.addCases (m := n) (n := m) (motive := fun _ => DMFormula m)
        (fun a => .const (x a != pos)) (fun b => .lit b pos) i
  | .and A B => .and (substPrefix x A) (substPrefix x B)
  | .or A B => .or (substPrefix x A) (substPrefix x B)

private theorem leafSize_substPrefix_le {n m : ℕ} (x : BitString n) (F : DMFormula (n + m)) :
    (substPrefix x F).leafSize ≤ F.leafSize := by
  fun_induction substPrefix x F with
  | case1 => simp
  | case2 i pos =>
    induction i using Fin.addCases <;> simp
  | case3 _ _ ihA ihB | case4 _ _ ihA ihB =>
    simp only [DMFormula.leafSize_and, DMFormula.leafSize_or]
    omega

private theorem eval_substPrefix {n m : ℕ} (x : BitString n) (F : DMFormula (n + m))
    (y : BitString m) :
    (substPrefix x F).eval y = F.eval (Fin.appendEquiv n m (x, y)) := by
  fun_induction substPrefix x F with
  | case1 => simp
  | case2 i pos =>
    induction i using Fin.addCases <;> simp [Fin.appendEquiv]
  | case3 _ _ ihA ihB => simp only [DMFormula.eval_and, ihA, ihB]
  | case4 _ _ ihA ihB => simp only [DMFormula.eval_or, ihA, ihB]

/-- Restrict a `(k * ℓ)`-variable NNF formula to the `k` block-representative coordinates
`j ↦ finProdFinEquiv (j, σ j)`, substituting `z'` on all other coordinates. -/
private def projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ)) :
    DMFormula (k * ℓ) → DMFormula k
  | .const c => .const c
  | .lit idx pos =>
      let jt := finProdFinEquiv.symm idx
      if jt.2 = σ jt.1 then .lit jt.1 pos else .const (z' idx != pos)
  | .and A B => .and (projectBlocks σ z' A) (projectBlocks σ z' B)
  | .or A B => .or (projectBlocks σ z' A) (projectBlocks σ z' B)

private theorem leafSize_projectBlocks_le {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) :
    (projectBlocks σ z' F).leafSize ≤ F.leafSize := by
  fun_induction projectBlocks σ z' F with
  | case1 | case2 | case3 => simp
  | case4 _ _ ihA ihB | case5 _ _ ihA ihB =>
    simp only [DMFormula.leafSize_and, DMFormula.leafSize_or]
    omega

private theorem eval_projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) (u : BitString k) :
    (projectBlocks σ z' F).eval u =
      F.eval (embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) := by
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  fun_induction projectBlocks σ z' F with
  | case1 => simp
  | case2 idx pos jt h =>
    simp only [DMFormula.eval_lit]
    have hidx : idx = emb jt.1 := by
      simp only [emb, jt, ← h, Prod.mk.eta, Equiv.apply_symm_apply]
    conv_rhs => rw [hidx]
    rw [embedUpdate_emb hemb z' u]
  | case3 idx pos jt h =>
    simp only [DMFormula.eval_const, DMFormula.eval_lit]
    have hnot : idx ∉ Finset.univ.image emb := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro j hj
      have hpair : (j, σ j) = jt := by simp only [jt, ← hj, emb, Equiv.symm_apply_apply]
      exact h ((congrArg Prod.snd hpair).symm.trans (congrArg σ (congrArg Prod.fst hpair)))
    rw [embedUpdate_of_notMem z' u hnot]
  | case4 _ _ ihA ihB => simp only [DMFormula.eval_and, ihA, ihB]
  | case5 _ _ ihA ihB => simp only [DMFormula.eval_or, ihA, ihB]

private theorem appendEquiv_embedUpdate {n k ℓ : ℕ} (σ : Fin k → Fin ℓ)
    (x : BitString n) (z' : BitString (k * ℓ)) (u : BitString k) :
    Fin.appendEquiv n (k * ℓ) (x, embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) =
      embedUpdate (kaneWilliamsLiveVar n k ℓ σ) (Fin.appendEquiv n (k * ℓ) (x, z')) u := by
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  have hlive : Function.Injective (kaneWilliamsLiveVar n k ℓ σ) :=
    kaneWilliamsLiveVar_injective n k ℓ σ
  funext idx
  refine Fin.addCases (m := n) (n := k * ℓ)
    (motive := fun idx =>
      Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u) idx =
        embedUpdate (kaneWilliamsLiveVar n k ℓ σ) (Fin.appendEquiv n (k * ℓ) (x, z')) u idx)
    (fun a => ?_) (fun b => ?_) idx
  · have hnot : Fin.castAdd (k * ℓ) a ∉ Finset.univ.image (kaneWilliamsLiveVar n k ℓ σ) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro j hj
      exact kaneWilliamsMessageIndex_ne_blockVar n k ℓ a j (σ j) hj.symm
    rw [embedUpdate_of_notMem _ _ hnot]
    simp [Fin.appendEquiv, Fin.append_left]
  · by_cases hb : b ∈ Finset.univ.image emb
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      have hNat : Fin.natAdd n (emb j) = kaneWilliamsLiveVar n k ℓ σ j := rfl
      rw [hNat, embedUpdate_emb hlive _ u j]
      have : Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u) (Fin.natAdd n (emb j)) =
          embedUpdate emb z' u (emb j) := by simp [Fin.appendEquiv, Fin.append_right]
      rw [← hNat, this, embedUpdate_emb hemb z' u j]
    · have hnot : Fin.natAdd n b ∉ Finset.univ.image (kaneWilliamsLiveVar n k ℓ σ) := by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro j hj
        have : emb j = b := Fin.natAdd_injective (k * ℓ) n hj
        exact hb (mem_image.mpr ⟨j, mem_univ j, this⟩)
      rw [embedUpdate_of_notMem _ _ hnot]
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right]
      exact embedUpdate_of_notMem z' u hb

/-- Coordinate finset of the `j`-th parity block inside `Fin (k * ℓ)`. -/
private def blockCoords (k ℓ : ℕ) (j : Fin k) : Finset (Fin (k * ℓ)) :=
  Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))

private theorem card_blockCoords (k ℓ : ℕ) (j : Fin k) : (blockCoords k ℓ j).card = ℓ := by
  have hinj : Function.Injective (fun t : Fin ℓ => finProdFinEquiv (j, t)) :=
    fun t₁ t₂ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
  rw [blockCoords, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Zero out coordinates in `S` from the basepoint string `y`. -/
private def zeroOn {m : ℕ} (S : Finset (Fin m)) (y : BitString m) : BitString m :=
  fun i => if i ∈ S then false else y i

/-- Pointwise agreement indicator between `F_x` and `kaneWilliamsB r_rows ℓ` at message `x`. -/
private noncomputable def agreeIndicator {n k ℓ : ℕ} (r_rows : BitString k → BitString n)
    (x : BitString n) (F_x : DMFormula (k * ℓ)) (z : BitString (k * ℓ)) : ℝ :=
  if F_x.eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z)) then 1 else 0

/-- Cardinality of the cylinder `{z | ∀ i ∉ live, z i = y i}` is `2 ^ live.card`. -/
private theorem card_cylinder {m : ℕ} (live : Finset (Fin m)) (y : BitString m) :
    (#(Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i)) : ℝ) =
      (2 : ℝ) ^ live.card := by
  have h1 : finishUniform (fun _ : BitString m => (1 : ℝ)) live y = 1 := by
    induction live using Finset.induction generalizing y with
    | empty =>
      have hfilt : Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ (∅ : Finset (Fin m)) →
          z i = y i) = {y} := by
        ext z
        simp [funext_iff]
      rw [finishUniform, hfilt]
      simp
    | insert v s hv ih =>
      rw [← finishUniform_step (fun _ => (1 : ℝ)) (insert v s) y (mem_insert_self v s),
        erase_insert hv, ih, ih]
      ring
  simp only [finishUniform, sum_const, nsmul_eq_mul, mul_one] at h1
  have hpow : (2 : ℝ) ^ live.card ≠ 0 := by positivity
  rw [one_div, inv_mul_eq_one₀ hpow] at h1
  exact h1.symm

private theorem finishUniform_le_one {m : ℕ} {f : BitString m → ℝ}
    (hf : ∀ z, f z ≤ 1) (live : Finset (Fin m)) (y : BitString m) :
    finishUniform f live y ≤ 1 := by
  calc finishUniform f live y
      ≤ (1 / (2 : ℝ) ^ live.card) *
          ∑ _z ∈ Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i),
            (1 : ℝ) := by
        simp only [finishUniform]
        gcongr with z _
        exact hf z
    _ = 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_cylinder]
        have : (2 : ℝ) ^ live.card ≠ 0 := by positivity
        field_simp

/-- Decompose a cylinder sum over `live` into an outer sum over non-representative coordinates
`live \ image emb` and an inner sum over all `u : BitString k` on the representative coordinates. -/
private theorem sum_cylinder_eq_sum_embedUpdate {k ℓ : ℕ} (emb : Fin k → Fin (k * ℓ))
    (hemb_inj : Function.Injective emb) (live : Finset (Fin (k * ℓ)))
    (hSσ_sub : Finset.univ.image emb ⊆ live) (y : BitString (k * ℓ)) (f : BitString (k * ℓ) → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : BitString (k * ℓ) => ∀ i, i ∉ live → z i = y i), f z =
      ∑ z' ∈ Finset.univ.filter
          (fun z' : BitString (k * ℓ) =>
            ∀ i, i ∉ live \ Finset.univ.image emb → z' i = zeroOn (Finset.univ.image emb) y i),
        ∑ u : BitString k, f (embedUpdate emb z' u) := by
  classical
  let Sσ := Finset.univ.image emb
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => embedUpdate emb p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · -- Maps into the `live`-cylinder.
    intro ⟨z', u⟩ hp
    have hz' := (mem_filter.mp (mem_product.mp hp).1).2
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hiS : i ∉ Sσ := fun hmem => hi (hSσ_sub hmem)
    rw [embedUpdate_of_notMem z' u hiS]
    have hi' : i ∉ live \ Sσ := fun hmem => hi (mem_sdiff.mp hmem).1
    simpa [zeroOn, Sσ, hiS] using hz' i hi'
  · -- Injectivity on pairs `(z', u)`.
    intro ⟨z₁, u₁⟩ hp₁ ⟨z₂, u₂⟩ hp₂ heq
    have hz₁ := (mem_filter.mp (mem_product.mp hp₁).1).2
    have hz₂ := (mem_filter.mp (mem_product.mp hp₂).1).2
    dsimp only at hz₁ hz₂ heq
    have hu : u₁ = u₂ := by
      funext j
      have := congrFun heq (emb j)
      rwa [embedUpdate_emb hemb_inj z₁ u₁ j, embedUpdate_emb hemb_inj z₂ u₂ j] at this
    have hz : z₁ = z₂ := by
      funext i
      by_cases hiS : i ∈ Sσ
      · have hi' : i ∉ live \ Sσ := fun hmem => (mem_sdiff.mp hmem).2 hiS
        rw [hz₁ i hi', hz₂ i hi']
      · have := congrFun heq i
        rwa [embedUpdate_of_notMem z₁ u₁ hiS, embedUpdate_of_notMem z₂ u₂ hiS] at this
    exact Prod.ext hz hu
  · -- Surjectivity by splitting `z` into `zeroOn Sσ z` and `fun j => z (emb j)`.
    intro z hz
    have hzc := (mem_filter.mp hz).2
    let z' : BitString (k * ℓ) := zeroOn Sσ z
    let u : BitString k := fun j => z (emb j)
    refine ⟨(z', u),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, mem_univ _⟩, ?_⟩
    · by_cases hiS : i ∈ Sσ
      · simp [z', zeroOn, Sσ, hiS]
      · have hil : i ∉ live := fun hmem => hi (mem_sdiff.mpr ⟨hmem, hiS⟩)
        simp [z', zeroOn, Sσ, hiS, hzc i hil]
    · funext i
      by_cases hiS : i ∈ Sσ
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hiS
        rw [embedUpdate_emb hemb_inj z' u j]
      · rw [embedUpdate_of_notMem z' u hiS]
        simp [z', zeroOn, hiS]

/-! ### Good-leaf agreement bound and small-bias Johnson list-decoding -/

private theorem sum_embedUpdate_agree_le {n k ℓ L_T : ℕ} {ε : ℝ}
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live : Finset (Fin (k * ℓ))) (y : BitString (k * ℓ))
    (σ : Fin k → Fin ℓ) (hSσ_sub : Finset.univ.image (fun j => finProdFinEquiv (j, σ j)) ⊆ live)
    (heval : ∀ z : BitString (k * ℓ), (∀ i, i ∉ live → z i = y i) → F_T.eval z = F_x.eval z)
    (hsize : F_T.leafSize ≤ L_T)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k)
    {z' : BitString (k * ℓ)}
    (hz' : ∀ i, i ∉ live \ Finset.univ.image (fun j => finProdFinEquiv (j, σ j)) →
      z' i = zeroOn (Finset.univ.image (fun j => finProdFinEquiv (j, σ j))) y i) :
    ∑ u : BitString k,
      agreeIndicator r_rows x F_x (embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) ≤
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k := by
  classical
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  let Sσ : Finset (Fin (k * ℓ)) := Finset.univ.image emb
  let G := projectBlocks σ z' F_T
  let c := kaneWilliamsResidualParities n k ℓ σ (Fin.appendEquiv n (k * ℓ) (x, z'))
  have hcongr : ∀ u : BitString k,
      agreeIndicator r_rows x F_x (embedUpdate emb z' u) =
        if G.eval u = (r_rows (u + c) ⬝ᵥ x) then (1 : ℝ) else 0 := by
    intro u
    have hmem : ∀ i, i ∉ live → embedUpdate emb z' u i = y i := by
      intro i hi
      have hiS : i ∉ Sσ := fun hmem => hi (hSσ_sub hmem)
      rw [embedUpdate_of_notMem z' u hiS]
      have hi' : i ∉ live \ Sσ := fun hmem => hi (mem_sdiff.mp hmem).1
      have hzi := hz' i hi'
      simp only [zeroOn, Sσ, emb] at hiS hzi ⊢
      simpa only [hiS, ↓reduceIte] using hzi
    have hFeq : F_x.eval (embedUpdate emb z' u) = G.eval u := by
      rw [← heval _ hmem, eval_projectBlocks]
    have hBeq : kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u)) =
        r_rows (u + c) ⬝ᵥ x := by
      rw [appendEquiv_embedUpdate, kaneWilliamsB_embedUpdate]
      have hmsg : kaneWilliamsMessage n k ℓ (Fin.appendEquiv n (k * ℓ) (x, z')) = x := by
        funext i
        simp [kaneWilliamsMessage, kaneWilliamsMessageIndex, Fin.appendEquiv, Fin.append_left]
      rw [hmsg]
    simp only [agreeIndicator, hFeq, hBeq]
  rw [sum_congr rfl (fun u _ => hcongr u), sum_boole]
  exact hnotbad G ((leafSize_projectBlocks_le σ z' F_T).trans hsize) c

/-- On any terminal state where `F_T.leafSize ≤ L_T` and every block retains a live coordinate,
if `x` does not correlate above `1 / 2 + ε / 4` with any `(G, c)` of leaf size `≤ L_T`, then
`finishUniform` agreement for `x` is at most `1 / 2 + ε / 4`. -/
private theorem finishUniform_agree_le_of_good {n k ℓ L_T : ℕ} {ε : ℝ}
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live : Finset (Fin (k * ℓ))) (y : BitString (k * ℓ))
    (heval : ∀ z : BitString (k * ℓ), (∀ i, i ∉ live → z i = y i) → F_T.eval z = F_x.eval z)
    (hsize : F_T.leafSize ≤ L_T)
    (hblocks : ∀ j : Fin k, (live ∩ blockCoords k ℓ j).Nonempty)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x F_x) live y ≤ 1 / 2 + ε / 4 := by
  classical
  -- Step 1: pick one live representative coordinate `σ j` from each parity block.
  have hslot : ∀ j : Fin k, ∃ t : Fin ℓ, finProdFinEquiv (j, t) ∈ live := by
    intro j
    obtain ⟨v, hv⟩ := hblocks j
    obtain ⟨hvl, hvi⟩ := mem_inter.mp hv
    obtain ⟨t, _, rfl⟩ := mem_image.mp hvi
    exact ⟨t, hvl⟩
  let σ : Fin k → Fin ℓ := fun j => (hslot j).choose
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  let Sσ : Finset (Fin (k * ℓ)) := Finset.univ.image emb
  have hSσ_sub : Sσ ⊆ live := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (hslot j).choose_spec
  have hSσ_card : Sσ.card = k := by
    rw [card_image_of_injective _ hemb_inj, card_univ, Fintype.card_fin]
  -- Step 2: factor the cylinder average over `live \ Sσ` and bound each inner `BitString k` fiber.
  let y0 : BitString (k * ℓ) := zeroOn Sσ y
  let Cyl' := Finset.univ.filter (fun z' : BitString (k * ℓ) => ∀ i, i ∉ live \ Sσ → z' i = y0 i)
  have hCyl'_card : (#Cyl' : ℝ) = (2 : ℝ) ^ (live \ Sσ).card := card_cylinder (live \ Sσ) y0
  have hcard_eq : (live \ Sσ).card + k = live.card := by
    rw [card_sdiff_of_subset hSσ_sub, hSσ_card]
    have := card_le_card hSσ_sub
    rw [hSσ_card] at this
    omega
  simp only [finishUniform]
  rw [sum_cylinder_eq_sum_embedUpdate emb hemb_inj live hSσ_sub y]
  calc (1 / (2 : ℝ) ^ live.card) * ∑ z' ∈ Cyl', ∑ u : BitString k,
          agreeIndicator r_rows x F_x (embedUpdate emb z' u)
      ≤ (1 / (2 : ℝ) ^ live.card) * ∑ _z' ∈ Cyl', ((1 / 2 + ε / 4) * (2 : ℝ) ^ k) := by
        gcongr with z' hz'
        exact sum_embedUpdate_agree_le r_rows x F_x F_T live y σ hSσ_sub heval hsize hnotbad
          (mem_filter.mp hz').2
    _ = (1 / (2 : ℝ) ^ live.card) * ((#Cyl' : ℝ) * ((1 / 2 + ε / 4) * (2 : ℝ) ^ k)) := by
        rw [sum_const, nsmul_eq_mul]
    _ = (1 / (2 : ℝ) ^ live.card) * ((2 : ℝ) ^ (live \ Sσ).card * (2 : ℝ) ^ k) *
          (1 / 2 + ε / 4) := by
        rw [hCyl'_card]
        ring
    _ = (1 / (2 : ℝ) ^ live.card) * (2 : ℝ) ^ live.card * (1 / 2 + ε / 4) := by
        rw [← pow_add, hcard_eq]
    _ = 1 / 2 + ε / 4 := by
        have : (2 : ℝ) ^ live.card ≠ 0 := by positivity
        field_simp

/-- Johnson list-decoding bound for agreement with shifted small-bias rows: for `3 ≤ r`,
`δ = (1 / 2) ^ (7 * r)`, and `ε = (1 / 2) ^ (3 * r)`, at most `2 ^ (6 * r + 3)` messages `x`
agree with `u ↦ g u` along `u ↦ r_rows (u + c) ⬝ᵥ x` on at least a `1 / 2 + ε / 4` fraction. -/
private theorem card_johnson_agree_le {n k r : ℕ} (hr : 3 ≤ r)
    {r_rows : BitString k → BitString n}
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString k)).map r_rows))
    (g : BooleanFunction k) (c : BitString k) :
    (#{x : BitString n |
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ k ≤
          (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} : ℝ) ≤
      (2 : ℝ) ^ (6 * r + 3) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let δ : ℝ := (1 / 2 : ℝ) ^ (7 * r)
  let T : BitString k → Bool := fun u => g (u + c)
  -- Step 1: reduce agreement of `g` with `r_rows (u + c) ⬝ᵥ x` to sign correlation with `r_rows`.
  have hsub : Finset.univ.filter (fun x : BitString n =>
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) ⊆
      Finset.univ.filter (fun x : BitString n =>
        (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
          |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|) := by
    intro x hx
    have hag := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcard_k : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by
      simp [BitString]
    have hsum_eq : ∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x) =
        2 * (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) - (2 : ℝ) ^ k := by
      have hshift : ∑ u : BitString k, signVal (g (u + c)) * signVal (r_rows u ⬝ᵥ x) =
          ∑ u : BitString k, signVal (g u) * signVal (r_rows (u + c) ⬝ᵥ x) := by
        have hcc : c + c = 0 := funext fun i => BooleanRing.add_self (c i)
        refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun u => ?_
        change signVal (g (u + c)) * signVal (r_rows u ⬝ᵥ x) =
          signVal (g (u + c)) * signVal (r_rows (u + c + c) ⬝ᵥ x)
        rw [add_assoc, hcc, add_zero]
      dsimp only [T]
      rw [hshift, BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub, hcard_k]
    rw [hcard_k, hsum_eq]
    exact le_trans (by linarith) (le_abs_self _)
  -- Step 2: apply the small-bias Johnson bound and bound `(ε / 2) ^ 2 - δ ≥ 2 ^ (-(6 * r + 3))`.
  have hεhalf : (0 : ℝ) ≤ ε / 2 := by positivity
  have hjohnson := BitString.card_le_abs_sum_signVal_mul_signVal_dotProduct_mul_le
    (hδ := by positivity) (hγ := hεhalf) hrows T
  have hgap : (1 / 2 : ℝ) ^ (6 * r + 3) ≤ (ε / 2) ^ 2 - δ := by
    have hsq : ((1 / 2 : ℝ) ^ (3 * r)) ^ 2 = (1 / 2 : ℝ) ^ (6 * r) := by
      rw [← pow_mul]
      congr 1
      ring
    have h1 : (ε / 2) ^ 2 = 2 * (1 / 2 : ℝ) ^ (6 * r + 3) := by
      calc (ε / 2) ^ 2 = ((1 / 2 : ℝ) ^ (3 * r)) ^ 2 * (1 / 4) := by
            simp only [ε]
            ring
        _ = 2 * ((1 / 2 : ℝ) ^ (6 * r) * (1 / 2 : ℝ) ^ 3) := by
            rw [hsq]
            ring
        _ = 2 * (1 / 2 : ℝ) ^ (6 * r + 3) := by rw [← pow_add]
    have h2 : δ ≤ (1 / 2 : ℝ) ^ (6 * r + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hle1 : (#{x : BitString n |
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} :
        ℝ) * (1 / 2 : ℝ) ^ (6 * r + 3) ≤ 1 := by
    calc _ ≤ (#{x : BitString n |
            (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
              |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|} : ℝ) *
            ((ε / 2) ^ 2 - δ) :=
          mul_le_mul (by exact_mod_cast card_le_card hsub) hgap (by positivity) (Nat.cast_nonneg _)
      _ ≤ 1 := hjohnson
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at hle1
  simpa only [one_mul] using hle1

private theorem card_badMessages_lt {n r L_T : ℕ} (hr : 3 ≤ r)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n)
    (BadX : Finset (BitString n))
    (hBadX : ∀ x ∈ BadX, ∃ G : DMFormula (16 * r), G.leafSize ≤ L_T ∧ ∃ c : BitString (16 * r),
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ (16 * r) ≤
        (#{u : BitString (16 * r) | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) :
    (#BadX : ℝ) < ((1 / 2 : ℝ) ^ (3 * r) / 2) * (2 : ℝ) ^ n := by
  classical
  let k := 16 * r
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let Pool : Finset (BooleanFunction k) :=
    Finset.univ.filter (fun g : BooleanFunction k =>
      ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ G.eval = g)
  let BadFor : BooleanFunction k → BitString k → Finset (BitString n) := fun g c =>
    Finset.univ.filter (fun x : BitString n =>
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ))
  have hsub : BadX ⊆ (Pool ×ˢ (Finset.univ : Finset (BitString k))).biUnion
      (fun gc => BadFor gc.1 gc.2) := by
    intro x hx
    obtain ⟨G, hGL, c, hc⟩ := hBadX x hx
    exact mem_biUnion.mpr ⟨(G.eval, c),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, G, hGL, rfl⟩, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have hPoolR : (#Pool : ℝ) ≤ (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) := by
    exact_mod_cast card_dmFormula_eval_le k L_T Pool (fun _ hg => (mem_filter.mp hg).2)
  have hbi : (#BadX : ℝ) ≤
      ∑ gc ∈ Pool ×ˢ (Finset.univ : Finset (BitString k)), (#(BadFor gc.1 gc.2) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hpow_lt : (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hcount
  have hcomb : (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) * (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * r + 3) =
      (ε / 2) * (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) := by
    simp only [ε, one_div_pow, div_eq_mul_inv]
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
    congr 1
    omega
  calc (#BadX : ℝ) ≤ ∑ _gc ∈ Pool ×ˢ (Finset.univ : Finset (BitString k)), (2 : ℝ) ^ (6 * r + 3) :=
        hbi.trans (sum_le_sum fun gc _ => card_johnson_agree_le hr hrows gc.1 gc.2)
    _ = ((#Pool : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (6 * r + 3) := by
        rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring
    _ ≤ ((2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (6 * r + 3) := by
        gcongr
    _ = (ε / 2) * (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) := hcomb
    _ < (ε / 2) * (2 : ℝ) ^ n := by gcongr

/-! ### Per-message potential bound and finite correlation theorem -/

private theorem finishUniform_le_potentials {n k ℓ L₀ M K_live L_T H_max : ℕ} {ε lam γ : ℝ}
    (hK : 1 ≤ K_live) (hLT : 1 ≤ L_T) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live_T : Finset (Fin (k * ℓ))) (y_T : BitString (k * ℓ))
    (H_T : ℕ) (hinv : AdaptiveStateInv L₀ M K_live F_x F_T live_T y_T H_T)
    (hstop : live_T.card ≤ 2 * K_live)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x F_x) live_T y_T ≤
      (1 / 2 + ε / 4) +
        ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ * shrinkPot lam γ F_T live_T +
        ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) live_T H_T := by
  let cShrink : ℝ := ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
  have hden : 0 < (L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ) := by
    have : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcard_eq : live_T.card = 2 * K_live := le_antisymm hstop hinv.two_mul_le_card
  have hfu_le1 : finishUniform (agreeIndicator r_rows x F_x) live_T y_T ≤ 1 :=
    finishUniform_le_one (fun z => by
      simp only [agreeIndicator]
      split_ifs <;> norm_num) live_T y_T
  have hsp_nn : 0 ≤ cShrink * shrinkPot lam γ F_T live_T :=
    mul_nonneg (inv_nonneg.mpr hden.le) (shrinkPot_nonneg lam γ F_T live_T)
  have hbp_nn : ∀ j : Fin k, 0 ≤ blockPot H_max K_live (blockCoords k ℓ j) live_T H_T := fun j => by
    simp only [blockPot, hcard_eq]
    have hhalf : 0 ≤ 1 - (K_live : ℝ) / ((2 * K_live : ℕ) : ℝ) := by
      have hKp : (0 : ℝ) < ((2 * K_live : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [sub_nonneg, div_le_one hKp]
      exact_mod_cast (show K_live ≤ 2 * K_live by omega)
    exact mul_nonneg (by positivity) (pow_nonneg hhalf _)
  have hsum_bp_nn : 0 ≤ ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) live_T H_T :=
    sum_nonneg fun j _ => hbp_nn j
  -- Case split on whether the leaf shrunk to `≤ L_T` and preserved every parity block.
  by_cases hsize : F_T.leafSize ≤ L_T
  · by_cases hall : ∀ j : Fin k, (live_T ∩ blockCoords k ℓ j).Nonempty
    · have hgood := finishUniform_agree_le_of_good r_rows x F_x F_T live_T y_T
        hinv.eval_eq hsize hall hnotbad
      linarith
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hbp1 : 1 ≤ blockPot H_max K_live (blockCoords k ℓ j₀) live_T H_T := by
        simp only [blockPot, hj₀, card_empty, pow_zero, mul_one]
        exact one_le_pow₀ (by norm_num)
      have hsum1 : 1 ≤ ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) live_T H_T :=
        hbp1.trans (single_le_sum (fun j _ => hbp_nn j) (mem_univ j₀))
      linarith
  · have hF2 : ¬ F_T.leafSize ≤ 1 := by omega
    have hsp1 : 1 ≤ cShrink * shrinkPot lam γ F_T live_T := by
      simp only [shrinkPot, hF2, ↓reduceIte, hcard_eq, cShrink]
      have hLTle : (L_T : ℝ) ^ lam ≤ (F_T.leafSize : ℝ) ^ lam :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hlam.le
      rw [inv_mul_eq_div, one_le_div hden]
      gcongr
    linarith

private theorem sum_adaptiveExpect_blockPot_le {k ℓ L₀ M K_live : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hK2 : 2 * K_live ≤ k * ℓ) {F_x : DMFormula (k * ℓ)}
    (hinv0 : AdaptiveStateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0) :
    ∑ j : Fin k,
      adaptiveExpect M K_live
        (fun _ l' _ H' => blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live (blockCoords k ℓ j) l' H')
        F_x Finset.univ (fun _ => false) 0 ≤
      (k : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log L₀⌉₊ * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
  set H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
  have h1 : ∀ j : Fin k,
      blockPot H_max K_live (blockCoords k ℓ j) Finset.univ 0 ≤
        (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
    intro j
    have hblk_card : (Finset.univ ∩ blockCoords k ℓ j).card = ℓ := by
      rw [univ_inter, card_blockCoords]
    simp only [blockPot, Nat.sub_zero, hblk_card, card_univ, Fintype.card_fin]
    have hNy_pos : (0 : ℝ) < ((k * ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hℓ)
    have h1sub_nn : 0 ≤ 1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hNy_pos]
      exact_mod_cast (show K_live ≤ k * ℓ by omega)
    have h1sub_exp :
        1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ) ≤ Real.exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))]
    have hpow_exp :
        (1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)) ^ ℓ ≤ Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
      calc (1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)) ^ ℓ
          ≤ (Real.exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))) ^ ℓ :=
            pow_le_pow_left₀ h1sub_nn h1sub_exp ℓ
        _ = Real.exp ((ℓ : ℝ) * (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))) :=
            (Real.exp_natCast_mul ℓ _).symm
        _ = Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
            congr 1
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
            have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
            push_cast
            field_simp
    exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)
  calc ∑ j : Fin k,
        adaptiveExpect M K_live (fun _ l' _ H' => blockPot H_max K_live (blockCoords k ℓ j) l' H')
          F_x Finset.univ (fun _ => false) 0
      ≤ ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) Finset.univ 0 :=
        sum_le_sum fun j _ => adaptiveExpect_blockPot_le (blockCoords k ℓ j) hinv0
    _ ≤ ∑ _j : Fin k, ((2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ)))) :=
        sum_le_sum fun j _ => h1 j
    _ = (k : ℝ) * (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem finishUniform_agree_le_of_good_msg {n k ℓ M K_live L_T : ℕ} {ε₀ ε : ℝ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hM : 2 ≤ M) (hK : 1 ≤ K_live) (hK2 : 2 * K_live ≤ k * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2) (hε : 0 ≤ ε)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ)) (hLT : 1 ≤ L_T)
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (hblock :
      (k : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / (k : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (x : BitString n)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x (substPrefix x F)) Finset.univ (fun _ => false) ≤
      1 / 2 + ε / 2 := by
  let L₀ := max F.leafSize 2
  let H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
  let lam : ℝ := ε₀ * (M : ℝ)
  let γ : ℝ := (3 / 2 : ℝ) * (1 - ε₀) * lam
  have hL₀2 : 2 ≤ L₀ := le_max_right _ _
  have hlam : 0 < lam := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  have h1e : 0 < 1 - ε₀ := by linarith
  let F_x := substPrefix x F
  let cShrink : ℝ := ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
  have hL₀pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega)
  have hLTpos : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNypos : (0 : ℝ) < ((k * ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcShrink_pos : 0 < cShrink := by positivity
  -- Step 1: take `adaptiveExpect` of the pointwise terminal potential inequality.
  have hinv0 : AdaptiveStateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0 :=
    AdaptiveStateInv.init hK2 F_x ((leafSize_substPrefix_le x F).trans (le_max_left _ _))
  have hE_mono := adaptiveExpect_mono_on
    (fun F_T live_T y_T H_T hinv hstop =>
      finishUniform_le_potentials (H_max := H_max) (γ := γ) hK hLT hε hlam r_rows x F_x F_T
        live_T y_T H_T hinv hstop hnotbad)
    hinv0
  rw [adaptiveExpect_finishUniform, adaptiveExpect_add, adaptiveExpect_add, adaptiveExpect_const,
    adaptiveExpect_const_mul, adaptiveExpect_sum] at hE_mono
  -- Step 2: discharge the shrinkage and block-survival expectations via the two supermartingales.
  have hE_shrink := adaptiveExpect_shrinkPot_le hε₀0.le (by linarith) hheavy_cond
    (y := fun _ => false) (H := 0) hinv0.occ_eq_zero
  have hsp_le : shrinkPot lam γ F_x Finset.univ ≤
      (L₀ : ℝ) ^ lam * ((k * ℓ + 1 : ℕ) : ℝ) ^ (-γ) := by
    simp only [shrinkPot, card_univ, Fintype.card_fin]
    split_ifs
    · positivity
    · have hF_le : (F_x.leafSize : ℝ) ≤ L₀ :=
        Nat.cast_le.mpr ((leafSize_substPrefix_le x F).trans (le_max_left _ _))
      gcongr
  have hshrink_val : cShrink * shrinkPot lam γ F_x Finset.univ ≤ (1 / 8 : ℝ) * ε := by
    calc cShrink * shrinkPot lam γ F_x Finset.univ
        ≤ cShrink * ((L₀ : ℝ) ^ lam * ((k * ℓ + 1 : ℕ) : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hsp_le hcShrink_pos.le
      _ = ((L₀ : ℝ) / (L_T : ℝ)) ^ lam *
            (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^ γ := by
          real_log [cShrink]
      _ ≤ (1 / 8 : ℝ) * ε := hshrink
  have hE_block := (sum_adaptiveExpect_blockPot_le hk hℓ hK2 hinv0).trans hblock
  have hE_shrink' := (mul_le_mul_of_nonneg_left hE_shrink hcShrink_pos.le).trans hshrink_val
  linarith

private theorem card_agree_eq_sum_finishUniform {n k ℓ : ℕ}
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ)) :
    (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ x : BitString n,
        (2 : ℝ) ^ (k * ℓ) *
          finishUniform (agreeIndicator r_rows x (substPrefix x F))
            Finset.univ (fun _ => false) := by
  classical
  have h1 : (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ w : BitString (n + k * ℓ),
        if F.eval w = kaneWilliamsB r_rows ℓ w then (1 : ℝ) else 0 := by
    rw [sum_boole]
  rw [h1]
  have h2 : ∑ w : BitString (n + k * ℓ),
        (if F.eval w = kaneWilliamsB r_rows ℓ w then (1 : ℝ) else 0) =
      ∑ p : BitString n × BitString (k * ℓ),
        if F.eval (Fin.appendEquiv n (k * ℓ) p) =
            kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) p) then (1 : ℝ) else 0 := by
    symm
    exact Fintype.sum_equiv (Fin.appendEquiv n (k * ℓ)) _ _ (fun _ => rfl)
  rw [h2, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [finishUniform, agreeIndicator, card_univ, Fintype.card_fin, mem_univ,
    not_true_eq_false, IsEmpty.forall_iff, implies_true, filter_true]
  have hpow : (2 : ℝ) ^ (k * ℓ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hpow, one_mul]
  exact sum_congr rfl fun z _ => by rw [eval_substPrefix]

/-- **Finite adaptive-shrinkage correlation bound on `kaneWilliamsB`**: combines the shrinkage
supermartingale, the block-survival convexity supermartingale, prefix-free Polish counting, and
small-bias Johnson list-decoding into a single explicit-parameter upper bound on agreement
([KomargodskiRaz2013]). -/
theorem card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage
    {n r ℓ M K_live L_T : ℕ} {ε₀ : ℝ}
    (hr : 3 ≤ r) (hM : 2 ≤ M)
    (hK2 : 2 * K_live ≤ 16 * r * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    (hLT : 1 ≤ L_T)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (F : DMFormula (n + 16 * r * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((16 * r * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hblock :
      ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / ((16 * r : ℕ) : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n) :
    (#{w : BitString (n + 16 * r * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) <
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + 16 * r * ℓ) := by
  classical
  have hK : 1 ≤ K_live := by
    have hMR : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
    have : 1 < 2 * K_live := by
      exact_mod_cast (show (1 : ℝ) < ((2 * K_live : ℕ) : ℝ) by nlinarith)
    omega
  have hℓ : 1 ≤ ℓ := by
    by_contra hℓ0
    have : ℓ = 0 := by omega
    subst this
    simp at hK2
    omega
  let k := 16 * r
  let N_y := k * ℓ
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  -- Step 1: bound the set `BadX` of messages correlating with some small formula and parity shift.
  let BadX : Finset (BitString n) := Finset.univ.filter fun x : BitString n =>
    ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ ∃ c : BitString k,
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤
        (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)
  have hBadX_lt : (#BadX : ℝ) < (ε / 2) * (2 : ℝ) ^ n :=
    card_badMessages_lt hr r_rows hrows hcount BadX fun _ hx => (mem_filter.mp hx).2
  -- Step 2: bound per-message agreement by `1 / 2 + ε / 2` on good messages and `1` on `BadX`.
  have hper_x : ∀ x : BitString n,
      finishUniform (agreeIndicator r_rows x (substPrefix x F)) Finset.univ (fun _ => false) ≤
        (1 / 2 + ε / 2) + if x ∈ BadX then (1 : ℝ) else 0 := fun x => by
    by_cases hx : x ∈ BadX
    · simp only [hx, ↓reduceIte]
      have hfu1 := finishUniform_le_one (m := N_y)
        (f := agreeIndicator r_rows x (substPrefix x F))
        (fun z => by
          simp only [agreeIndicator]
          split_ifs <;> norm_num) Finset.univ (fun _ => false)
      linarith [show (0 : ℝ) ≤ 1 / 2 + ε / 2 by positivity]
    · simp only [hx, ↓reduceIte, add_zero]
      refine finishUniform_agree_le_of_good_msg (by omega) hℓ hM hK hK2 hε₀0 hε₀1 (by positivity)
        hheavy_cond hLT r_rows F hshrink hblock x fun G hGL c => ?_
      by_contra hcon
      push Not at hcon
      exact hx (mem_filter.mpr ⟨mem_univ _, G, hGL, c, hcon.le⟩)
  -- Step 3: average over all messages `x : BitString n`.
  rw [card_agree_eq_sum_finishUniform]
  calc ∑ x : BitString n, (2 : ℝ) ^ N_y *
          finishUniform (agreeIndicator r_rows x (substPrefix x F)) Finset.univ (fun _ => false)
      ≤ ∑ x : BitString n, (2 : ℝ) ^ N_y *
          ((1 / 2 + ε / 2) + if x ∈ BadX then (1 : ℝ) else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (by positivity)
    _ = (2 : ℝ) ^ N_y * ((1 / 2 + ε / 2) * (2 : ℝ) ^ n + (#BadX : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sum_boole,
          filter_mem_eq_inter, univ_inter]
        push_cast
        ring
    _ < (2 : ℝ) ^ N_y * ((1 / 2 + ε / 2) * (2 : ℝ) ^ n + (ε / 2) * (2 : ℝ) ^ n) := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N_y := by positivity
        gcongr
    _ = (1 / 2 + ε) * (2 : ℝ) ^ (n + N_y) := by
        rw [pow_add]
        ring

end Cslib.Circuits.Boolean
