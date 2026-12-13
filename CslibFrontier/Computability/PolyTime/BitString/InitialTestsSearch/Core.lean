/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.ParityTestBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Lemma 6.1 parameter schedule and streaming `IndexFold` search combinators

Core integer parameter schedule and generic streaming `Cslib.GenericRAM.IndexFold.run` combinators
underlying `CslibFrontier/Computability/PolyTime/BitString/InitialTestsSearch.lean` for Lemma 6.1
of [OpenAI2026ETH] (§6.1, pp. 40–42):

* **Parameter schedule**: `dG`, `ellG`, `qG`, `cG`, `hDist`, `biasDen`, together with their
  arithmetic bounds and unary polynomial-time certificates.
* **Streaming nonzero-index check** (`AllIdxState`, `encAllIdxState`, `allPositiveIndices`):
  verifies a Boolean predicate across all `1 ≤ i < 2 ^ width` in `2 ^ width + 1` steps and
  polynomial working space (`allPositiveIndices_cert`).
* **Sequential matrix search** (`SearchPay`, `encSearchPay`, `SearchState`, `encSearchState`,
  `searchMatrix`): scans candidate binary matrices via `IndexFold.run` and returns the first
  passing candidate (`searchMatrix_sound`, `searchMatrix_cert`).

## Main definitions

* `Cslib.Complexity.InitialTestsSearch.dG`, `ellG`, `qG`, `cG`, `hDist`, `biasDen`.
* `Cslib.Complexity.InitialTestsSearch.AllIdxState`, `encAllIdxState`, `allPositiveIndices`.
* `Cslib.Complexity.InitialTestsSearch.SearchPay`, `encSearchPay`, `SearchState`,
  `encSearchState`, `searchMatrixStep`, `searchMatrix`.

## Main results

* `Cslib.Complexity.InitialTestsSearch.le_qG_mul_dG`, `qG_mul_dG_lt_two_mul`,
  `two_mul_qG_mul_cG_le_three_mul`, `dG_le_hDist_succ_mul`.
* `Cslib.Complexity.InitialTestsSearch.allPositiveIndices_eq_true_iff`,
  `allPositiveIndices_lowBits_eq_true_iff`, `allPositiveIndices_cert`.
* `Cslib.Complexity.InitialTestsSearch.searchMatrix_sound`, `searchMatrix_cert`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1
-/

public section

namespace Cslib.Complexity.InitialTestsSearch

open Finset Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Lemma 6.1 integer parameter schedule -/

private abbrev mu (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Cayley degree `d_G = min(m, D₀)` (`D₀ = initialRowWeightBound B m`) of [OpenAI2026ETH],
Lemma 6.1. -/
@[expose] def dG (m B : ℕ) : ℕ := min m (initialRowWeightBound B m)

/-- Cube dimension `ℓ_G = ⌈log₂ ⌈m / d_G⌉⌉` of [OpenAI2026ETH], Lemma 6.1 (`0` if `d_G = 0`). -/
@[expose] def ellG (m B : ℕ) : ℕ := Nat.clog 2 ((m + dG m B - 1) / dG m B)

/-- Vertex-side size `q_G = 2 ^ ℓ_G` of the double cover in [OpenAI2026ETH], Lemma 6.1. -/
@[expose] def qG (m B : ℕ) : ℕ := 2 ^ ellG m B

/-- Local parity-check row count `c_G = ⌈d_G / (8 B)⌉` of [OpenAI2026ETH], Lemma 6.1
(`0` if `B = 0`). -/
@[expose] def cG (m B : ℕ) : ℕ := (dG m B + 8 * B - 1) / (8 * B)

/-- Maximum rejected weight `h = ⌈d_G / (100 B μ)⌉ - 1` for the local code of Lemma 6.1
(`0` if `d_G = 0` or `B = 0`). -/
@[expose] def hDist (m B : ℕ) : ℕ :=
  (dG m B + 100 * B * (Nat.log 2 m + 1) - 1) / (100 * B * (Nat.log 2 m + 1)) - 1

/-- Reciprocal bias denominator `200 B μ` (`ε = 1 / biasDen m B`) in [OpenAI2026ETH], (6.2). -/
@[expose] def biasDen (m B : ℕ) : ℕ := 200 * B * (Nat.log 2 m + 1)

theorem dG_pos {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : 0 < dG m B := by
  unfold dG initialRowWeightBound
  exact Nat.lt_min.2 ⟨hm, by positivity⟩

theorem le_qG_mul_dG {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : m ≤ qG m B * dG m B :=
  (Nat.le_ceilDiv_mul (dG_pos hm hB)).trans <| by
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem qG_mul_dG_lt_two_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : qG m B * dG m B < 2 * m := by
  have hd := dG_pos hm hB
  set k := (m + dG m B - 1) / dG m B
  rcases le_or_gt k 1 with hk | hk
  · have h0 : ellG m B = 0 := Nat.clog_of_right_le_one hk 2
    have : dG m B ≤ m := Nat.min_le_left _ _
    simp only [qG, h0, pow_zero, one_mul]
    omega
  · have hell : 0 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide)).2 hk
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := (Nat.lt_clog_iff_pow_lt (by decide)).1 (by omega)
    have hle := (Nat.mul_le_mul_left _ hlt).trans (Nat.mul_div_le (m + dG m B - 1) (dG m B))
    have hq : qG m B * dG m B = 2 * (dG m B * 2 ^ (Nat.clog 2 k - 1)) := by
      change 2 ^ Nat.clog 2 k * dG m B = _
      conv_lhs => rw [← Nat.sub_add_cancel hell, Nat.pow_succ]
      ring
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one] at hle
    omega

theorem qG_lt_two_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : qG m B < 2 * m :=
  (Nat.le_mul_of_pos_right _ (dG_pos hm hB)).trans_lt (qG_mul_dG_lt_two_mul hm hB)

theorem qG_le_two_mul_add_one (m B : ℕ) : qG m B ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [qG, ellG, dG, Nat.zero_min]
    decide
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp only [qG, ellG, dG, initialRowWeightBound, sq, mul_zero, zero_mul, Nat.min_zero,
      Nat.div_zero]
    change 1 ≤ 2 * m + 1
    omega
  have := qG_lt_two_mul hm hB
  omega

/-- Whenever the cube dimension `ellG m B` is positive, `dG m B` attains `initialRowWeightBound`. -/
theorem dG_eq_of_ellG_pos {m B : ℕ} (hpos : 0 < ellG m B) :
    dG m B = initialRowWeightBound B m := by
  by_contra hne
  have hd : dG m B = m := Nat.min_eq_left (by unfold dG at hne; omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ellG, hd] at hpos
    exact absurd hpos (by decide)
  have hdiv : (m + m - 1) / m ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
  have h0 : ellG m B = 0 := by
    unfold ellG
    rw [hd]
    exact Nat.clog_of_right_le_one hdiv 2
  omega

/-- The cube dimension `ellG m B` is bounded by `Nat.log 2 m + 1`. -/
theorem ellG_le_log_add_one (m B : ℕ) : ellG m B ≤ Nat.log 2 m + 1 := by
  rw [ellG, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dG, Nat.zero_min, add_zero, Nat.zero_sub, Nat.div_zero, Nat.zero_le]
  rcases Nat.eq_zero_or_pos (dG m B) with hd | hd
  · simp only [hd, Nat.div_zero, Nat.zero_le]
  refine ((Nat.div_le_iff_le_mul_add_pred hd).2 ?_).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have := Nat.le_mul_of_pos_left m hd
  omega

/-- The local check-row count `cG m B` is at most `dG m B + 1`. -/
theorem cG_le_dG_add_one (m B : ℕ) : cG m B ≤ dG m B + 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp only [cG, mul_zero, Nat.div_zero, Nat.zero_le]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < 8 * B)).2
    ((Nat.sub_le _ _).trans_lt ?_))
  have := Nat.le_mul_of_pos_right (dG m B) (by omega : 0 < 8 * B)
  have : (dG m B + 1 + 1) * (8 * B) = dG m B * (8 * B) + 16 * B := by ring
  change dG m B + 8 * B < (dG m B + 1 + 1) * (8 * B)
  omega

theorem two_mul_qG_mul_cG_le_three_mul {n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hmn : m ≤ B * n) : 2 * qG m B * cG m B ≤ 3 * n := by
  have hmul : 8 * B * cG m B ≤ dG m B + 8 * B - 1 := Nat.mul_div_le _ (8 * B)
  have hBn : B ≤ B * n := Nat.le_mul_of_pos_right B hn
  rcases Nat.eq_zero_or_pos (ellG m B) with h0 | hpos
  · have hq : qG m B = 1 := by simp only [qG, h0, pow_zero]
    have h1 := le_qG_mul_dG hm hB
    have h2 : dG m B ≤ m := Nat.min_le_left _ _
    have hd : dG m B = m := by
      rw [hq, one_mul] at h1
      omega
    rw [hq, mul_one]
    rw [hd] at hmul
    have : B * (8 * cG m B) = 8 * B * cG m B := by ring
    have : B * (12 * n) = 12 * (B * n) := by ring
    have := Nat.lt_of_mul_lt_mul_left (by omega : B * (8 * cG m B) < B * (12 * n))
    omega
  · have h8_le_dG : 8 * B ≤ dG m B := by
      rw [dG_eq_of_ellG_pos hpos, initialRowWeightBound]
      have := Nat.mul_le_mul_left (320000 * B)
        (Nat.mul_pos hB (by positivity : 0 < (Nat.log 2 m + 1) ^ 3))
      have : 320000 * B * (B * (Nat.log 2 m + 1) ^ 3) =
        320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 := by ring
      omega
    have : B * (4 * (2 * qG m B * cG m B)) = qG m B * (8 * B * cG m B) := by ring
    have := Nat.mul_le_mul_left (qG m B) (by omega : 8 * B * cG m B ≤ 2 * dG m B)
    have : qG m B * (2 * dG m B) = 2 * (qG m B * dG m B) := by ring
    have := qG_mul_dG_lt_two_mul hm hB
    have : B * (4 * (3 * n)) = 12 * (B * n) := by ring
    have : B * (4 * (2 * qG m B * cG m B)) < B * (4 * (3 * n)) := by omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega

/-- For `1 ≤ m, B`, `hDist m B + 1` equals the ceiling quotient `⌈dG m B / (100 B μ)⌉`. -/
theorem hDist_succ_eq {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    hDist m B + 1 = (dG m B + 100 * B * (Nat.log 2 m + 1) - 1) / (100 * B * (Nat.log 2 m + 1)) := by
  have hd : 1 ≤ dG m B := dG_pos hm hB
  have hM : 0 < 100 * B * mu m := by positivity
  have h1 : 1 * (100 * B * mu m) ≤ dG m B + 100 * B * mu m - 1 := by omega
  have := (Nat.le_div_iff_mul_le hM).2 h1
  unfold hDist
  dsimp only [mu] at *
  omega

theorem dG_le_hDist_succ_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    dG m B ≤ (hDist m B + 1) * (100 * B * (Nat.log 2 m + 1)) := by
  rw [hDist_succ_eq hm hB, ← Nat.ceilDiv_eq_add_pred_div]
  exact Nat.le_ceilDiv_mul (by positivity)

section
variable {α : Type} {e : α ↪ List Bool} {m B : α → ℕ}
  (hm : ComputableInPolyTime m e encUnary) (hB : ComputableInPolyTime B e encUnary)
include hm hB

@[fun_prop] theorem greedyRowListLength_polyTime :
    ComputableInPolyTime (fun a => greedyRowListLength (B a) (m a)) e encUnary := by
  polytime [greedyRowListLength]

@[fun_prop] theorem initialRowWeightBound_polyTime :
    ComputableInPolyTime (fun a => initialRowWeightBound (B a) (m a)) e encUnary := by
  polytime [initialRowWeightBound]

@[fun_prop] theorem dG_polyTime : ComputableInPolyTime (fun a => dG (m a) (B a)) e encUnary :=
  unary_min' hm (initialRowWeightBound_polyTime hm hB)

@[fun_prop] theorem ellG_polyTime :
    ComputableInPolyTime (fun a => ellG (m a) (B a)) e encUnary := by
  polytime [ellG]

@[fun_prop] theorem qG_polyTime : ComputableInPolyTime (fun a => qG (m a) (B a)) e encUnary :=
  unary_pow_clog_const (by polytime) 2 2

@[fun_prop] theorem cG_polyTime : ComputableInPolyTime (fun a => cG (m a) (B a)) e encUnary := by
  polytime [cG]

@[fun_prop] theorem hDist_polyTime :
    ComputableInPolyTime (fun a => hDist (m a) (B a)) e encUnary := by
  polytime [hDist]

@[fun_prop] theorem biasDen_polyTime :
    ComputableInPolyTime (fun a => biasDen (m a) (B a)) e encUnary := by
  polytime [biasDen]
end

/-! ### Streaming `IndexFold` and matrix-search combinators -/

private theorem equivFin_symm_eq_zero_iff {width : ℕ} (k : Fin (2 ^ width)) :
    (equivFin width).symm k = 0 ↔ k.val = 0 := by
  rw [Equiv.symm_apply_eq, Fin.ext_iff, show (0 : BitString width) = fun _ => false from rfl,
    val_equivFin_false]

private theorem length_encList_listRows (count width : ℕ) (word : List Bool) :
    (encList encBits (listRows count width word)).length = count * (2 * width + 1) := by
  simp only [length_encList, listRows, List.map_map, Function.comp_def, encBits_apply,
    length_listRow, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- Loop state `(ctx, ok)` for streaming `allPositiveIndices` checks. -/
structure AllIdxState (γ : Type) where
  /-- Fixed query context carried across iterations. -/
  ctx : γ
  /-- Running conjunction of test outcomes for nonzero indices seen so far. -/
  ok : Bool

section
variable {γ : Type}

/-- Bit-for-bit encoding of `AllIdxState γ` matching `encProd encCtx encBool`: framed `encCtx`
context, then `encBool` flag `ok`. -/
enc_structure encAllIdxState (encCtx : γ ↪ List Bool) : AllIdxState γ where
  ctx : encCtx, ok : encBool

end

/-- Streaming `IndexFold.run` conjunction of `test ctx idx` over all `1 ≤ idx < 2 ^ width`,
starting from `initOk`. -/
@[expose] def allPositiveIndices {γ : Type} (width : ℕ) (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) : Bool :=
  (IndexFold.run
    (fun p : ℕ × AllIdxState γ =>
      ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
    (2 ^ width) ⟨ctx, initOk⟩).2.ok

private theorem run_allIndex_ctx {γ : Type} (test : γ → ℕ → Bool) (n : ℕ) (ctx : γ)
    (initOk : Bool) :
    (IndexFold.run
      (fun p : ℕ × AllIdxState γ =>
        ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
      n ⟨ctx, initOk⟩).2.ctx = ctx := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [IndexFold.run_succ, IndexFold.step, ih]

/-- `allPositiveIndices` holds iff `initOk` holds and `test ctx i` holds for every nonzero
`i < 2 ^ width`. -/
theorem allPositiveIndices_eq_true_iff {γ : Type} (width : ℕ) (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) : allPositiveIndices width ctx initOk test = true ↔
      initOk = true ∧ ∀ i < 2 ^ width, i ≠ 0 → test ctx i = true := by
  suffices ∀ n, (IndexFold.run
      (fun p : ℕ × AllIdxState γ =>
        ⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩)
      n ⟨ctx, initOk⟩).2.ok = true ↔ initOk = true ∧ ∀ i < n, i ≠ 0 → test ctx i = true from
    this (2 ^ width)
  intro n
  induction n with
  | zero => simp only [IndexFold.run_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
  | succ n ih =>
    rw [IndexFold.run_succ]
    simp only [IndexFold.step, IndexFold.run_index, run_allIndex_ctx,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ih]
    refine ⟨fun ⟨⟨hinit, hprev⟩, hlast⟩ => ⟨hinit, fun i hi hne => ?_⟩,
      fun ⟨hinit, hall⟩ => ⟨⟨hinit, fun i hi hne => hall i (Nat.lt_succ_of_lt hi) hne⟩, ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hprev i hlt hne
      · exact hlast.resolve_left hne
    · exact if h0 : n = 0 then Or.inl h0 else Or.inr (hall n (Nat.lt_succ_self n) h0)

/-- `allPositiveIndices` instantiated on `lowBits` tests every nonzero `BitString`. -/
theorem allPositiveIndices_lowBits_eq_true_iff {γ : Type} (widthOf : γ → ℕ) (ctx : γ)
    (initOk : Bool) (test : γ → List Bool → Bool) :
    allPositiveIndices (widthOf ctx) ctx initOk (fun c i => test c (lowBits (widthOf c) i)) =
      true ↔
      initOk = true ∧ ∀ w : BitString (widthOf ctx), w ≠ 0 → test ctx (List.ofFn w) = true := by
  rw [allPositiveIndices_eq_true_iff]
  refine and_congr_right' ⟨fun hall w hw0 => ?_, fun hall idx hidx hne => ?_⟩
  · let k := equivFin (widthOf ctx) w
    have hk0 : k.val ≠ 0 := fun hk => hw0 <| by
      rw [← (equivFin (widthOf ctx)).symm_apply_apply w]
      exact (equivFin_symm_eq_zero_iff k).2 hk
    have htest := hall k.val k.isLt hk0
    rwa [lowBits_eq_ofFn_equivFin_symm _ k, Equiv.symm_apply_apply] at htest
  · let k : Fin (2 ^ widthOf ctx) := ⟨idx, hidx⟩
    have hw0 : (equivFin (widthOf ctx)).symm k ≠ 0 :=
      fun h0 => hne ((equivFin_symm_eq_zero_iff k).1 h0)
    rw [lowBits_eq_ofFn_equivFin_symm _ k]
    exact hall _ hw0

/-- Factor-time, polynomial-space certificate for `allPositiveIndices`. -/
theorem allPositiveIndices_cert {α γ : Type} {encIn : α ↪ List Bool}
    {encCtx : γ ↪ List Bool} {f : α → Bool} (width : α → ℕ) (ctx : α → γ) (initOk : α → Bool)
    (test : γ → ℕ → Bool) (hw : ComputableInPolyTime width encIn encUnary)
    (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hinit : ComputableInPolyTime initOk encIn encBool)
    (htest : ComputableInPolyTime (fun q : γ × ℕ => test q.1 q.2)
      (encProd encCtx encNat) encBool)
    (hf : ∀ a, allPositiveIndices (width a) (ctx a) (initOk a) test = f a) :
    ∃ c : NativeCertificate f encIn encBool,
      c.FactorTimePolySpace (fun a => 2 ^ width a + 1) := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × AllIdxState γ =>
        (⟨p.2.ctx, p.2.ok && (decide (p.1 = 0) || test p.2.ctx p.1)⟩ : AllIdxState γ))
      (encProd encNat (encAllIdxState encCtx)) (encAllIdxState encCtx) := by
    polytime
  refine ⟨_, ((((IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial (by polytime))
    (NativeCertificate.ofPolyTime_isPolynomial
      (by polytime : ComputableInPolyTime (fun a => (⟨ctx a, initOk a⟩ : AllIdxState γ))
        encIn (encAllIdxState encCtx)))
    (.ofPolyTime hbody) (K := fun _ => 1)
    (B := fun a => 2 * (encCtx (ctx a)).length + 2)
    (fun _ => le_rfl) (by growth_poly)
    (fun _ _ _ => le_rfl) fun a j _ => ?_).snd).comp_ofPolyTime
    (fun _ => Nat.succ_pos _) (r := AllIdxState.ok) (by polytime)).mono_const 1
    fun _ => by omega).congr hf⟩
  enc_len [encAllIdxState_apply, encAllIdxStateFields, run_allIndex_ctx test, encBool_apply,
    List.length_singleton]

/-- Running witness payload `(found, best)` for sequential matrix search. -/
structure SearchPay where
  /-- Whether a passing matrix has been found. -/
  found : Bool
  /-- First passing matrix found so far, or the all-`false` fallback matrix. -/
  best : List (List Bool)

/-- Encoding of `SearchPay` matching `encProd encBool (encList encBits)`. -/
enc_structure encSearchPay : SearchPay where
  found : encBool, best : (encList encBits)

/-- Loop state `(query, pay)` for sequential matrix search over a fixed query `query : Q`. -/
structure SearchState (Q : Type) where
  /-- Fixed query parameters carried through the fold. -/
  query : Q
  /-- Current search payload `(found, best)`. -/
  pay : SearchPay

section
variable {Q : Type}

/-- Encoding of `SearchState Q` matching `encProd encQ encSearchPay`. -/
enc_structure encSearchState (encQ : Q ↪ List Bool) : SearchState Q where
  query : encQ, pay : encSearchPay

end

/-- Single iteration step of sequential matrix search over `rowsOf q × colsOf q` binary matrices. -/
@[expose] def searchMatrixStep {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (p : ℕ × SearchState Q) : SearchState Q :=
  let q := p.2.query
  ⟨q, if p.2.pay.found then p.2.pay else
    let cand := listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) p.1)
    if check q cand then ⟨true, cand⟩ else p.2.pay⟩

/-- Sequential `IndexFold.run` search over all `rowsOf q × colsOf q` binary matrices, returning the
first candidate passing `check q` or the all-`false` fallback
`listRows (rowsOf q) (colsOf q) []`. -/
@[expose] def searchMatrix {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (q : Q) : List (List Bool) :=
  (IndexFold.run (searchMatrixStep rowsOf colsOf check) (2 ^ (rowsOf q * colsOf q))
    ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2.pay.best

private theorem run_searchMatrixStep_inv {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (n : ℕ) (q : Q) :
    let out := (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
      ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2
    out.query = q ∧ (∃ w, out.pay.best = listRows (rowsOf q) (colsOf q) w) ∧
      (out.pay.found = true → check q out.pay.best = true) ∧
      ((∃ i < n, check q (listRows (rowsOf q) (colsOf q)
        (lowBits (rowsOf q * colsOf q) i)) = true) → out.pay.found = true) := by
  induction n with
  | zero => exact ⟨rfl, ⟨[], rfl⟩, fun h => Bool.noConfusion h,
      fun ⟨_, hi, _⟩ => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨hq, ⟨w, hw⟩, hsound, hcomp⟩ := ih
    dsimp only
    rw [IndexFold.run_succ]
    set cur := (IndexFold.run (searchMatrixStep rowsOf colsOf check) n
      ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩).2
    have hpair : IndexFold.run (searchMatrixStep rowsOf colsOf check) n
        ⟨q, ⟨false, listRows (rowsOf q) (colsOf q) []⟩⟩ = (n, cur) :=
      Prod.ext (IndexFold.run_index _ _ _) rfl
    rw [hpair]
    dsimp only [IndexFold.step, searchMatrixStep]
    rw [hq]
    refine ⟨rfl, ?_⟩
    cases hfound : cur.pay.found
    · rw [ite_eq_right Bool.false_ne_true]
      set cand := listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) n)
      cases hcand : check q cand
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨⟨w, hw⟩, fun h => Bool.noConfusion (hfound.symm.trans h), fun ⟨i, hi, hok⟩ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (Bool.false_ne_true (hfound.symm.trans (hcomp ⟨i, hlt, hok⟩))).elim
        · exact Bool.noConfusion (hcand.symm.trans hok)
      · rw [ite_eq_left rfl]
        exact ⟨⟨_, rfl⟩, fun _ => hcand, fun _ => rfl⟩
    · rw [ite_eq_left rfl]
      exact ⟨⟨w, hw⟩, fun _ => hsound hfound, fun _ => hfound⟩

/-- Soundness of `searchMatrix`: if any `rowsOf q × colsOf q` binary matrix passes `check q`, the
returned matrix passes `check q`. -/
theorem searchMatrix_sound {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (q : Q)
    (hex : ∃ M : Fin (rowsOf q) → BitString (colsOf q),
      check q (List.ofFn fun r => List.ofFn (M r)) = true) :
    check q (searchMatrix rowsOf colsOf check q) = true := by
  obtain ⟨M, hM⟩ := hex
  obtain ⟨-, -, hsound, hcomp⟩ := run_searchMatrixStep_inv rowsOf colsOf check
    (2 ^ (rowsOf q * colsOf q)) q
  let k : Fin (2 ^ (rowsOf q * colsOf q)) := equivFin (rowsOf q * colsOf q) (blocksEquiv.symm M)
  have hcand : listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) k.val) =
      List.ofFn (fun r => List.ofFn (M r)) := by
    rw [lowBits_eq_ofFn_equivFin_symm _ k, Equiv.symm_apply_apply, listRows_ofFn,
      block_blocksEquiv_symm]
  exact hsound (hcomp ⟨k.val, k.isLt, by rwa [hcand]⟩)

/-- Factor-time, polynomial-space certificate for `searchMatrix`. -/
theorem searchMatrix_cert {α Q : Type} {encIn : α ↪ List Bool} {encQ : Q ↪ List Bool}
    {rowsOf colsOf wCheck : Q → ℕ} {qOf : α → Q} {check : Q → List (List Bool) → Bool}
    (hq : ComputableInPolyTime qOf encIn encQ) (hrows : ComputableInPolyTime rowsOf encQ encUnary)
    (hcols : ComputableInPolyTime colsOf encQ encUnary)
    (hCheck : ∃ c : NativeCertificate (fun x : Q × List (List Bool) => check x.1 x.2)
      (encProd encQ (encList encBits)) encBool,
      c.FactorTimePolySpace (fun x => 2 ^ wCheck x.1 + 1)) :
    ∃ c : NativeCertificate
        (fun a => searchMatrix rowsOf colsOf check (qOf a)) encIn (encList encBits),
      c.FactorTimePolySpace
        (fun a => (2 ^ (rowsOf (qOf a) * colsOf (qOf a)) + 1) * (2 ^ wCheck (qOf a) + 1)) := by
  obtain ⟨_, hCheck⟩ := hCheck
  let encSt := encSearchState encQ
  let encFull := encProd encNat encSt
  let cand (p : ℕ × SearchState Q) : List (List Bool) :=
    listRows (rowsOf p.2.query) (colsOf p.2.query)
      (lowBits (rowsOf p.2.query * colsOf p.2.query) p.1)
  have hcand : ComputableInPolyTime cand encFull (encList encBits) := by polytime
  have hinit : ComputableInPolyTime
      (fun a => (⟨qOf a, ⟨false, listRows (rowsOf (qOf a)) (colsOf (qOf a)) []⟩⟩ :
        SearchState Q)) encIn encSt := by
    polytime
  have hPayStep := (((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (enc := encFull) (eβ := encProd encSearchPay (encList encBits))
      (f := fun p => (p.2.pay, cand p)) (by polytime)).mono
      fun _ => Nat.le_add_left 1 _).prod_same
    (hCheck.comp_polyPre (enc := encFull) (f := fun p => (p.2.query, cand p))
      (by polytime) fun _ => Nat.le_add_left 1 _)).comp_ofPolyTime
    (fun _ => Nat.le_add_left 1 _) (eγ := encSearchPay)
    (r := fun x : (SearchPay × List (List Bool)) × Bool =>
      if x.1.1.found then x.1.1 else if x.2 then ⟨true, x.1.2⟩ else x.1.1) (by polytime)
  have hStep := (((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (enc := encFull) (eβ := encQ) (f := fun p => p.2.query) (by polytime)).mono
      fun _ => Nat.le_add_left 1 _).prod_same hPayStep).comp_ofPolyTime
    (fun _ => Nat.le_add_left 1 _) (eγ := encSt) (r := fun x : Q × SearchPay => ⟨x.1, x.2⟩)
    (by polytime) |>.congr (f' := searchMatrixStep rowsOf colsOf check) fun _ => rfl
  let B (a : α) : ℕ :=
    2 * (encQ (qOf a)).length + 1 + (3 + rowsOf (qOf a) * (2 * colsOf (qOf a) + 1))
  have hBP : PolyBounded (fun a => (encIn a).length) B := by growth_poly
  have hB (a : α) (j : ℕ) (_ : j ≤ 2 ^ (rowsOf (qOf a) * colsOf (qOf a))) :
      (encSt (IndexFold.run (searchMatrixStep rowsOf colsOf check) j
        ⟨qOf a, ⟨false, listRows (rowsOf (qOf a)) (colsOf (qOf a)) []⟩⟩).2).length ≤ B a := by
    obtain ⟨hq_eq, ⟨w, hw⟩, -, -⟩ := run_searchMatrixStep_inv rowsOf colsOf check j (qOf a)
    enc_len [encSt, encSearchState_apply, encSearchPay_apply, List.length_singleton, hq_eq, hw,
      length_encList_listRows, B]
  exact ⟨_, ((IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial (by polytime))
    (NativeCertificate.ofPolyTime_isPolynomial hinit) hStep
    (K := fun a => 2 ^ wCheck (qOf a) + 1) (B := B)
    (fun _ => Nat.le_add_left 1 _) hBP
    (fun a j _ => Nat.le_of_eq (congrArg (fun x => 2 ^ wCheck x + 1)
      (run_searchMatrixStep_inv rowsOf colsOf check j (qOf a)).1)) hB).snd).comp_ofPolyTime
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (r := fun st : SearchState Q => st.pay.best) (by polytime)⟩

end Cslib.Complexity.InitialTestsSearch
