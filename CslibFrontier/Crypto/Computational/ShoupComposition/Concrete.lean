/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
public import CslibFrontier.Crypto.Computational.ShoupComposition
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of Shoup's XOR-masking target-collision-resistant composition

This module establishes concrete finite-control bounds and sharp structural refutations for
`shoupComposeEval` (`CslibFrontier/Crypto/Computational/ShoupComposition.lean`, `[Shoup2000]`;
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, p. 30), building over `WithinTargetCollisionControl`
from `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`:

* **Concrete finite-control Lemma 5.7 transfer:** derives fixed reduction control parameters
  `(k₁, s₁, c₁, d₁, …, k₅, s₅, c₅, d₅)` independent of `n`, `L`, `ε`, and `adversary`
  (`exists_withinTargetCollisionControl_shoupComposeAdversary`,
  `succWithin_targetCollisionGame_shoupCompose_of_controlWithin`) with multiplicative concrete
  loss `dyadicSize (t n)`.
* **Sharpness and parameter-boundary refutations (`bitFlipTargetFinder`):** constructs one uniform
  strict-PPT bit-flipping finder achieving exact collision probability `1` whenever
  1. the input domain overflows `outLen n + t n * s n < L n` (uniformly covering both zero cascade
     steps `t n = 0` and zero shrinkage `s n = 0` whenever `outLen n < L n`), or
  2. `outLen n < L n` and `h n k` ignores its `s n`-bit chunk suffix.

## Main definitions

* `Cslib.Crypto.shoupComposeControlProfile`: concrete two-stage `ControlProfile` pair transformer
  for Shoup's reduction adversary.
* `Cslib.Crypto.bitFlipTargetFinder`: uniform strict-PPT two-stage adversary committing to
  `List.replicate (L n) false` and flipping bit `idx n` in stage 2.

## Main results

* `Cslib.Crypto.shoupComposeControlProfile_isPolynomial`,
  `Cslib.Crypto.exists_withinTargetCollisionControl_shoupComposeAdversary`,
  `Cslib.Crypto.succWithin_targetCollisionGame_shoupCompose_of_controlWithin`: concrete
  finite-control Lemma 5.7 transfer over `WithinTargetCollisionControl`.
* `Cslib.Crypto.isPPT_bitFlipTargetFinder`, `Cslib.Crypto.shoupComposeEval_eq_of_take_eq`,
  `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_overflow_eq_one`,
  `Cslib.Crypto.not_targetCollisionResistantOn_shoupCompose_of_overflow`: uniform strict-PPT
  certification of `bitFlipTargetFinder`, prefix truncation invariance, and exact capacity breaks.
* `Cslib.Crypto.shoupComposeEval_eq_of_chunkInsensitive`,
  `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one`,
  `Cslib.Crypto.not_targetCollisionResistantOn_shoupCompose_of_chunkInsensitive`: chunk-suffix
  invariance and necessity of non-trivial chunk dependence in the compression function.

## References

* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*][Shoup2000]
* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Section 5.1.4, Lemma 5.7, p. 30][HHRVW2020]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete finite-control Shoup Lemma 5.7 transfer -/

/-- Transform a two-stage `ControlProfile` pair `(B.1, B.2)` by the fixed reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` (for `choose`) and
`(k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅)` (for `find`). -/
@[expose] def shoupComposeControlProfile
    (k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ)
    (B : ControlTime.ControlProfile × ControlTime.ControlProfile) :
    ControlTime.ControlProfile × ControlTime.ControlProfile :=
  (ControlTime.samplePrepareControlProfile k₃ s₃ c₃ d₃
      (ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
        (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B.1)),
    ControlTime.wrapControlProfile k₅ s₅ c₅ d₅
      (ControlTime.prepareControlProfile k₄ s₄ c₄ d₄ B.2))

/-- Transforming a pair of polynomial `ControlProfile`s by `shoupComposeControlProfile` preserves
polynomial boundedness of both stage step schedules. -/
theorem shoupComposeControlProfile_isPolynomial
    {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ}
    {B : ControlTime.ControlProfile × ControlTime.ControlProfile}
    (hB₁ : PolynomiallyBounded B.1.profile) (hB₂ : PolynomiallyBounded B.2.profile) :
    PolynomiallyBounded
        (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃
          k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ B).1.profile ∧
      PolynomiallyBounded
        (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃
          k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ B).2.profile :=
  ⟨ControlTime.polynomiallyBounded_samplePrepareSteps
      (ControlTime.polynomiallyBounded_wrapSteps
        (ControlTime.polynomiallyBounded_prepareSteps hB₁)),
    ControlTime.polynomiallyBounded_wrapSteps
      (ControlTime.polynomiallyBounded_prepareSteps hB₂)⟩

/-- Fixed reduction parameters `(k₁, s₁, c₁, d₁, …, k₅, s₅, c₅, d₅)` independent of `n` and
`adversary` embed `shoupComposeAdversary` into `WithinTargetCollisionControl` under
`shoupComposeControlProfile`. -/
theorem exists_withinTargetCollisionControl_shoupComposeAdversary
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ,
      ∀ (n : ℕ) (B : ControlTime.ControlProfile × ControlTime.ControlProfile)
        (adversary : TargetCollisionFinder),
        WithinTargetCollisionControl n B adversary →
        WithinTargetCollisionControl n
          (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃
            k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ B)
          (shoupComposeAdversary baseKeyLen outLen s t h adversary) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, _, _, _, _, _, _, hch⟩ :=
    exists_withinControlProfile_shoupComposeChoose hout hs ht
  obtain ⟨k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅, _, _, _, _, hfd⟩ :=
    exists_withinControlProfile_shoupComposeFindWith hbase hout hs ht hh h_len
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅,
    fun n B adversary hw => ⟨hch n B.1 adversary hw.1, hfd n B.2 adversary hw.2⟩⟩

/-- **Concrete finite-control `[Shoup2000]` / `[HHRVW2020]` Lemma 5.7 transfer**: an original
concrete `#4088` transfer companion after `[HHRVW2020]` Lemma 5.7 that existentially derives fixed
glue parameters `(k₁, s₁, c₁, d₁, …, k₅, s₅, c₅, d₅)` uniformly over `L`, `ε`, `n`, and
`adversary`, lifting any `Game.SuccWithin` bound `(WithinTargetCollisionControl, ε)` on compression
function `h` to `shoupComposeEval` with dyadic-rounded multiplicative loss
`dyadicSize (t n) = 2 ^ (Nat.log 2 (t n) + 1)` (`≤ 2 * t n` for `t n ≥ 1`). -/
theorem succWithin_targetCollisionGame_shoupCompose_of_controlWithin
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hs_pos : ∀ n, 1 ≤ s n) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ,
      ∀ {L : ℕ → ℕ} {ε : ℕ → ControlTime.ControlProfile × ControlTime.ControlProfile → ℝ≥0},
        (∀ n, outLen n ≤ L n) → (∀ n, L n ≤ outLen n + t n * s n) →
        Game.SuccWithin
          (fun A n => ProbComp.eval
            (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
          WithinTargetCollisionControl ε →
        Game.SuccWithin
          (fun A n => ProbComp.eval
            (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
              (shoupComposeEval baseKeyLen outLen s t h)
              (fun m x => x.length == L m) A n))
          WithinTargetCollisionControl
          (fun n B => (dyadicSize (t n) : ℝ≥0) *
            ε n (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃
              k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
      k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅, hwrap⟩ :=
    exists_withinTargetCollisionControl_shoupComposeAdversary hbase hout hs ht hh h_len
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅,
    fun {L ε} hb_le hL_le hTCR n B adversary hw => ?_⟩
  exact (succProbability_targetCollisionGame_shoupCompose_le adversary n
      (hs_pos n) (hb_le n) (hL_le n) (h_len n)).trans
    (mul_le_mul_of_nonneg_left
      (hTCR n _ (shoupComposeAdversary baseKeyLen outLen s t h adversary) (hwrap n B adversary hw))
      zero_le)

/-! ### Sharpness and parameter-boundary refutations (`bitFlipTargetFinder`) -/

/-- Explicit two-stage strict-PPT adversary committing to `List.replicate (L n) false` in stage 1
and flipping bit `idx n` of that `L n`-bit word in stage 2 when `idx n < L n` (if `idx n ≥ L n`,
truncated subtraction yields a word of length `idx n + 1`). -/
@[expose] def bitFlipTargetFinder (idx L : ℕ → ℕ) : TargetCollisionFinder where
  choose n := pure (List.replicate (L n) false, [])
  find n _ _ :=
    pure (List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false)

/-- `bitFlipTargetFinder idx L` is uniformly strict PPT whenever `idx` and `L` are computable in
polynomial time on unary `n`. -/
theorem isPPT_bitFlipTargetFinder {idx L : ℕ → ℕ}
    (hidx : ComputableInPolyTime idx encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    (bitFlipTargetFinder idx L).IsPPT where
  choose := by realize_ppt [bitFlipTargetFinder]
  find := by realize_ppt [bitFlipTargetFinder]

private theorem succProbability_targetCollisionGame_bitFlip_eq_one
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {idx L : ℕ → ℕ} {n : ℕ}
    (hidx : idx n < L n)
    (heq : ∀ K, K.length = keyLen n →
      H n K (List.replicate (L n) false) =
        H n K (List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false)) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame keyLen H (fun m x => x.length == L m)
          (bitFlipTargetFinder idx L) n)) = 1 := by
  let x₀ := List.replicate (L n) false
  let x₁ := List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false
  have hlen₀ : x₀.length = L n := List.length_replicate
  have hlen₁ : x₁.length = L n := by
    simp only [x₁, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hne : x₀ ≠ x₁ := by
    intro h
    have hget := congrArg (fun l => l[idx n]?) h
    simp only [x₀, x₁, List.getElem?_replicate, hidx, ↓reduceIte,
      List.getElem?_append_right (Nat.le_of_eq List.length_replicate),
      List.length_replicate, Nat.sub_self, List.getElem?_cons_zero] at hget
    cases hget
  simp only [targetCollisionGame, bitFlipTargetFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun K hK =>
    Game.succProbability_eq_one_iff.mpr (congrArg PMF.pure (isCollision_eq_true_iff.mpr ?_))
  have hKlen : K.length = keyLen n := BitString.length_of_mem_support_uniformList hK
  exact ⟨beq_iff_eq.mpr hlen₀, beq_iff_eq.mpr hlen₁, hne, heq K hKlen⟩

private theorem listRow_eq_of_getElem?_eq {w i : ℕ} {l₀ l₁ : List Bool}
    (hget : ∀ j < w, l₀[i * w + j]? = l₁[i * w + j]?) :
    BitString.listRow w i l₀ = BitString.listRow w i l₁ := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj' : j < w := by simpa using hj
  rw [BitString.getElem_listRow hj', BitString.getElem_listRow hj',
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget j hj']

/-- `shoupComposeEval` reads only the first `outLen n + t n * s n` bits of its input `x`. -/
theorem shoupComposeEval_eq_of_take_eq
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {K x₀ x₁ : List Bool}
    (htake : x₀.take (outLen n + t n * s n) = x₁.take (outLen n + t n * s n)) :
    shoupComposeEval baseKeyLen outLen s t h n K x₀ =
      shoupComposeEval baseKeyLen outLen s t h n K x₁ := by
  let key := BitString.listRow (baseKeyLen n) 0 K
  let masks := K.drop (baseKeyLen n)
  have hget_lt : ∀ j < outLen n + t n * s n, x₀[j]? = x₁[j]? := fun j hj => by
    have h1 := List.getElem?_take_of_lt (l := x₀) (i := j) hj
    have h2 := List.getElem?_take_of_lt (l := x₁) (i := j) hj
    exact h1.symm.trans ((congrArg (fun l => l[j]?) htake).trans h2)
  suffices hst : ∀ k ≤ t n,
      shoupState (outLen n) (s n) (h n key) masks x₀ k =
        shoupState (outLen n) (s n) (h n key) masks x₁ k from
    hst (t n) le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact listRow_eq_of_getElem?_eq fun j hj => by
      simpa only [Nat.zero_mul, Nat.zero_add] using hget_lt j (by omega)
  | succ k ih =>
    intro hk_le
    have hchunk : shoupChunk (outLen n) (s n) (k + 1) x₀ =
        shoupChunk (outLen n) (s n) (k + 1) x₁ :=
      listRow_eq_of_getElem?_eq fun j hj => by
        have hmul : (k + 1) * s n ≤ t n * s n := Nat.mul_le_mul_right _ hk_le
        rw [Nat.succ_mul] at hmul
        simp only [Nat.add_sub_cancel, List.getElem?_drop]
        exact hget_lt _ (by omega)
    dsimp only [shoupState, shoupStepInput]
    rw [ih (Nat.le_of_succ_le hk_le), hchunk]

/-- **Exact probability-`1` overflow attack on `shoupComposeEval`**: whenever
`outLen n + t n * s n < L n`, `bitFlipTargetFinder (fun m => outLen m + t m * s m) L` succeeds
with probability `1`. -/
theorem succProbability_targetCollisionGame_shoupCompose_overflow_eq_one
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hover : outLen n + t n * s n < L n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun m x => x.length == L m)
          (bitFlipTargetFinder (fun m => outLen m + t m * s m) L) n)) = 1 := by
  refine succProbability_targetCollisionGame_bitFlip_eq_one hover fun K _ => ?_
  refine shoupComposeEval_eq_of_take_eq ?_
  have hmin : min (outLen n + t n * s n) (L n) = outLen n + t n * s n := Nat.min_eq_left hover.le
  rw [List.take_replicate, hmin,
    List.take_append_of_le_length (Nat.le_of_eq List.length_replicate.symm),
    List.take_replicate, min_self]

/-- Asymptotic overflow refutation: if `L` is polynomial time and `outLen n + t n * s n < L n`
holds frequently, `shoupComposeEval` is not `TargetCollisionResistantOn` (via flipping the last
input bit `L n - 1`). -/
theorem not_targetCollisionResistantOn_shoupCompose_of_overflow
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hfreq : ∃ᶠ n in Filter.atTop, outLen n + t n * s n < L n) :
    ¬ TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  let adv := bitFlipTargetFinder (fun m => L m - 1) L
  have hPPT : adv.IsPPT := isPPT_bitFlipTargetFinder (by fun_prop) hL
  refine fun hTCR => not_negligible_of_frequently_ge one_ne_zero (hfreq.mono fun n hn => ?_)
    (hTCR.negligible adv hPPT)
  refine (succProbability_targetCollisionGame_bitFlip_eq_one (by omega) fun K _ => ?_).ge
  refine shoupComposeEval_eq_of_take_eq ?_
  have hmin : min (outLen n + t n * s n) (L n) = outLen n + t n * s n := Nat.min_eq_left hn.le
  rw [List.take_replicate, hmin,
    List.take_append_of_le_length (by rw [List.length_replicate]; omega),
    List.take_replicate, Nat.min_eq_left (by omega)]

/-- If `h n k` ignores its `s n`-bit chunk suffix on `(outLen n + s n)`-bit inputs, then
`shoupComposeEval` depends only on the initial `outLen n` bits of `x` (for all `t n` and `s n`,
including zero). -/
theorem shoupComposeEval_eq_of_chunkInsensitive
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {K x₀ x₁ : List Bool}
    (htake : x₀.take (outLen n) = x₁.take (outLen n))
    (hins : ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
      w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
      h n k w₁ = h n k w₂) :
    shoupComposeEval baseKeyLen outLen s t h n K x₀ =
      shoupComposeEval baseKeyLen outLen s t h n K x₁ := by
  let key := BitString.listRow (baseKeyLen n) 0 K
  let masks := K.drop (baseKeyLen n)
  suffices hst : ∀ k : ℕ,
      shoupState (outLen n) (s n) (h n key) masks x₀ k =
        shoupState (outLen n) (s n) (h n key) masks x₁ k from
    hst (t n)
  intro k
  induction k with
  | zero =>
    exact listRow_eq_of_getElem?_eq fun j hj => by
      have h1 := List.getElem?_take_of_lt (l := x₀) (i := j) hj
      have h2 := List.getElem?_take_of_lt (l := x₁) (i := j) hj
      simpa only [Nat.zero_mul, Nat.zero_add] using
        h1.symm.trans ((congrArg (fun l => l[j]?) htake).trans h2)
  | succ k ih =>
    refine hins key _ _ (BitString.length_listRow _ _ _)
      (length_shoupStepInput _ _ _ _ _ _) (length_shoupStepInput _ _ _ _ _ _) ?_
    dsimp only [shoupStepInput]
    rw [ih, List.take_append_of_le_length (Nat.le_of_eq (BitString.length_listXor _ _).symm),
      List.take_append_of_le_length (Nat.le_of_eq (BitString.length_listXor _ _).symm)]

/-- **Exact probability-`1` chunk-insensitivity attack on `shoupComposeEval`**: when
`outLen n < L n` and `h n k` ignores its `s n`-bit chunk suffix, `bitFlipTargetFinder outLen L`
succeeds with probability `1`. -/
theorem succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hout_lt : outLen n < L n)
    (hins : ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
      w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
      h n k w₁ = h n k w₂) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun m x => x.length == L m)
          (bitFlipTargetFinder outLen L) n)) = 1 := by
  refine succProbability_targetCollisionGame_bitFlip_eq_one hout_lt fun _ _ => ?_
  refine shoupComposeEval_eq_of_chunkInsensitive ?_ hins
  rw [List.take_replicate, Nat.min_eq_left hout_lt.le,
    List.take_append_of_le_length (Nat.le_of_eq List.length_replicate.symm),
    List.take_replicate, min_self]

/-- Asymptotic chunk-insensitivity refutation: if `L` is polynomial time and `h n k` frequently
ignores its `s n`-bit chunk suffix with `outLen n < L n`, then `shoupComposeEval` is not
`TargetCollisionResistantOn` (via flipping the last input bit `L n - 1`). -/
theorem not_targetCollisionResistantOn_shoupCompose_of_chunkInsensitive
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hfreq : ∃ᶠ n in Filter.atTop,
      outLen n < L n ∧
        ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
          w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
          h n k w₁ = h n k w₂) :
    ¬ TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  let adv := bitFlipTargetFinder (fun m => L m - 1) L
  have hPPT : adv.IsPPT := isPPT_bitFlipTargetFinder (by fun_prop) hL
  refine fun hTCR => not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hout, hins⟩ => ?_) (hTCR.negligible adv hPPT)
  refine (succProbability_targetCollisionGame_bitFlip_eq_one (by omega) fun K _ => ?_).ge
  refine shoupComposeEval_eq_of_chunkInsensitive ?_ hins
  rw [List.take_replicate, Nat.min_eq_left hout.le,
    List.take_append_of_le_length (by rw [List.length_replicate]; omega),
    List.take_replicate, Nat.min_eq_left (by omega)]

end Cslib.Crypto
