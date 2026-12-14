/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.OneQuery
public import CslibFrontier.Crypto.Protocols.PIR.Statistical
public import CslibFrontier.Languages.Probabilistic.Rational
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Smooth codes from private information retrieval schemes

In the converse direction to `PIR.SmoothCode` ([Yekhanin, Lemma 6.2][Yekhanin2012]),
[Goldreich, Karloff, Schulman and Trevisan, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]
(after [Katz and Trevisan][KatzTrevisan2000], restated for perfectly private two-server schemes as
[Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]) converts any one-round PIR
scheme into a smooth code by tabulating all server answers and duplicating heavily queried entries.

Given a one-round scheme `P : PIR.Scheme ι S R Q A` over finite server and query alphabets `S`, `Q`
(`l = |S| · |Q|`) and a reference index `i₀ : ι`:

* **Replicated answer code (`PIR.smoothCode P i₀`).** Each server-query pair `(s, q) : S × Q` has
  rational query probability `p₀(s, q) = ProbComp.evalRat (P.serverQuery s i₀) q` under `i₀` and is
  replicated `smoothCopies P i₀ (s, q) = max 1 ⌈p₀(s, q) · l⌉₊` times in `SmoothPos P i₀`, with
  every copy storing `P.answer s x q`. Because `max 1 ⌈r⌉₊ ≤ 1 + r` for all `r ≥ 0` and
  `∑_{(s, q)} p₀(s, q) = |S|`, the codeword length satisfies
  `|SmoothPos P i₀| ≤ (|S| + 1) · |S| · |Q|` (`card_smoothPos_le`), recovering `m ≤ 6 · |Q|` when
  `|S| = 2` (`card_smoothPos_le_six_mul`).
* **Non-adaptive smooth decoder with statistical-privacy rejection (`PIR.smoothDecoder P i₀`).**
  To decode `x i`, the decoder draws `(r, q) ← P.query i` and a fallback coin `guess` upfront; for
  each server `s`, if `pᵢ(s, q s) ≤ p₀(s, q s)` it picks a uniform copy of `(s, q s)`, whereas if
  `p₀(s, q s) < pᵢ(s, q s)` it keeps `(s, q s)` with exact rational probability `p₀ / pᵢ` via
  `ProbComp.bernoulliRat` and otherwise rejects the slot. If every server slot survives, the
  decoder reads all `|S|` selected positions non-adaptively via `Code.readAll` and runs
  `P.reconstruct i r`; if any slot was rejected, it enters failure mode without querying the
  codeword and outputs `guess`. Thus:
  - each execution makes at most `|S|` non-adaptive queries with oblivious expected reads
    (`isQueryBounded_smoothDecoder`, `isNonadaptive_smoothDecoder`,
    `hasObliviousReads_smoothDecoder`);
  - each codeword position is read at most `min(p₀, pᵢ) / smoothCopies ≤ 1 / l ≤ (|S| + 1) / m`
    times in expectation (`expectedReads_smoothDecoder_le`);
  - when each server's query distributions are `δ`-close in total variation (`CloseTo`) to those
    at `i₀` (`Scheme.IsStatPrivateAt`, implied by `δ`-statistical privacy `Scheme.IsStatPrivate`)
    and `P` recovers each bit with advantage `ε` (`Scheme.Recovers`), failure mode occurs with
    probability at most `|S| · δ` and still guesses `x i` with probability `1 / 2`, so
    `smoothDecoder P i₀` is a `(|S|, |S| + 1, ε - |S| · δ / 2)`-smooth decoder
    (`isSmoothDecoder_smoothDecoder`), specializing at `|S| = 2` to `(2, 3, ε - δ)`
    (`isSmoothDecoder_smoothDecoder_two`, GKST Lemma 7.1) and under perfect privacy (`δ = 0`) to
    `(|S|, |S| + 1, ε)` (`isSmoothDecoder_smoothDecoder_of_isPrivate`) with exact output-law
    preservation (`decodeLaw_smoothDecoder_of_isPrivate`).
* **Structural clauses of GKST Lemma 7.1:**
  - *Item 1 (Linearity):* when server answers are additive in `x`, `smoothCode P i₀` is an
    `AddMonoidHom` (`smoothCode_zero`, `smoothCode_add`, `smoothCodeAddHom`).
  - *Item 2 (Predetermined answer coordinates):* `smoothCoins P i₀ i` exposes the sampled private
    state `st.state : R` alongside the selected positions `st.slots`; when `P.reconstruct i r`
    depends on each `a s : κ → γ` only on a predetermined subset `sel i r s : Finset κ`, masking
    retrieved codeword entries outside `sel i st.state s` leaves `smoothDecoder P i₀ i` unchanged
    (`smoothDecoder_eq_of_predetermined`).
* **Single-server noisy / statistically-private answer bound:** combining
  `isSmoothDecoder_smoothDecoder` at `[Unique S]` (`q = 1, c = 2`) with
  `Code.IsSmoothDecoder.four_mul_card_mul_sq_le` (`OneQuery.lean`) yields
  `|ι| · (ε - δ / 2)² ≤ |A| - 1` (`card_mul_sq_le_card_answer_sub_one_of_statPrivate`, and
  `|ι| · ε² ≤ |A| - 1` under `P.IsPrivate`), complementing `PIR.SingleServer`'s
  perfect-correctness bound `2 ^ |ι| ≤ |A|`.

## Model boundaries

In GKST Definition 2.1, smoothness bounds the probability of querying each position `j` by `c / m`
for a non-adaptive decoder. Here `smoothDecoder P i₀` draws all query positions before making any
oracle call, makes zero queries in failure mode, and otherwise queries one position per distinct
server `s : S`, so no execution queries the same position `j` twice; expected reads and query
probability therefore coincide, and bounding `Code.expectedReads` establishes
`Code.IsSmoothDecoder`. Neither machine running time nor fair-coin simulation of rational `unifFin`
draws is certified here.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.smoothCopies`, `Cslib.Crypto.Protocols.PIR.SmoothPos`,
  `Cslib.Crypto.Protocols.PIR.smoothCode`: replicated PIR answer table and smooth code.
* `Cslib.Crypto.Protocols.PIR.SmoothCoins`, `Cslib.Crypto.Protocols.PIR.smoothKeepRatio`,
  `Cslib.Crypto.Protocols.PIR.smoothCoins`, `Cslib.Crypto.Protocols.PIR.smoothDecoder`:
  GKST non-adaptive smooth decoder and upfront coin draw with statistical-privacy failure mode.
* `Cslib.Crypto.Protocols.PIR.smoothCodeAddHom`: linearity refinement (GKST Lemma 7.1, item 1).

## Main results

* `Cslib.Crypto.Protocols.PIR.card_smoothPos_le`,
  `Cslib.Crypto.Protocols.PIR.card_smoothPos_le_six_mul`: codeword length `≤ (|S| + 1) |S| |Q|`
  (`≤ 6 |Q|` for two servers).
* `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder`,
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder_two`,
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder_of_isPrivate`: GKST Lemma 7.1 and
  Kerenidis–de Wolf Appendix B Lemma 3.
* `Cslib.Crypto.Protocols.PIR.decodeLaw_smoothDecoder_of_isPrivate`: exact output law preservation
  under perfect privacy.
* `Cslib.Crypto.Protocols.PIR.smoothCodeAddHom`,
  `Cslib.Crypto.Protocols.PIR.smoothDecoder_eq_of_predetermined`: GKST Lemma 7.1 items 1–2.
* `Cslib.Crypto.Protocols.PIR.card_mul_sq_le_card_answer_sub_one_of_statPrivate`,
  `Cslib.Crypto.Protocols.PIR.card_mul_sq_le_card_answer_sub_one_of_isPrivate`: noisy /
  statistically-private single-server answer-alphabet lower bounds.

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, L. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*][GoldreichKarloffSchulmanTrevisan2006],
  Section 1.2 (Definition 1.7), Section 2.1 (Definition 2.1), and Section 7.1 (Lemma 7.1);
  checked against ECCC TR01-080 (pp. 4, 6, 19–20)
* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004], Appendix B, Lemma 3 (p. 16 of arXiv:quant-ph/0208062v2)
* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
-/

public section

open scoped NNReal ENNReal BigOperators

namespace Cslib.Crypto.Protocols.PIR

open Code OracleComp ProbOracleComp Probability

section SmoothCode

variable {ι S R Q A : Type}

/-- Replication count `max 1 ⌈p₀(s, q) · (|S| · |Q|)⌉₊` of server-query pair `sq = (s, q)` in the
GKST smooth-code construction with reference index `i₀`
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. Clamping below at `1`
matches the proof's low-probability case (`p_j ≤ 1 / l` gets one copy even when `p_j = 0`) without
increasing the `(k + 1) k |Q|` length bound. -/
@[expose] def smoothCopies (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) : ℕ :=
  max 1 ⌈ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (Fintype.card S * Fintype.card Q : ℚ)⌉₊

theorem smoothCopies_eq (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) :
    smoothCopies P i₀ sq =
      max 1
        ⌈ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (Fintype.card S * Fintype.card Q : ℚ)⌉₊ :=
  rfl

theorem smoothCopies_pos (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) : 0 < smoothCopies P i₀ sq :=
  lt_max_of_lt_left Nat.zero_lt_one

/-- Codeword positions of the GKST smooth code: pairs `⟨(s, q), idx⟩` with `idx` ranging over the
`smoothCopies P i₀ (s, q)` copies of `(s, q)`. -/
abbrev SmoothPos (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) : Type :=
  Σ sq : S × Q, Fin (smoothCopies P i₀ sq)

/-- The GKST smooth code `C : (ι → Bool) → SmoothPos P i₀ → A`: every copy of `(s, q)` stores
`P.answer s x q`
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
def smoothCode (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (x : ι → Bool) : SmoothPos P i₀ → A
  | ⟨(s, q), _⟩ => P.answer s x q

@[simp] theorem smoothCode_apply (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (x : ι → Bool) (sq : S × Q) (idx : Fin (smoothCopies P i₀ sq)) :
    smoothCode P i₀ x ⟨sq, idx⟩ = P.answer sq.1 x sq.2 := by
  rfl

/-- **Codeword length bound** ([GKST, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]): the
replicated table has at most `(|S| + 1) · |S| · |Q|` positions. -/
theorem card_smoothPos_le (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) :
    Fintype.card (SmoothPos P i₀) ≤ (Fintype.card S + 1) * Fintype.card S * Fintype.card Q := by
  classical
  set l : ℕ := Fintype.card S * Fintype.card Q
  have hterm (sq : S × Q) :
      (smoothCopies P i₀ sq : ℝ) ≤
        1 + (ProbComp.eval (P.serverQuery sq.1 i₀) sq.2).toReal * l := by
    set r : ℚ := ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (l : ℚ)
    have hr0 : 0 ≤ r := mul_nonneg (ProbComp.evalRat_nonneg _ _) (Nat.cast_nonneg l)
    have hle_q : (smoothCopies P i₀ sq : ℚ) ≤ 1 + r := by
      simpa [smoothCopies_eq, r, l, add_comm] using
        max_le (le_add_of_nonneg_left hr0) (Nat.ceil_lt_add_one hr0).le
    simpa [r, l, ProbComp.coe_evalRat_eq_toReal_eval] using (mod_cast hle_q : (_ : ℝ) ≤ 1 + r)
  have hsum_all :
      ∑ sq : S × Q, (ProbComp.eval (P.serverQuery sq.1 i₀) sq.2).toReal = Fintype.card S := by
    rw [Fintype.sum_prod_type]
    simp only [PMF.sum_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  suffices hreal : (Fintype.card (SmoothPos P i₀) : ℝ) ≤
      ((Fintype.card S + 1) * Fintype.card S * Fintype.card Q : ℕ) by exact_mod_cast hreal
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum]
  calc ∑ sq : S × Q, (smoothCopies P i₀ sq : ℝ)
      ≤ ∑ sq : S × Q, (1 + (ProbComp.eval (P.serverQuery sq.1 i₀) sq.2).toReal * l) :=
        Finset.sum_le_sum fun sq _ => hterm sq
    _ = (Fintype.card (S × Q) : ℝ) +
          (∑ sq : S × Q, (ProbComp.eval (P.serverQuery sq.1 i₀) sq.2).toReal) * l := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Finset.sum_mul]
    _ = ((Fintype.card S + 1) * Fintype.card S * Fintype.card Q : ℕ) := by
        rw [Fintype.card_prod, hsum_all]
        push_cast [l]
        ring

/-- Two-server specialization of `card_smoothPos_le`: `m ≤ 6 · |Q|`
([GKST, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006];
[Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]). -/
theorem card_smoothPos_le_six_mul (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (hS : Fintype.card S = 2) (i₀ : ι) :
    Fintype.card (SmoothPos P i₀) ≤ 6 * Fintype.card Q := by
  simpa [hS] using card_smoothPos_le P i₀

/-! ### Linearity preservation (GKST Lemma 7.1, item 1) -/

theorem smoothCode_zero (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] [Zero A]
    (hzero : ∀ s q, P.answer s 0 q = 0) (i₀ : ι) :
    smoothCode P i₀ 0 = 0 :=
  funext fun ⟨(s, q), _⟩ => hzero s q

theorem smoothCode_add (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] [Add A]
    (hadd : ∀ s x y q, P.answer s (x + y) q = P.answer s x q + P.answer s y q)
    (i₀ : ι) (x y : ι → Bool) :
    smoothCode P i₀ (x + y) = smoothCode P i₀ x + smoothCode P i₀ y :=
  funext fun ⟨(s, q), _⟩ => hadd s x y q

/-- **Linearity preservation** ([GKST, Lemma 7.1, item 1][GoldreichKarloffSchulmanTrevisan2006]):
when each server's answer map `x ↦ P.answer s x q` is an additive homomorphism (for instance, XOR
linear combinations of database bits over `GF(2)`), `smoothCode P i₀` is an `AddMonoidHom`. -/
def smoothCodeAddHom (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    [AddZeroClass A] (hzero : ∀ s q, P.answer s 0 q = 0)
    (hadd : ∀ s x y q, P.answer s (x + y) q = P.answer s x q + P.answer s y q) (i₀ : ι) :
    (ι → Bool) →+ (SmoothPos P i₀ → A) where
  toFun := smoothCode P i₀
  map_zero' := smoothCode_zero P hzero i₀
  map_add' := smoothCode_add P hadd i₀

end SmoothCode

/-! ### The GKST smooth decoder -/

section SmoothDecoder

variable {ι S R Q A : Type}

/-- Upfront random coins sampled by `smoothDecoder` before making any oracle query. -/
structure SmoothCoins (R : Type) (k : ℕ) (Pos : Type) where
  /-- Client private state from `P.query i`. -/
  state : R
  /-- Uniform fallback bit returned when any server slot enters failure mode. -/
  guess : Bool
  /-- Per-server optional codeword position (`none` signals failure mode on that slot). -/
  slots : Fin k → Option Pos

/-- Acceptance probability ratio `p₀(s, q) / pᵢ(s, q)` (clamped to `1` when `pᵢ ≤ p₀`) used by
the GKST statistical-privacy rejection step
[GKST, Section 7.1, Lemma 7.1, p. 20][GoldreichKarloffSchulmanTrevisan2006]. -/
@[expose] def smoothKeepRatio (P : Scheme ι S R Q A) [DecidableEq Q] (i₀ i : ι)
    (s : S) (q : Q) : ℚ :=
  let p₀ := ProbComp.evalRat (P.serverQuery s i₀) q
  let pᵢ := ProbComp.evalRat (P.serverQuery s i) q
  if pᵢ ≤ p₀ then 1 else p₀ / pᵢ

theorem smoothKeepRatio_eq (P : Scheme ι S R Q A) [DecidableEq Q] (i₀ i : ι)
    (s : S) (q : Q) :
    smoothKeepRatio P i₀ i s q =
      if ProbComp.evalRat (P.serverQuery s i) q ≤ ProbComp.evalRat (P.serverQuery s i₀) q then 1
      else ProbComp.evalRat (P.serverQuery s i₀) q / ProbComp.evalRat (P.serverQuery s i) q :=
  rfl

/-- Per-server coin draw for `smoothDecoder`: keep `(s, q)` with probability
`smoothKeepRatio P i₀ i s q`, and when kept pick a uniform replica of `(s, q)`. -/
private noncomputable def smoothSlotCoins (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) : ProbComp (Option (SmoothPos P i₀)) := do
  let keep ← ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)
  if keep then
    let _ : Nonempty (Fin (smoothCopies P i₀ (s, q))) := ⟨⟨0, smoothCopies_pos P i₀ (s, q)⟩⟩
    let idx ← ProbComp.uniform (Fin (smoothCopies P i₀ (s, q)))
    pure (some ⟨(s, q), idx⟩)
  else
    pure none

/-- Upfront private-coin draw of the GKST smooth decoder before making any oracle queries. -/
noncomputable def smoothCoins (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    ProbComp (SmoothCoins R (Fintype.card S) (SmoothPos P i₀)) := do
  let eS := Fintype.equivFin S
  let rq ← P.query i
  let guess ← ProbComp.uniform Bool
  let slots ← OracleComp.pi fun k : Fin (Fintype.card S) =>
    smoothSlotCoins P i₀ i (eS.symm k) (rq.2 (eS.symm k))
  pure ⟨rq.1, guess, slots⟩

/-- **GKST smooth decoder** ([GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]):
sample `st ← smoothCoins P i₀ i`; if every server slot survived (`∀ idx, (st.slots idx).isSome`),
read all `|S|` selected codeword positions non-adaptively via `Code.readAll` and run
`P.reconstruct i st.state`; otherwise output the uniform fallback bit `st.guess` without querying
the codeword. -/
noncomputable def smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) : LocalDecoder ι (SmoothPos P i₀) A := fun i => do
  let st ← sample (smoothCoins P i₀ i)
  if h : ∀ idx, (st.slots idx).isSome then
    let ans ← readAll fun idx => (st.slots idx).get (h idx)
    pure (P.reconstruct i st.state fun s => ans (Fintype.equivFin S s))
  else
    pure st.guess

theorem isQueryBounded_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (i : ι) : (smoothDecoder P i₀ i).IsQueryBounded (Fintype.card S) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun st => ?_
  split_ifs with h
  · exact (isQueryBounded_readAll (Γ := A) fun idx => (st.slots idx).get (h idx)).bind_pure
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private noncomputable def smoothPlan (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ i : ι) (st : SmoothCoins R (Fintype.card S) (SmoothPos P i₀)) :
    NonadaptivePlan (SmoothPos P i₀) A (Fintype.card S) :=
  if h : ∀ k, (st.slots k).isSome then
    NonadaptivePlan.ofTuple (fun idx => (st.slots idx).get (h idx))
      (fun ans => P.reconstruct i st.state fun s => ans (Fintype.equivFin S s))
  else
    ⟨fun _ => none, fun _ => st.guess⟩

theorem isNonadaptive_smoothDecoder (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (i : ι) :
    IsNonadaptive (Fintype.card S) (smoothDecoder P i₀ i) := by
  refine ⟨isQueryBounded_smoothDecoder P i₀ i, smoothPlan P i₀ i <$> smoothCoins P i₀ i,
    fun y => ?_⟩
  rw [decodeTraceLaw_nonadaptivePlan, ProbComp.eval_map, PMF.map_comp, PMF.map]
  simp only [smoothDecoder, decodeTraceLaw_bind, decodeTraceLaw_sample, PMF.bind_map,
    Function.comp_def, List.nil_append, Prod.mk.eta]
  refine congrArg (ProbComp.eval (smoothCoins P i₀ i)).bind (funext fun st => ?_)
  change PMF.map id _ = _
  rw [PMF.map_id]
  split_ifs with h
  · rw [smoothPlan, dite_eq_left h]
    simp only [decodeTraceLaw_bind, decodeTraceLaw_readAll, PMF.pure_bind, decodeTraceLaw_pure,
      PMF.pure_map, List.append_nil, NonadaptivePlan.eval_ofTuple, Function.comp_apply]
    congr 1
    refine (Prod.mk.injEq _ _ _ _).mpr ⟨?_, rfl⟩
    have hq : (NonadaptivePlan.ofTuple (fun idx => (st.slots idx).get (h idx))
        (fun ans => P.reconstruct i st.state fun s => ans (Fintype.equivFin S s))).queries =
        fun idx => some ((st.slots idx).get (h idx)) :=
      funext (NonadaptivePlan.queries_ofTuple _ _)
    rw [hq, show (fun idx => some ((st.slots idx).get (h idx))) =
          some ∘ fun idx => (st.slots idx).get (h idx) from rfl,
        ← List.map_ofFn, List.filterMap_map]
    simp
  · rw [smoothPlan, dite_eq_right h]
    simp only [decodeTraceLaw_pure, NonadaptivePlan.eval]
    congr 1
    refine (Prod.mk.injEq _ _ _ _).mpr ⟨?_, rfl⟩
    exact (List.filterMap_eq_nil_iff.mpr fun _ hx => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; rfl).symm

theorem hasObliviousReads_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (i : ι) :
    HasObliviousReads (smoothDecoder P i₀ i) :=
  (isNonadaptive_smoothDecoder P i₀ i).hasObliviousReads

private theorem toReal_eval_smoothSlotCoins_some (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) (j : SmoothPos P i₀) :
    (ProbComp.eval (smoothSlotCoins P i₀ i s q) (some j)).toReal =
      if j.1 = (s, q) then
        (ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) true).toReal /
          smoothCopies P i₀ (s, q)
      else 0 := by
  let _ : Nonempty (Fin (smoothCopies P i₀ (s, q))) := ⟨⟨0, smoothCopies_pos P i₀ (s, q)⟩⟩
  let embed : Fin (smoothCopies P i₀ (s, q)) → Option (SmoothPos P i₀) :=
    fun u => some ⟨(s, q), u⟩
  rw [smoothSlotCoins, ProbComp.eval_bind, Probability.PMF.bind_bool_apply]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_apply, reduceCtorEq, mul_zero, add_zero]
  change (_ * (((PMF.uniformOfFintype (Fin (smoothCopies P i₀ (s, q)))).map embed)
    (some j))).toReal = _
  ennreal_to_real
  rcases j with ⟨sq', idx'⟩
  by_cases hsq : sq' = (s, q)
  · subst hsq
    have hinj : Function.Injective embed := (Option.some_injective _).comp sigma_mk_injective
    rw [Probability.PMF.map_apply_of_injective _ hinj idx']
    simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
  · rw [Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ hu =>
      hsq (congrArg Sigma.fst (Option.some.inj hu)).symm]
    simp [hsq]

private theorem eval_smoothSlotCoins_none (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) :
    ProbComp.eval (smoothSlotCoins P i₀ i s q) none =
      ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) false := by
  let _ : Nonempty (Fin (smoothCopies P i₀ (s, q))) := ⟨⟨0, smoothCopies_pos P i₀ (s, q)⟩⟩
  rw [smoothSlotCoins, ProbComp.eval_bind, Probability.PMF.bind_bool_apply]
  simp [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_apply]

private theorem mul_keepProb_eq_min (P : Scheme ι S R Q A) [DecidableEq Q]
    (i₀ i : ι) (s : S) (q : Q) :
    (ProbComp.eval (P.serverQuery s i) q).toReal *
        (ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) true).toReal =
      min (ProbComp.eval (P.serverQuery s i₀) q).toReal
        (ProbComp.eval (P.serverQuery s i) q).toReal := by
  rw [← ProbComp.coe_evalRat_eq_toReal_eval (P.serverQuery s i),
    ← ProbComp.coe_evalRat_eq_toReal_eval (P.serverQuery s i₀), smoothKeepRatio]
  exact ProbComp.mul_toReal_eval_bernoulliRat_true_eq_min (ProbComp.evalRat_nonneg _ _)

private theorem mem_support_smoothSlotCoins_some (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) {j : SmoothPos P i₀}
    (hj : some j ∈ (ProbComp.eval (smoothSlotCoins P i₀ i s q)).support) :
    j.1 = (s, q) := by
  let _ : Nonempty (Fin (smoothCopies P i₀ (s, q))) := ⟨⟨0, smoothCopies_pos P i₀ (s, q)⟩⟩
  supp_cases hj [smoothSlotCoins] with ⟨_ | _, _, hj⟩
  · supp_cases hj [Bool.false_eq_true]
  · supp_cases hj with ⟨_, h⟩
    exact congrArg Sigma.fst (Option.some.inj h)

/-- Joint law of the PIR query draw `(r, q) ← P.query i` and the sampled per-server slots `slots`,
marginalizing out the independent fallback coin `guess`. -/
private noncomputable def smoothJoint (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    PMF ((R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))) :=
  let eS := Fintype.equivFin S
  (ProbComp.eval (P.query i)).bind fun rq =>
    (ProbComp.eval (OracleComp.pi fun k : Fin (Fintype.card S) =>
      smoothSlotCoins P i₀ i (eS.symm k) (rq.2 (eS.symm k)))).map (rq, ·)

private theorem smoothJoint_map_fst (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    (smoothJoint P i₀ i).map Prod.fst = ProbComp.eval (P.query i) :=
  Probability.PMF.map_fst_bind_pair _ _

private theorem smoothJoint_map_slot (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) (k : Fin (Fintype.card S)) :
    (smoothJoint P i₀ i).map (fun p => p.2 k) =
      (ProbComp.eval (P.serverQuery ((Fintype.equivFin S).symm k) i)).bind
        (fun q => ProbComp.eval (smoothSlotCoins P i₀ i ((Fintype.equivFin S).symm k) q)) := by
  let eS := Fintype.equivFin S
  rw [smoothJoint, P.eval_serverQuery]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  refine congrArg (ProbComp.eval (P.query i)).bind (funext fun rq => ?_)
  rw [ProbComp.eval_pi]
  exact Probability.PMF.pi_map_eval _ k

private theorem mem_support_smoothJoint_slot (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι)
    {p : (R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))}
    (hp : p ∈ (smoothJoint P i₀ i).support) (k : Fin (Fintype.card S)) :
    p.2 k ∈ (ProbComp.eval (smoothSlotCoins P i₀ i ((Fintype.equivFin S).symm k)
      (p.1.2 ((Fintype.equivFin S).symm k)))).support := by
  supp_cases hp [smoothJoint] with ⟨_, _, _, hslots, rfl⟩
  exact (ProbComp.mem_support_pi_iff _ _).mp hslots k

private theorem smoothCode_get_eq_answer (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι)
    {p : (R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))}
    (hp : p ∈ (smoothJoint P i₀ i).support) (hall : ∀ k, (p.2 k).isSome) (s : S) :
    smoothCode P i₀ x ((p.2 (Fintype.equivFin S s)).get (hall (Fintype.equivFin S s))) =
      P.answer s x (p.1.2 s) := by
  have hk := mem_support_smoothJoint_slot P i₀ i hp (Fintype.equivFin S s)
  rw [← Option.some_get (hall (Fintype.equivFin S s)), Equiv.symm_apply_apply] at hk
  rw [← Sigma.eta ((p.2 (Fintype.equivFin S s)).get (hall (Fintype.equivFin S s))),
    smoothCode_apply, mem_support_smoothSlotCoins_some P i₀ i _ _ hk]

private theorem eval_smoothCoins_eq (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    ProbComp.eval (smoothCoins P i₀ i) =
      (smoothJoint P i₀ i).bind fun p =>
        (PMF.uniformOfFintype Bool).map fun g => ⟨p.1.1, g, p.2⟩ := by
  simp only [smoothCoins, smoothJoint, ProbComp.eval_uniform, pmf_norm]
  pmf_swap

private theorem decodeLaw_smoothDecoder_eq_bind_smoothJoint (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι) :
    decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) =
      (smoothJoint P i₀ i).bind fun p =>
        if h : ∀ k, (p.2 k).isSome then
          PMF.pure (P.reconstruct i p.1.1
            fun s => smoothCode P i₀ x
              ((p.2 (Fintype.equivFin S s)).get (h (Fintype.equivFin S s))))
        else
          PMF.uniformOfFintype Bool := by
  simp only [smoothDecoder, decodeLaw_bind, decodeLaw_sample, eval_smoothCoins_eq, pmf_norm]
  refine congrArg (smoothJoint P i₀ i).bind (funext fun p => ?_)
  by_cases h : ∀ k, (p.2 k).isSome
  · rw [dite_eq_left h]
    refine (congrArg (PMF.uniformOfFintype Bool).bind (funext fun _ => ?_)).trans
      (PMF.bind_const _ _)
    simp only [dite_eq_left h, decodeLaw_bind, decodeLaw_readAll, decodeLaw_pure, PMF.pure_bind,
      Function.comp_apply]
  · simp only [dite_eq_right h, decodeLaw_pure, PMF.bind_pure]

/-- **Smoothness of the GKST decoder**: against every received word `y` (obliviously), each
position `j : SmoothPos P i₀` is read at most `(|S| + 1) / |SmoothPos P i₀|` times in
expectation. -/
theorem expectedReads_smoothDecoder_le (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (y : SmoothPos P i₀ → A) (i : ι)
    (j : SmoothPos P i₀) :
    (expectedReads (smoothDecoder P i₀ i) y j).toReal ≤
      (Fintype.card S + 1 : ℝ) / Fintype.card (SmoothPos P i₀) := by
  let eS := Fintype.equivFin S
  have hexp :
      expectedReads (smoothDecoder P i₀ i) y j ≤
        ∑ k : Fin (Fintype.card S),
          ((ProbComp.eval (smoothCoins P i₀ i)).map (fun st => st.slots k)) (some j) := by
    simp only [smoothDecoder, expectedReads_bind, expectedReads_sample, zero_add, decodeLaw_sample]
    refine (tsum_le_tsum (g := fun st => ProbComp.eval (smoothCoins P i₀ i) st *
        ∑ k : Fin (Fintype.card S), if st.slots k = some j then 1 else 0)
      fun st => mul_le_mul_right ?_ _).trans_eq ?_
    · split_ifs with h
      · simp only [expectedReads_bind, expectedReads_readAll, expectedReads_pure, mul_zero,
          tsum_zero, add_zero]
        refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
        exact if_congr (by rw [← Option.some_inj, Option.some_get]) rfl rfl
      · simp
    · simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero, PMF.map_apply]
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      exact Finset.sum_congr rfl fun k _ => tsum_congr fun st => by simp [eq_comm (a := some j)]
  have hslot_law (k : Fin (Fintype.card S)) :
      (ProbComp.eval (smoothCoins P i₀ i)).map (fun st => st.slots k) =
        (ProbComp.eval (P.serverQuery (eS.symm k) i)).bind
          (fun q => ProbComp.eval (smoothSlotCoins P i₀ i (eS.symm k) q)) := by
    rw [eval_smoothCoins_eq, PMF.map_bind, ← smoothJoint_map_slot]
    simp only [PMF.map_comp, Function.comp_def]
    exact congrArg (smoothJoint P i₀ i).bind (funext fun p => PMF.map_const _ (p.2 k))
  rcases j with ⟨⟨s₀, q₀⟩, idx₀⟩
  set l : ℕ := Fintype.card S * Fintype.card Q
  have hl_pos : (0 : ℝ) < l := by
    exact_mod_cast Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨s₀⟩) (Fintype.card_pos_iff.mpr ⟨q₀⟩)
  have hm_pos : (0 : ℝ) < Fintype.card (SmoothPos P i₀) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨(s₀, q₀), idx₀⟩ : SmoothPos P i₀)⟩
  ennreal_to_real at hexp
  have hk_val (k : Fin (Fintype.card S)) :
      (((ProbComp.eval (smoothCoins P i₀ i)).map (fun st => st.slots k))
        (some ⟨(s₀, q₀), idx₀⟩)).toReal =
        if k = eS s₀ then
          min (ProbComp.eval (P.serverQuery s₀ i₀) q₀).toReal
            (ProbComp.eval (P.serverQuery s₀ i) q₀).toReal / smoothCopies P i₀ (s₀, q₀)
        else 0 := by
    rw [hslot_law k, PMF.bind_apply_toReal]
    simp only [toReal_eval_smoothSlotCoins_some]
    by_cases hk : k = eS s₀
    · subst hk
      simp only [Equiv.symm_apply_apply, ↓reduceIte]
      rw [Fintype.sum_eq_single q₀ fun q hq => by simp [hq.symm]]
      simp only [↓reduceIte, ← mul_div_assoc, mul_keepProb_eq_min]
    · have hs : s₀ ≠ eS.symm k := fun h => hk ((Equiv.eq_symm_apply eS).mp h).symm
      simp [hk, hs]
  simp only [hk_val, Fintype.sum_ite_eq'] at hexp
  set p₀ : ℝ := (ProbComp.eval (P.serverQuery s₀ i₀) q₀).toReal
  set pᵢ : ℝ := (ProbComp.eval (P.serverQuery s₀ i) q₀).toReal
  have hn₀_pos : (0 : ℝ) < smoothCopies P i₀ (s₀, q₀) := by
    exact_mod_cast smoothCopies_pos P i₀ (s₀, q₀)
  have hceil : p₀ * l ≤ smoothCopies P i₀ (s₀, q₀) := by
    dsimp only [p₀]
    rw [← ProbComp.coe_evalRat_eq_toReal_eval, smoothCopies_eq]
    exact_mod_cast (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hstep1 : min p₀ pᵢ / smoothCopies P i₀ (s₀, q₀) ≤ 1 / l := by
    rw [div_le_div_iff₀ hn₀_pos hl_pos, one_mul]
    exact (mul_le_mul_of_nonneg_right (min_le_left p₀ pᵢ) hl_pos.le).trans hceil
  have hstep2 : (1 : ℝ) / l ≤ (Fintype.card S + 1 : ℝ) / Fintype.card (SmoothPos P i₀) := by
    rw [div_le_div_iff₀ hl_pos hm_pos, one_mul]
    simpa [l, mul_assoc] using (mod_cast card_smoothPos_le P i₀ :
      (Fintype.card (SmoothPos P i₀) : ℝ) ≤
        ((Fintype.card S + 1) * Fintype.card S * Fintype.card Q : ℕ))
  exact hexp.trans (hstep1.trans hstep2)

/-- **Recovery bound of the GKST decoder**: when each server's query distributions are `δ`-close
in total variation (`CloseTo`) to those at the reference index `i₀` (in particular under pairwise
`δ`-closeness) and `P` recovers `x i` with probability at least `1 / 2 + ε`, `smoothDecoder P i₀`
recovers `x i` from `smoothCode P i₀ x` with probability at least `1 / 2 + ε - |S| · δ / 2`. -/
theorem toReal_decodeLaw_smoothDecoder_ge (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε)
    (x : ι → Bool) (i : ι) :
    1 / 2 + (ε - Fintype.card S * (δ : ℝ) / 2) ≤
      (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal := by
  classical
  let eS := Fintype.equivFin S
  -- Pointwise lower bound on supported `(rq, slots)` without subtraction in `ℝ≥0∞`:
  have hpt (p : (R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀)))
      (hp : p ∈ (smoothJoint P i₀ i).support) :
      PMF.pure (P.reconstruct i p.1.1 fun s => P.answer s x (p.1.2 s)) (x i) ≤
        (if h : ∀ k, (p.2 k).isSome then
          PMF.pure (P.reconstruct i p.1.1
            fun s => smoothCode P i₀ x ((p.2 (eS s)).get (h (eS s))))
        else PMF.uniformOfFintype Bool) (x i) +
          (2 : ℝ≥0∞)⁻¹ * ∑ k : Fin (Fintype.card S), if p.2 k = none then 1 else 0 := by
    by_cases hall : ∀ k, (p.2 k).isSome
    · simp only [dite_eq_left hall, eS, smoothCode_get_eq_answer P i₀ x i hp hall]
      exact le_self_add
    · rw [dite_eq_right hall, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      obtain ⟨k₀, hk₀⟩ := not_forall.mp hall
      have hnone : p.2 k₀ = none := Option.not_isSome_iff_eq_none.mp (by simpa using hk₀)
      have hsum_ge : (1 : ℝ≥0∞) ≤ ∑ k : Fin (Fintype.card S), if p.2 k = none then 1 else 0 :=
        (by simp [hnone] : (1 : ℝ≥0∞) ≤ if p.2 k₀ = none then 1 else 0).trans
          (Finset.single_le_sum (f := fun k => if p.2 k = none then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ k₀))
      calc PMF.pure (P.reconstruct i p.1.1 fun s => P.answer s x (p.1.2 s)) (x i)
          ≤ 1 := PMF.coe_le_one _ _
        _ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * 1 := by simp [ENNReal.inv_two_add_inv_two]
        _ ≤ _ := by gcongr
  -- Average once over `smoothJoint P i₀ i`:
  have hpir_ennreal :
      ProbComp.eval (P.run x i) (x i) ≤
        decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i) +
          (2 : ℝ≥0∞)⁻¹ * ∑ k : Fin (Fintype.card S),
            ((ProbComp.eval (P.serverQuery (eS.symm k) i)).bind
              fun q => ProbComp.eval (smoothSlotCoins P i₀ i (eS.symm k) q)) none := by
    rw [P.eval_run, ← smoothJoint_map_fst, PMF.map_comp, PMF.map, PMF.bind_apply]
    refine (Probability.PMF.tsum_mul_mono_support (smoothJoint P i₀ i) hpt).trans_eq ?_
    simp only [mul_add, tsum_add]
    rw [decodeLaw_smoothDecoder_eq_bind_smoothJoint, PMF.bind_apply]
    congr 1
    simp only [mul_left_comm _ (2 : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_left]
    refine congrArg ((2 : ℝ≥0∞)⁻¹ * ·) ?_
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smoothJoint_map_slot, PMF.map_apply]
    exact tsum_congr fun p => by simp [eq_comm (a := none)]
  -- Bound each server's failure probability by `δ` via `CloseTo`:
  have hfail_le (k : Fin (Fintype.card S)) :
      (((ProbComp.eval (P.serverQuery (eS.symm k) i)).bind
        fun q => ProbComp.eval (smoothSlotCoins P i₀ i (eS.symm k) q)) none).toReal ≤ (δ : ℝ) := by
    set s := eS.symm k
    rw [PMF.bind_apply_toReal]
    simp only [eval_smoothSlotCoins_none]
    have hterm_eq (q : Q) :
        (ProbComp.eval (P.serverQuery s i) q).toReal *
            (ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) false).toReal =
          (ProbComp.eval (P.serverQuery s i) q - ProbComp.eval (P.serverQuery s i₀) q).toReal := by
      rw [PMF.toReal_false_eq_one_sub, mul_sub, mul_one, mul_keepProb_eq_min]
      by_cases hle : ProbComp.eval (P.serverQuery s i₀) q ≤ ProbComp.eval (P.serverQuery s i) q
      · rw [ENNReal.toReal_sub_of_le hle (PMF.apply_ne_top _ _),
          min_eq_left (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)]
      · rw [tsub_eq_zero_of_le (le_of_not_ge hle), ENNReal.toReal_zero,
          min_eq_right (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_not_ge hle)), sub_self]
    have hclose := closeTo_iff_tsum_tsub_le.mp (hpriv s i)
    rw [tsum_fintype] at hclose
    ennreal_to_real at hclose
    simpa only [hterm_eq] using hclose
  -- Convert `hpir_ennreal` to `ℝ`:
  ennreal_to_real at hpir_ennreal
  have hsum_le :
      (∑ k : Fin (Fintype.card S),
        (((ProbComp.eval (P.serverQuery (eS.symm k) i)).bind
          fun q => ProbComp.eval (smoothSlotCoins P i₀ i (eS.symm k) q)) none).toReal) ≤
        Fintype.card S * (δ : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun k _ => hfail_le k
  linarith [hrec x i]

/-- **GKST Lemma 7.1 (general `k = |S|` servers)**: a one-round PIR scheme `P` whose server query
distributions are `δ`-close (`CloseTo`) to those at the reference index `i₀` (in particular when
pairwise `δ`-close) and which recovers each bit with probability at least `1 / 2 + ε` yields a
`(|S|, |S| + 1, ε - |S| · δ / 2)`-smooth decoder for `smoothCode P i₀` (with codeword length
`≤ (|S| + 1) · |S| · |Q|`)
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
theorem isSmoothDecoder_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * (δ : ℝ) / 2) (smoothDecoder P i₀) where
  isQueryBounded := isQueryBounded_smoothDecoder P i₀
  isNonadaptive := isNonadaptive_smoothDecoder P i₀
  correct := toReal_decodeLaw_smoothDecoder_ge P i₀ hpriv hrec
  smooth x i j := expectedReads_smoothDecoder_le P i₀ (smoothCode P i₀ x) i j

/-- **GKST Lemma 7.1 (two servers)**: a `(1 - δ)`-statistically-private two-server PIR scheme with
recovery probability at least `1 / 2 + ε` yields a `(2, 3, ε - δ)`-smooth code of length at most
`6 · |Q|` [GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
theorem isSmoothDecoder_smoothDecoder_two (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (hS : Fintype.card S = 2) (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) 2 3 (ε - (δ : ℝ)) (smoothDecoder P i₀) := by
  simpa [hS, mul_div_cancel_left₀ (δ : ℝ) two_ne_zero, two_add_one_eq_three] using
    isSmoothDecoder_smoothDecoder P i₀ hpriv hrec

/-! ### Perfect-privacy specializations (`δ = 0`) -/

/-- Under perfect privacy (`P.IsPrivate`), `smoothDecoder P i₀` never enters failure mode, so its
output law on `smoothCode P i₀ x` equals `ProbComp.eval (P.run x i)` exactly. -/
theorem decodeLaw_smoothDecoder_of_isPrivate (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate) (i₀ : ι) (x : ι → Bool) (i : ι) :
    decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) = ProbComp.eval (P.run x i) := by
  let eS := Fintype.equivFin S
  ext b
  rw [decodeLaw_smoothDecoder_eq_bind_smoothJoint, P.eval_run, ← smoothJoint_map_fst,
    PMF.map_comp, PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support (smoothJoint P i₀ i) fun p hp => ?_
  have hall : ∀ k, (p.2 k).isSome := fun k => by
    by_contra hk
    have hnone : p.2 k = none := Option.not_isSome_iff_eq_none.mp hk
    have hmem := mem_support_smoothJoint_slot P i₀ i hp k
    rw [hnone, PMF.mem_support_iff, eval_smoothSlotCoins_none] at hmem
    have hkeep : smoothKeepRatio P i₀ i (eS.symm k) (p.1.2 (eS.symm k)) = 1 := by
      simp [smoothKeepRatio_eq,
        ProbComp.evalRat_eq_of_eval_eq (hpriv.eval_serverQuery_eq _ i i₀)]
    rw [hkeep, ProbComp.eval_bernoulliRat_of_one_le le_rfl] at hmem
    exact hmem (by simp [PMF.pure_apply])
  simp only [dite_eq_left hall, Function.comp_apply, smoothCode_get_eq_answer P i₀ x i hp hall]

/-- **Perfect-privacy PIR-to-smooth-code converse** (`δ = 0` specialization of GKST Lemma 7.1;
at `|S| = 2`, [Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]): a perfectly
private `k`-server PIR scheme with recovery probability at least `1 / 2 + ε` yields a
`(|S|, |S| + 1, ε)`-smooth decoder for `smoothCode P i₀` (with codeword length
`≤ (|S| + 1) · |S| · |Q|`). -/
theorem isSmoothDecoder_smoothDecoder_of_isPrivate (P : Scheme ι S R Q A)
    [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate) (i₀ : ι)
    {ε : ℝ} (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1) ε
      (smoothDecoder P i₀) := by
  simpa using
    isSmoothDecoder_smoothDecoder P i₀ (hpriv.isStatPrivate_zero.isStatPrivateAt i₀) hrec

/-- Perfectly correct and perfectly private `k`-server PIR yields a `(|S|, |S| + 1, 1 / 2)`-smooth
code of length at most `(|S| + 1) · |S| · |Q|`
(converse to `PIR.SmoothCode.hasScheme_ofDecoder`). -/
theorem isSmoothDecoder_smoothDecoder_of_isCorrect (P : Scheme ι S R Q A)
    [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] (hcorrect : P.IsCorrect)
    (hpriv : P.IsPrivate) (i₀ : ι) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1) (1 / 2)
      (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder_of_isPrivate P hpriv i₀ hcorrect.recovers

/-! ### Predetermined answer coordinates (GKST Lemma 7.1, item 2) -/

/-- **Predetermined answer-coordinate preservation**
([GKST, Lemma 7.1, item 2][GoldreichKarloffSchulmanTrevisan2006]): when `P.reconstruct i r` inspects
at most a predetermined coordinate subset `sel i r s : Finset κ` of each server's answer
`a s : κ → γ` (for example, `k` predetermined bit positions out of an `a`-bit answer), masking
every coordinate outside `sel i st.state s` in the retrieved codeword symbols with any `pad : γ`
leaves `smoothDecoder P i₀ i` unchanged. Together with `smoothCoins P i₀ i`, this exhibits both the
queried codeword positions `st.slots` and the predetermined coordinate subsets `sel i st.state s`
for each coin draw `st`. -/
theorem smoothDecoder_eq_of_predetermined {κ γ : Type} [DecidableEq κ]
    (P : Scheme ι S R Q (κ → γ)) [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι)
    (sel : ι → R → S → Finset κ) (pad : γ)
    (hpred : ∀ i r (a a' : S → κ → γ),
      (∀ s, ∀ b ∈ sel i r s, a s b = a' s b) → P.reconstruct i r a = P.reconstruct i r a')
    (i : ι) :
    smoothDecoder P i₀ i = (do
      let st ← sample (smoothCoins P i₀ i)
      if h : ∀ idx, (st.slots idx).isSome then
        let ans ← readAll fun idx => (st.slots idx).get (h idx)
        let masked : S → κ → γ := fun s b =>
          if b ∈ sel i st.state s then ans (Fintype.equivFin S s) b else pad
        pure (P.reconstruct i st.state masked)
      else
        pure st.guess) := by
  simp only [smoothDecoder]
  congr 1 with st
  split_ifs with h
  · congr 1 with ans
    refine congrArg pure (hpred i st.state _ _ fun s b hb => ?_)
    simp [hb]
  · rfl

/-! ### Single-server noisy and statistically-private answer-size lower bounds -/

/-- **Noisy / statistically-private single-server PIR answer-size lower bound** (combining GKST
Lemma 7.1 at `|S| = 1` with `Code.IsSmoothDecoder.four_mul_card_mul_sq_le` from `OneQuery.lean`):
any one-server PIR scheme over a finite query set whose query distributions are pairwise `δ`-close
and which recovers each database bit with probability at least `1 / 2 + ε` (`δ / 2 ≤ ε`)
has answer alphabet size satisfying `|ι| · (ε - δ / 2)² ≤ |A| - 1`. -/
theorem card_mul_sq_le_card_answer_sub_one_of_statPrivate (P : Scheme ι S R Q A)
    [Fintype ι] [Unique S] [Finite Q] [Fintype A] [Nonempty A] {δ : ℝ≥0} {ε : ℝ}
    (hε : (δ : ℝ) / 2 ≤ ε)
    (hpriv : P.IsStatPrivate δ) (hrec : P.Recovers ε) :
    (Fintype.card ι : ℝ) * (ε - (δ : ℝ) / 2) ^ 2 ≤ Fintype.card A - 1 := by
  classical
  let _ : Fintype S := Unique.fintype
  cases nonempty_fintype Q
  rcases isEmpty_or_nonempty ι with hι | hne
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_nonneg, Nat.one_le_cast]
    exact Fintype.card_pos
  · obtain ⟨i₀⟩ := hne
    have hsm := isSmoothDecoder_smoothDecoder P i₀ (hpriv.isStatPrivateAt i₀) hrec
    simp only [Fintype.card_unique, Nat.cast_one, one_add_one_eq_two, one_mul] at hsm
    linarith [hsm.four_mul_card_mul_sq_le (sub_nonneg.mpr hε)]

/-- **Noisy perfectly-private single-server PIR answer-size lower bound** (`δ = 0` case of
`card_mul_sq_le_card_answer_sub_one_of_statPrivate`): any perfectly private one-server PIR scheme
over a finite query set recovering each bit with probability at least `1 / 2 + ε` (`0 ≤ ε`)
satisfies `|ι| · ε² ≤ |A| - 1`. -/
theorem card_mul_sq_le_card_answer_sub_one_of_isPrivate (P : Scheme ι S R Q A)
    [Fintype ι] [Unique S] [Finite Q] [Fintype A] [Nonempty A] (hpriv : P.IsPrivate) {ε : ℝ}
    (hε : 0 ≤ ε) (hrec : P.Recovers ε) :
    (Fintype.card ι : ℝ) * ε ^ 2 ≤ Fintype.card A - 1 := by
  simpa using card_mul_sq_le_card_answer_sub_one_of_statPrivate P
    (by simpa using hε) hpriv.isStatPrivate_zero hrec

end SmoothDecoder

end Cslib.Crypto.Protocols.PIR
