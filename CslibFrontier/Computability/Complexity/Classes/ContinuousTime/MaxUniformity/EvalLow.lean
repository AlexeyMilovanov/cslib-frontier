/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder

/-!
# Semantic specification and lower-layer evaluation (`evalL_0`–`evalL_7`) for `maxTC`

Defines the target Boolean predicate hierarchy (`pFirstFalse` through `pBoundedLenQ`), the
semantic evaluator `evalL`, wire valuation `maxVal`, gate-level evaluation helpers `evalGate_*`,
and correctness of layers `0`–`7`.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 5b: Semantic evaluation of `maxTC` -/

/-- Safe bit lookup `x[i]` for `x : BitString N`, returning `false` out of bounds. -/
@[expose] def xBit {N : ℕ} (x : BitString N) (i : ℕ) : Bool :=
  if h : i < N then x ⟨i, h⟩ else false

/-- Predicate holding when `b` is the first `false` bit of `x`. -/
@[expose] def pFirstFalse {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && !xBit x b && decide (∀ r < b, xBit x r = true)

/-- Predicate checking that `x[b..c]` is an odd-length delimited frame span. -/
@[expose] def pTermSpan {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < c ∧ c < N ∧ (c - b) % 2 = 1) && !xBit x b && !xBit x c &&
    decide (∀ r < c, b < r → xBit x r = true)

/-- Predicate marking a frame terminator at index `b` in `x`. -/
@[expose] def pIsTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ q < b, pTermSpan x q b = true)

/-- Bitwise equality test between `x[b + d]` and `x[c + d]`. -/
@[expose] def pEqBit {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ c < N ∧ d < N ∧ b + d < N ∧ c + d < N) &&
    decide (xBit x (b + d) = xBit x (c + d))

/-- Predicate checking that `x` begins with an even-length unary prefix `1^{2j} 0`. -/
@[expose] def pValidPrefix {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N, 2 * j + 1 < N ∧ pFirstFalse x (2 * j) = true)

/-- Predicate marking a frame-start index `b` in `x`. -/
@[expose] def pIsStart {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && (pFirstFalse x (b - 1) || pIsTerm x (b - 1))

/-- Predicate checking that at least one frame terminator occurs before `N - 1`. -/
@[expose] def pTwoOrMore {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ j < N - 1, pIsTerm x j = true)

/-- Threshold predicate checking `c ≤ ∑_{j < b} (pIsTerm x j).toNat`. -/
@[expose] def pCountGe {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c ≤ N) && decide (c ≤ ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

/-- Predicate checking that `(b, c)` bounds a minimal frame in `x`. -/
@[expose] def pIsFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsStart x b && pIsTerm x c &&
    decide (∀ r, b ≤ r → r < c → pIsTerm x r = false)

/-- Predicate checking positive-integer payload invariants on frame `(b, c)`. -/
@[expose] def pGoodData {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0) &&
    !xBit x (b + 1) && xBit x (c - 1)

/-- Predicate checking that frame `(b, c)` strictly beats frame starting at `a` at bit `d`. -/
@[expose] def pWinsAt {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧ 3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧
    a + (c - b) < N) &&
    !xBit x (a + d) && xBit x (b + d) &&
    decide (∀ δ' < c - b, d < δ' → δ' % 2 = 1 → xBit x (a + δ') = xBit x (b + δ'))

/-- Predicate checking that equal-length frame `(c, d)` strictly beats frame starting at `b`. -/
@[expose] def pSameLenBeats {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N) &&
    decide (∃ δ < d - c, 3 ≤ δ ∧ δ % 2 = 1 ∧ pWinsAt x b c d δ = true)

/-- Predicate checking whether some frame in `x` has length `b`. -/
@[expose] def pLenExists {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, 1 ≤ s ∧ s + b < N ∧ pIsFrame x s (s + b) = true)

/-- Predicate detecting malformed frames `(b, c)` in `x`. -/
@[expose] def pBadFrame {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  if b = c then decide (1 ≤ b ∧ b < N) && pIsStart x b && pIsTerm x b
  else decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pGoodData x b c

/-- Predicate checking whether some frame in `x` has length at least `b`. -/
@[expose] def pLenGe {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b ≤ N) && decide (∃ d < N, b ≤ d ∧ pLenExists x d = true)

/-- Predicate checking that start `b` is either `c`, `0`, not a matching frame, or beaten by
`(c, d)`. -/
@[expose] def pBeatsOrNotFrame {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (b < N ∧ 1 ≤ c ∧ c < d ∧ d < N) &&
    (decide (b = c) || decide (b = 0) ||
      (if b + (d - c) < N then !pIsFrame x b (b + (d - c)) || pSameLenBeats x b c d else true))

/-- Equality test `c = ∑_{j < b} (pIsTerm x j).toNat`. -/
@[expose] def pCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b ≤ N ∧ c < N) && decide (c = ∑ j ∈ Finset.range b, (pIsTerm x j).toNat)

/-- Predicate detecting any malformed frame starting at `b`. -/
@[expose] def pBadAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrame x b p = true)

/-- Predicate checking that frame `(b, c)` beats all other equal-length frames. -/
@[expose] def pAllSameLenBeats {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && decide (∀ s' < N, pBeatsOrNotFrame x s' b c = true)

/-- Predicate checking equality of frame `(b, c)`'s integer magnitude with `B`. -/
@[expose] def pEqB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)) &&
    decide (∀ j < B.size, xBit x (b + 3 + 2 * j) = B.testBit j)

/-- Predicate detecting any malformed frame anywhere in `x`. -/
@[expose] def pAnyBad {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadAtS x s = true)

/-- Predicate checking that `(b, c)` is the unique strictly maximum frame in `x`. -/
@[expose] def pStrictMax {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLenGe x (c - b + 1) &&
    pAllSameLenBeats x b c

/-- Predicate checking that frame `(b, c)` is strictly less than `B` at bit `d`. -/
@[expose] def pLtBAt (B : ℕ) {N : ℕ} (x : BitString N) (b c d : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧ d < B.size ∧
    B.testBit d = true) &&
    !xBit x (b + 3 + 2 * d) &&
    decide (∀ j < B.size - d, 1 ≤ j → xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))

/-- Predicate checking whether `b` starts the strictly maximum frame. -/
@[expose] def pStrictMaxAtS {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < N) && decide (∃ p < N, pStrictMax x b p = true)

/-- Predicate checking whether `b` ends the strictly maximum frame. -/
@[expose] def pMaxTerm {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ s < N, pStrictMax x s b = true)

/-- Predicate checking whether frame `(b, c)` encodes an integer `≤ B`. -/
@[expose] def pLeB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) &&
    (decide (c - b < 2 * (B.size + 1)) ||
      (decide (c - b = 2 * (B.size + 1)) &&
        (pEqB B x b c || decide (∃ i < B.size, pLtBAt B x b c i = true))))

/-- Predicate checking existence of a strictly maximum frame in `x`. -/
@[expose] def pUniqueMax {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pStrictMaxAtS x s = true)

/-- Core validity predicate for `encProd encUnary encIntList` inputs. -/
@[expose] def pValidCore {N : ℕ} (x : BitString N) : Bool :=
  pValidPrefix x && (decide (0 < N) && pIsTerm x (N - 1)) && pTwoOrMore x && !pAnyBad x &&
    pUniqueMax x

/-- Predicate detecting a frame `(b, c)` violating the upper bound `B`. -/
@[expose] def pBadFrameB (B : ℕ) {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (1 ≤ b ∧ b < c ∧ c < N) && pIsFrame x b c && !pLeB B x b c

/-- Predicate checking that `b` ends the unique maximum frame and has `c` terminators before it. -/
@[expose] def pMaxTermCountEq {N : ℕ} (x : BitString N) (b c : ℕ) : Bool :=
  decide (b < N ∧ c < N) && pMaxTerm x b && pCountEq x b c

/-- Predicate checking whether entry index `b` holds the unique maximum. -/
@[expose] def pIndicatorMaxHit {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pMaxTermCountEq x p b = true)

/-- Predicate detecting a bound violation starting at `b`. -/
@[expose] def pBadBAtS (B : ℕ) {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (b < N) && decide (∃ p < N, pBadFrameB B x b p = true)

/-- Payload predicate for `MaxTCQuery.shape` and `MaxTCQuery.shapeB`. -/
@[expose] def pShapeQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b + 1)

/-- Payload predicate for `MaxTCQuery.indicatorLen`. -/
@[expose] def pIndicatorLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1)

/-- Payload predicate for `MaxTCQuery.indicatorBit`. -/
@[expose] def pIndicatorBitQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) && pCountGe x N (b / 17 + 1) &&
    if b % 17 = 7 then pIndicatorMaxHit x (b / 17) else decide (delimit2BitNat (b % 17) = 1)

/-- Cell predicate for bounded-entry parameter bit queries. -/
@[expose] def pBoundedBitCell {N : ℕ} (x : BitString N) (a b c d : ℕ) : Bool :=
  decide (2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧
    2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
    a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3) &&
    pIsFrame x b c && pCountEq x b d &&
    let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
    if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
    else if off < 2 * (c - b + 1) + 2 then true else false

/-- Predicate detecting any entry exceeding `B` in `x`. -/
@[expose] def pAnyBadB (B : ℕ) {N : ℕ} (x : BitString N) : Bool :=
  decide (∃ s < N, pBadBAtS B x s = true)

/-- Payload predicate for `MaxTCQuery.boundedLen`. -/
@[expose] def pBoundedLenQ {N : ℕ} (x : BitString N) (b : ℕ) : Bool :=
  decide (2 * b + 1 < N) && pFirstFalse x (2 * b) &&
    decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat)

/-- Semantic value of gate `(l, a, b, c, d)` in `maxTC q` on input `x`. -/
@[expose] def evalL (q : MaxTCQuery) (l N : ℕ) (x : BitString N) (a b c d : ℕ) : Bool :=
  match l with
  | 0 => if a = 0 then true else if a = 1 then false
    else if a = 2 ∧ b < N then !xBit x b else false
  | 1 =>
    if a = 0 ∧ b < N then pFirstFalse x b
    else if a = 1 ∧ b < c ∧ c < N ∧ (c - b) % 2 = 1 then pTermSpan x b c
    else if a = 2 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      xBit x (b + d) && xBit x (c + d)
    else if a = 3 ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N then
      !xBit x (b + d) && !xBit x (c + d)
    else false
  | 2 => if a = 0 ∧ b < N then pIsTerm x b else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      pEqBit x b c d else if a = 2 then pValidPrefix x else false
  | 3 =>
    if a = 0 ∧ b < N then !pIsTerm x b else if a = 1 ∧ 1 ≤ b ∧ b < N then pIsStart x b
    else if a = 2 then pTwoOrMore x
    else if a = 3 ∧ b ≤ N ∧ c ≤ N then pCountGe x b c else false
  | 4 =>
    if a = 0 ∧ 1 ≤ b ∧ b < c ∧ c < N then pIsFrame x b c
    else if a = 1 ∧ b ≤ N ∧ c ≤ N then !pCountGe x b c
    else if a = 2 ∧ 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0 then pGoodData x b c
    else false
  | 5 => pWinsAt x a b c d
  | 6 =>
    if a = 0 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N then
      pSameLenBeats x b c d
    else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pIsFrame x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then !pGoodData x b c
    else if a = 3 ∧ b < N then pLenExists x b else false
  | 7 =>
    if a = 0 ∧ 1 ≤ b ∧ b ≤ c ∧ c < N then pBadFrame x b c
    else if a = 1 ∧ b ≤ N then pLenGe x b
    else if a = 2 ∧ b < N ∧ 1 ≤ c ∧ c < d ∧ d < N then pBeatsOrNotFrame x b c d
    else if a = 3 ∧ b ≤ N ∧ c < N then pCountEq x b c else false
  | 8 =>
    if a = 0 ∧ b < N then pBadAtS x b else if a = 1 ∧ b ≤ N then !pLenGe x b
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then pAllSameLenBeats x b c
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pEqB B x b c | none => false
    else false
  | 9 =>
    if a = 0 then pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then pStrictMax x b c
    else if a = 2 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLtBAt B x b c d | none => false
    else false
  | 10 =>
    if a = 0 then !pAnyBad x else if a = 1 ∧ 1 ≤ b ∧ b < N then pStrictMaxAtS x b
    else if a = 2 ∧ b < N then pMaxTerm x b
    else if a = 3 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pLeB B x b c | none => false
    else false
  | 11 =>
    if a = 0 then pUniqueMax x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => !pLeB B x b c | none => true
    else if a = 2 ∧ b < N ∧ c < N then pMaxTermCountEq x b c else false
  | 12 =>
    if a = 0 then pValidCore x else if a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N then
      match q.bound? with | some B => pBadFrameB B x b c | none => pIsFrame x b c
    else if a = 2 ∧ b < N then pIndicatorMaxHit x b else false
  | 13 =>
    if a = 0 ∧ b < N then
      match q.bound? with
      | some B => pBadBAtS B x b
      | none => decide (∃ p < N, pIsFrame x b p = true)
    else if a = 1 ∧ 2 * b + 1 < N then pShapeQ x b
    else if a = 2 ∧ 2 * b + 1 < N then pIndicatorLenQ x b
    else if a = 3 ∧ 2 * b + 1 < N then pIndicatorBitQ x b else false
  | 14 => pBoundedBitCell x a b c d
  | 15 =>
    if a = 0 then
      match q.bound? with
      | some B => pAnyBadB B x
      | none => decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 then decide (∃ k < N, pShapeQ x k = true)
    else if a = 2 then decide (∃ k < N, pIndicatorLenQ x k = true)
    else if a = 3 then decide (∃ k < N, pIndicatorBitQ x k = true) else false
  | 16 =>
    if a = 0 then
      match q.bound? with
      | some B => !pAnyBadB B x
      | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N ∧ d < N then
      decide (∃ t < N, pBoundedBitCell x b c d t = true)
    else if a = 2 ∧ 2 * b + 1 < N then pBoundedLenQ x b else false
  | 17 =>
    if a = 0 then
      pValidCore x &&
        match q.bound? with
        | some B => !pAnyBadB B x
        | none => !decide (∃ s < N, ∃ p < N, pIsFrame x s p = true)
    else if a = 1 ∧ b < N ∧ c < N then
      decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b c p t = true) = true)
    else if a = 2 then decide (∃ k < N, pBoundedLenQ x k = true) else false
  | 18 =>
    if a = 0 ∧ b < N then
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else false
  | 19 =>
    if a = 0 ∧ 2 * b + 1 < N then
      pFirstFalse x (2 * b) &&
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true)
    else false
  | 20 =>
    if a = 0 then
      decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
        decide (∃ s < N, decide (∃ p < N,
          decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
    else false
  | _ =>
    if a = 0 then
      let validOk :=
        match q.bound? with
        | some B => pValidCore x && !pAnyBadB B x
        | none => pValidCore x
      let payOk :=
        match q with
        | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
        | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
        | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
        | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
        | .boundedBit _ =>
          decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
            decide (∃ s < N, decide (∃ p < N,
              decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
      validOk && payOk
    else false

/-- Semantic wire valuation for `maxTC q` on input `x`. -/
@[expose] def maxVal (q : MaxTCQuery) (N : ℕ) (x : BitString N) (w : ℕ) : Bool :=
  if h : w < N then x ⟨w, h⟩
  else
    let g := w - N
    evalL q (layerIdx g N) N x (coordA g N) (coordB g N) (coordC g N) (coordD g N)

/-- Wire valuation on an input wire `i < N`. -/
theorem maxVal_lt {q : MaxTCQuery} {N : ℕ} {x : BitString N} {i : ℕ} (hi : i < N) :
    maxVal q N x i = xBit x i := by
  simp [maxVal, xBit, hi]

/-- Wire valuation on a packed gate wire `wire4 N l a b c d`. -/
theorem maxVal_wire4 (q : MaxTCQuery) {N l a b c d : ℕ} (x : BitString N)
    (ha : a < N + 4) (hb : b < N + 4) (hc : c < N + 4) (hd : d < N + 4) :
    maxVal q N x (wire4 N l a b c d) = evalL q l N x a b c d := by
  have hs_pos : 0 < stride4 N := stride4_pos N
  have hp : pack4 N a b c d < stride4 N := pack4_lt_stride4 ha hb hc hd
  have hu := unpack4_pack4 (d := d) ha hb hc
  have hge : ¬ wire4 N l a b c d < N := by dsimp [wire4]; omega
  have hsub : wire4 N l a b c d - N = l * stride4 N + pack4 N a b c d := by dsimp [wire4]; omega
  have hdiv : (l * stride4 N + pack4 N a b c d) / stride4 N = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod : (l * stride4 N + pack4 N a b c d) % stride4 N = pack4 N a b c d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [maxVal, hge, ↓reduceDIte, hsub, layerIdx, coordA, coordB, coordC, coordD,
    hdiv, hmod, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-- Valuation of the constant `true` wire. -/
theorem maxVal_constTrue (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constTrueW N) = true := by
  rw [constTrueW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]; rfl

/-- Valuation of the constant `false` wire. -/
theorem maxVal_constFalse (q : MaxTCQuery) {N : ℕ} (x : BitString N) :
    maxVal q N x (constFalseW N) = false := by
  rw [constFalseW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]; rfl

/-- Valuation of the negated input wire `negInputW N i`. -/
theorem maxVal_negInput (q : MaxTCQuery) {N i : ℕ} (x : BitString N) (hi : i < N) :
    maxVal q N x (negInputW N i) = !xBit x i := by
  rw [negInputW, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp [evalL, hi]

private theorem weight_countGe_split {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N)
    (f : ℕ → Bool) :
    BitString.weight (fun j : Fin (2 * N) =>
      if j.val < b then f j.val else if j.val < b + (N - c) then true else false) =
      (∑ j ∈ Finset.range b, (f j).toNat) + (N - c) := by
  rw [BitString.weight_eq_sum_toNat,
    Fin.sum_univ_eq_sum_range (fun k =>
      (if k < b then f k else if k < b + (N - c) then true else false).toNat)]
  have hsplit : 2 * N = b + (N - c) + (2 * N - (b + (N - c))) := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range b,
      (if j < b then f j else if j < b + (N - c) then true else false).toNat =
      ∑ j ∈ Finset.range b, (f j).toNat :=
    Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
  have h2 : ∑ j ∈ Finset.range (N - c),
      (if b + j < b then f (b + j) else if b + j < b + (N - c) then true else false).toNat =
      N - c := by
    calc ∑ j ∈ Finset.range (N - c), _ = ∑ _ ∈ Finset.range (N - c), 1 :=
          Finset.sum_congr rfl fun j hj => by
            have hj' := Finset.mem_range.mp hj
            simp [show ¬ b + j < b by omega, show b + j < b + (N - c) by omega]
      _ = N - c := by simp
  have h3 : ∑ j ∈ Finset.range (2 * N - (b + (N - c))),
      (if b + (N - c) + j < b then f (b + (N - c) + j) else
        if b + (N - c) + j < b + (N - c) then true else false).toNat = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [show ¬ b + (N - c) + j < b by omega, show ¬ b + (N - c) + j < b + (N - c) by omega]
  rw [h1, h2, h3, Nat.add_zero]

private theorem evalGate_op {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) {c' : ℕ} (hc : L.opCode N a b c d = c') :
    Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) =
      Unbounded.extInterpretation majority (extOpOfCode c')
        (fun j => maxVal q N x (L.wire N a b c d j.val)) := by
  change Unbounded.extInterpretation majority (extOpOfCode (L.opCode N a b c d))
      (fun j => maxVal q N x (L.wire N a b c d j.val)) = _
  rw [hc]

/-- Evaluation helper for a `0`-ary disjunction gate. -/
theorem evalGate_or0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 0) :
    false = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or]
  exact (decide_eq_false fun ⟨j, _⟩ => Nat.not_lt_zero _ j.isLt).symm

/-- Evaluation helper for a `0`-ary conjunction gate. -/
theorem evalGate_and0 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 0) :
    true = Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
      (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and]
  exact (decide_eq_true fun j => absurd j.isLt (Nat.not_lt_zero _)).symm

/-- Evaluation helper for a unary negation gate. -/
theorem evalGate_not {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opNot) :
    (!maxVal q N x (L.wire N a b c d 0)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_zero, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_not]
  rfl

/-- Evaluation helper for a `2`-ary conjunction gate. -/
theorem evalGate_and2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 2) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp [Fin.forall_fin_two]

private theorem evalGate_or2 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opOr 2) :
    (maxVal q N x (L.wire N a b c d 0) || maxVal q N x (L.wire N a b c d 1)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp [Fin.exists_fin_two]

/-- Evaluation helper for a `3`-ary conjunction gate. -/
theorem evalGate_and3 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 3) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

/-- Evaluation helper for a `5`-ary conjunction gate. -/
theorem evalGate_and5 {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hc : L.opCode N a b c d = opAnd 5) :
    (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2) && maxVal q N x (L.wire N a b c d 3) &&
      maxVal q N x (L.wire N a b c d 4)) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ j => by fin_cases j <;> assumption,
    fun h => ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩⟩

/-- Evaluation helper for an `M`-ary existential disjunction gate. -/
theorem evalGate_or_exists {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opOr M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∃ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_or, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, hp⟩ => ⟨⟨j, hj⟩, (hw j hj).trans hp⟩,
    fun ⟨j, hj⟩ => ⟨j.val, j.isLt, (hw j.val j.isLt).symm.trans hj⟩⟩

/-- Evaluation helper for an `M`-ary universal conjunction gate. -/
theorem evalGate_and_forall {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (M : ℕ) (hc : L.opCode N a b c d = opAnd M)
    (pred : ℕ → Bool) (hw : ∀ j < M, maxVal q N x (L.wire N a b c d j) = pred j) :
    decide (∀ j < M, pred j = true) =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) := by
  rw [evalGate_op L x q hc, extOpOfCode_and, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_and, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h j => (hw j.val j.isLt).trans (h j.val j.isLt),
    fun h j hj => (hw j hj).symm.trans (h ⟨j, hj⟩)⟩

/-- Shared evaluation helper when `evalL` is `false` and `L.opCode` is `opOr 0`. -/
theorem evalGate_false {l : ℕ} (L : GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (heval : evalL q l N x a b c d = false)
    (hop : L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d =
      Unbounded.extInterpretation majority ((⟨l, L⟩ : Σ l, GateLayer l).2.op N a b c d)
        (fun j => maxVal q N x ((⟨l, L⟩ : Σ l, GateLayer l).2.wire N a b c d j.val)) :=
  heval.trans (evalGate_or0 L x q hop)

/-- Three-branch coordinate-`a` dispatch helper for `evalL`. -/
theorem evalL_cases3 {l : ℕ} (L : GateLayer l) (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hl : getLayer q l = ⟨l, L⟩)
    (h0 : evalL q l N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 0 b c d j.val)))
    (h1 : evalL q l N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 1 b c d j.val)))
    (h2 : evalL q l N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 2 b c d j.val)))
    (heval : a ≠ 0 → a ≠ 1 → a ≠ 2 → evalL q l N x a b c d = false)
    (hop : a ≠ 0 → a ≠ 1 → a ≠ 2 → L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h0
  rcases eq_or_ne a 1 with rfl | ha1
  · exact h1
  rcases eq_or_ne a 2 with rfl | ha2
  · exact h2
  rw [hl]
  exact evalGate_false L x q (heval ha0 ha1 ha2) (hop ha0 ha1 ha2)

/-- Four-branch coordinate-`a` dispatch helper for `evalL`. -/
theorem evalL_cases4 {l : ℕ} (L : GateLayer l) (q : MaxTCQuery) {N a b c d : ℕ}
    (x : BitString N) (hl : getLayer q l = ⟨l, L⟩)
    (h0 : evalL q l N x 0 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 0 b c d j.val)))
    (h1 : evalL q l N x 1 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 1 b c d j.val)))
    (h2 : evalL q l N x 2 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 2 b c d j.val)))
    (h3 : evalL q l N x 3 b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N 3 b c d j.val)))
    (heval : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → evalL q l N x a b c d = false)
    (hop : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority
      ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact h0
  rcases eq_or_ne a 1 with rfl | ha1
  · exact h1
  rcases eq_or_ne a 2 with rfl | ha2
  · exact h2
  rcases eq_or_ne a 3 with rfl | ha3
  · exact h3
  rw [hl]
  exact evalGate_false L x q (heval ha0 ha1 ha2 ha3) (hop ha0 ha1 ha2 ha3)

/-- Layer `0` semantic gate evaluation. -/
theorem evalL_0 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 0 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 0).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 0).2.wire N a b c d j.val)) := by
  rw [getLayer_0]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [← evalGate_and0 layer0 x q (by simp [layer0])]
    simp [evalL]
  rcases eq_or_ne a 1 with rfl | h1
  · rw [← evalGate_or0 layer0 x q (by simp [layer0])]
    simp [evalL]
  by_cases h2 : a = 2 ∧ b < N
  · rw [← evalGate_not layer0 x q (by simp [layer0, h2.1, h2.2])]
    simp [evalL, layer0, h2.1, h2.2, maxVal_lt h2.2]
  · exact evalGate_false layer0 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by
        dsimp only [layer0]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem pTermSpan_iff_forall {N b c : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N) (hpar : (c - b) % 2 = 1) :
    pTermSpan x b c = decide (∀ j < c - b + 1,
      (if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pTermSpan, hbc, hcN, hpar, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_,
    fun h => ⟨⟨by simpa using h 0 (by omega), ?_⟩, ?_⟩⟩
  · split_ifs with h0 hjc <;> [exact h1; exact h3 (b + j) (by omega) (by omega); exact h2]
  · simpa [show c - b ≠ 0 by omega] using h (c - b) (by omega)
  · exact fun r hbr hrc => by
      simpa [show r - b ≠ 0 by omega, show r - b < c - b by omega,
        show b + (r - b) = r by omega] using h (r - b) (by omega)

private theorem evalL_1_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 0 b c d j.val)) := by
  rw [getLayer_1]
  by_cases hb : b < N
  · rw [← evalGate_and_forall layer1 x q (b + 1) (by simp [layer1, hb])
        (fun j => if j < b then xBit x j else !xBit x b)
        (fun j _ => by
          dsimp [layer1]
          simp only [decide_eq_true_eq]
          split_ifs with hjb
          · exact maxVal_lt (hjb.trans hb)
          · exact maxVal_negInput q x hb)]
    have hlhs : evalL q 1 N x 0 b c d = pFirstFalse x b := by
      simp only [evalL]
      rw [ite_eq_left ⟨trivial, hb⟩]
    rw [hlhs, Bool.eq_iff_iff]
    simp only [pFirstFalse, hb, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact ⟨fun ⟨hx, hr⟩ j hj => by split_ifs with hjb <;> [exact hr j hjb; simp [hx]],
      fun h => ⟨by simpa using h b (by omega),
        fun r hr => by simpa [hr] using h r (by omega)⟩⟩
  · exact evalGate_false layer1 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by simp [layer1, hb])

private theorem evalL_1_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 1 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N 1 b c d j.val)) := by
  rw [getLayer_1]
  by_cases hcond : b < c ∧ c < N ∧ (c - b) % 2 = 1
  · rcases hcond with ⟨hbc, hcN, hpar⟩
    rw [← evalGate_and_forall layer1 x q (c - b + 1) (by simp [layer1, hbc, hcN, hpar])
        (fun j => if j = 0 then !xBit x b else if j < c - b then xBit x (b + j) else !xBit x c)
        (fun j _ => by
          dsimp [layer1]
          simp only [decide_eq_true_eq]
          split_ifs
          · exact maxVal_negInput q x (hbc.trans hcN)
          · exact maxVal_lt (by omega)
          · exact maxVal_negInput q x hcN)]
    simpa [evalL, hbc, hcN, hpar] using pTermSpan_iff_forall x hbc hcN hpar
  · exact evalGate_false layer1 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer1, opAnd, opOr]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_1_a23 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (h0 : a ≠ 0) (h1 : a ≠ 1) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  rw [getLayer_1]
  by_cases hcond : (a = 2 ∨ a = 3) ∧ b < N ∧ c < N ∧ b + d < N ∧ c + d < N
  · rcases hcond with ⟨ha, hb, hc, hbd, hcd⟩
    rw [← evalGate_and2 layer1 x q
      (by rcases ha with rfl | rfl <;> simp [layer1, hb, hc, hbd, hcd])]
    rcases ha with rfl | rfl <;>
      simp [evalL, layer1, hb, hc, hbd, hcd, maxVal_lt hbd, maxVal_lt hcd,
        maxVal_negInput q x hbd, maxVal_negInput q x hcd]
  · exact evalGate_false layer1 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (fun h => h0 h.1), ite_eq_right (fun h => h1 h.1),
          ite_eq_right (fun h => hcond ⟨Or.inl h.1, h.2⟩),
          ite_eq_right (fun h => hcond ⟨Or.inr h.1, h.2⟩)])
      (by
        dsimp only [layer1]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

/-- Layer `1` semantic gate evaluation. -/
theorem evalL_1 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 1 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 1).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 1).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_1_a0 q x
  rcases eq_or_ne a 1 with rfl | h1
  · exact evalL_1_a1 q x
  exact evalL_1_a23 q x h0 h1

private theorem evalL_2_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 0 b c d j.val)) := by
  rw [getLayer_2]
  by_cases hb : b < N
  · rw [← evalGate_or_exists layer2 x q b (by simp [layer2, hb]) (fun r => pTermSpan x r b)
        (fun r hr => by
          dsimp [layer2]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          by_cases hp : (b - r) % 2 = 1
          · simp [evalL, hb, hr, hp]
          · simp [evalL, pTermSpan, hp])]
    simp [evalL, pIsTerm, hb]
  · exact evalGate_false layer2 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (by simp [layer2, hb])

private theorem evalL_2_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 1 b c d j.val)) := by
  rw [getLayer_2]
  by_cases hcond : b < N ∧ c < N ∧ d < N
  · rcases hcond with ⟨hb, hc, hd⟩
    rw [← evalGate_or2 layer2 x q (by simp [layer2, hb, hc, hd])]
    dsimp [layer2]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    by_cases hbd : b + d < N <;> by_cases hcd : c + d < N <;>
      simp [evalL, pEqBit, hb, hc, hd, hbd, hcd]
    cases xBit x (b + d) <;> cases xBit x (c + d) <;> simp
  · exact evalGate_false layer2 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega)])
      (by
        dsimp only [layer2, opOr]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_2_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 2 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N 2 b c d j.val)) := by
  rw [getLayer_2]
  rw [← evalGate_or_exists layer2 x q N (by simp [layer2])
      (fun j => decide (2 * j + 1 < N) && pFirstFalse x (2 * j))
      (fun j _ => by
        dsimp [layer2]
        simp only [decide_eq_true_eq]
        split_ifs with h2j
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, show 2 * j < N by omega, h2j]
        · simp [h2j, maxVal_constFalse])]
  simp [evalL, pValidPrefix, Bool.and_eq_true, decide_eq_true_eq]

/-- Layer `2` semantic gate evaluation. -/
theorem evalL_2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 2 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 2).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 2).2.wire N a b c d j.val)) :=
  evalL_cases3 layer2 q x (getLayer_2 q) (evalL_2_a0 q x) (evalL_2_a1 q x) (evalL_2_a2 q x)
    (fun _ _ _ => by
      simp only [evalL]
      split_ifs <;> first | rfl | omega)
    (fun h0 h1 h2 => by simp [layer2, h0, h1, h2])

private theorem evalL_3_a3_wire (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) (hb : b ≤ N) :
    (fun j : Fin (2 * N) => maxVal q N x (layer3.wire N 3 b c d j.val)) =
      fun j : Fin (2 * N) =>
        if j.val < b then pIsTerm x j.val else if j.val < b + (N - c) then true else false :=
  funext fun j => by
    dsimp [layer3]
    simp only [decide_eq_true_eq]
    split_ifs with hj1 hj2
    · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp [evalL, hj1.trans_le hb]
    · exact maxVal_constTrue q x
    · exact maxVal_constFalse q x

private theorem evalL_3_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 3 b c d j.val)) := by
  rw [getLayer_3]
  by_cases hcond : b ≤ N ∧ c ≤ N
  · rcases hcond with ⟨hb, hc⟩
    have hop : layer3.opCode N 3 b c d = opGate (2 * N) := by
      simp [layer3, hb, hc]
    have hlhs : evalL q 3 N x 3 b c d = pCountGe x b c := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hc⟩]
    rw [hlhs, Bool.eq_iff_iff, evalGate_op layer3 x q hop,
      extOpOfCode_gate, Unbounded.extInterpretation_gate, majority_eq_true_iff,
      evalL_3_a3_wire q x hb, weight_countGe_split hb hc]
    simp only [pCountGe, hb, hc, and_self, decide_true, Bool.true_and,
      decide_eq_true_eq, show (2 * N + 1) / 2 = N by omega]
    omega
  · exact evalGate_false layer3 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (fun h => hcond h.2)])
      (by
        dsimp only [layer3, opAnd, opOr, opNot]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_3_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 2 b c d j.val)) := by
  rw [getLayer_3]
  rw [← evalGate_or_exists layer3 x q (N - 1) (by simp [layer3]) (fun j => pIsTerm x j)
      (fun j hj => by
        dsimp [layer3]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp [evalL, show j < N by omega])]
  simp [evalL, pTwoOrMore]

private theorem evalL_3_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 0 b c d j.val)) := by
  rw [getLayer_3]
  by_cases hb : b < N
  · rw [← evalGate_not layer3 x q (by simp [layer3, hb])]
    dsimp [layer3]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, hb]
  · exact evalGate_false layer3 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by simp [layer3, hb])

private theorem evalL_3_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 3 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N 1 b c d j.val)) := by
  rw [getLayer_3]
  by_cases h1c : 1 ≤ b ∧ b < N
  · rw [← evalGate_or2 layer3 x q (by simp [layer3, show 0 < b by omega, h1c.2])]
    dsimp [layer3]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pIsStart, h1c.1, h1c.2, show b - 1 < N by omega]
  · exact evalGate_false layer3 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => h1c h.2), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer3, opOr]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

/-- Layer `3` semantic gate evaluation. -/
theorem evalL_3 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 3 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 3).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 3).2.wire N a b c d j.val)) :=
  evalL_cases4 layer3 q x (getLayer_3 q) (evalL_3_a0 q x) (evalL_3_a1 q x)
    (evalL_3_a2 q x) (evalL_3_a3 q x)
    (fun _ _ _ _ => by
      simp only [evalL]
      split_ifs <;> first | rfl | omega)
    (fun h0 h1 h2 h3 => by simp [layer3, h0, h1, h2, h3])

private theorem pIsFrame_iff_forall {N b c : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) :
    pIsFrame x b c = decide (∀ j < c - b + 2,
      (if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
       else !pIsTerm x (b + (j - 2))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pIsFrame, hb0, hbc, hcN, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨hs, ht⟩, hnone⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun r hbr hrc => ?_⟩⟩
  · split_ifs with hj0 hj1 <;>
      [exact hs; exact ht; simpa using hnone (b + (j - 2)) (by omega) (by omega)]
  · simpa [show r - b + 2 ≠ 0 by omega, show r - b + 2 ≠ 1 by omega,
      show b + (r - b) = r by omega] using h (r - b + 2) (by omega)

private theorem evalL_4_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 0 b c d j.val)) := by
  rw [getLayer_4]
  by_cases hcond : 1 ≤ b ∧ b < c ∧ c < N
  · rcases hcond with ⟨hb0, hbc, hcN⟩
    rw [← evalGate_and_forall layer4 x q (c - b + 2)
        (by simp [layer4, show 0 < b by omega, hbc, hcN])
        (fun j => if j = 0 then pIsStart x b else if j = 1 then pIsTerm x c
          else !pIsTerm x (b + (j - 2)))
        fun j hj => by
          dsimp [layer4]
          simp only [decide_eq_true_eq]
          split_ifs <;> rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)] <;>
            simp [evalL, hb0, hbc.trans hcN, hcN, show b + (j - 2) < N by omega]]
    simpa [evalL, hb0, hbc, hcN] using pIsFrame_iff_forall x hb0 hbc hcN
  · exact evalGate_false layer4 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega), ite_eq_right (by omega)])
      (by
        dsimp only [layer4]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_4_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 1 b c d j.val)) := by
  rw [getLayer_4]
  by_cases h1c : b ≤ N ∧ c ≤ N
  · rw [← evalGate_not layer4 x q (by simp [layer4, h1c.1, h1c.2])]
    dsimp [layer4]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h1c.1, h1c.2]
  · exact evalGate_false layer4 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by
        dsimp only [layer4]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_4_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 4 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N 2 b c d j.val)) := by
  rw [getLayer_4]
  by_cases h2c : 1 ≤ b ∧ b + 4 ≤ c ∧ c < N ∧ (c - b) % 2 = 0
  · rw [← evalGate_and2 layer4 x q
        (by simp [layer4, show 0 < b by omega, show b + 3 < c by omega, h2c.2.2.1, h2c.2.2.2])]
    dsimp [layer4]
    rw [maxVal_negInput q x (by omega), maxVal_lt (by omega)]
    simp [evalL, pGoodData, h2c.1, h2c.2.1, h2c.2.2.1, h2c.2.2.2]
  · exact evalGate_false layer4 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => h2c h.2)])
      (by
        dsimp only [layer4, opAnd, opOr, opNot]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

/-- Layer `4` semantic gate evaluation. -/
theorem evalL_4 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 4 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 4).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 4).2.wire N a b c d j.val)) :=
  evalL_cases3 layer4 q x (getLayer_4 q) (evalL_4_a0 q x) (evalL_4_a1 q x) (evalL_4_a2 q x)
    (fun _ _ _ => by
      simp only [evalL]
      split_ifs <;> first | rfl | omega)
    (fun h0 h1 h2 => by simp [layer4, h0, h1, h2])

private theorem pWinsAt_iff_forall {N a b c d : ℕ} (x : BitString N)
    (ha : a < N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hd3 : 3 ≤ d) (hdc : d < c - b) (hpar : d % 2 = 1) (hac : a + (c - b) < N) :
    pWinsAt x a b c d = decide (∀ j < c - b - d + 2,
      (if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
       else if d + (j - 1) < c - b then
         (if (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1)) else true)
       else true) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pWinsAt, ha, hb0, hbc, hcN, hd3, hdc, hpar, hac, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ j hj => ?_, fun h => ⟨⟨by simpa using h 0 (by omega),
      by simpa using h 1 (by omega)⟩, fun δ' h1 h2 h3 => ?_⟩⟩
  · split_ifs with hj0 hj1 hdl hpl <;>
      first | exact h1 | exact h2 | rfl | simp [pEqBit, ha, hbc.trans hcN,
        show d + (j - 1) < N by omega, show a + (d + (j - 1)) < N by omega,
        show b + (d + (j - 1)) < N by omega, h3 _ hdl (by omega) hpl]
  · have hj := h (δ' - d + 1) (by omega)
    simp only [show δ' - d + 1 ≠ 0 by omega, ↓reduceIte, show δ' - d + 1 ≠ 1 by omega,
      show δ' - d + 1 - 1 = δ' - d by omega, show d + (δ' - d) = δ' by omega, h1, h3,
      pEqBit, ha, hbc.trans hcN, show δ' < N by omega, show a + δ' < N by omega,
      show b + δ' < N by omega, and_self, decide_true, Bool.true_and, decide_eq_true_eq] at hj
    exact hj

private theorem evalL_5_pos (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a < N) (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N)
    (hd3 : 3 ≤ d) (hdc : d < c - b) (hpar : d % 2 = 1) (hac : a + (c - b) < N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 5).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) := by
  rw [getLayer_5, ← evalGate_and_forall layer5 x q (c - b - d + 2)
      (by simp [layer5, ha, show 0 < b by omega, hbc, hcN, show 2 < d by omega, hdc, hpar, hac])
      (fun j => if j = 0 then !xBit x (a + d) else if j = 1 then xBit x (b + d)
        else if d + (j - 1) < c - b then
          (if (d + (j - 1)) % 2 = 1 then pEqBit x a b (d + (j - 1)) else true) else true)
      fun j hj => by
        dsimp [layer5]
        simp only [decide_eq_true_eq]
        split_ifs <;> first
          | exact maxVal_negInput q x (by omega) | exact maxVal_lt (by omega)
          | exact maxVal_constTrue q x
          | (rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
             simp [evalL, ha, hbc.trans hcN, show d + (j - 1) < N by omega])]
  simpa [evalL] using pWinsAt_iff_forall x ha hb0 hbc hcN hd3 hdc hpar hac

/-- Layer `5` semantic gate evaluation. -/
theorem evalL_5 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 5 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 5).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 5).2.wire N a b c d j.val)) := by
  by_cases hcond : a < N ∧ 1 ≤ b ∧ b < c ∧ c < N ∧
      3 ≤ d ∧ d < c - b ∧ d % 2 = 1 ∧ a + (c - b) < N
  · exact evalL_5_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2.1 hcond.2.2.2.2.2.2.2
  · rw [getLayer_5]
    simp only [evalL, pWinsAt, decide_eq_false hcond, Bool.false_and]
    refine evalGate_or0 layer5 x q ?_
    simp only [layer5, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

private theorem evalL_6_a0_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hbN : b < N) (hc0 : 1 ≤ c) (hcd : c < d) (hdN : d < N) (hbc : b ≠ c) (hbd : b + (d - c) < N) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) := by
  rw [getLayer_6, ← evalGate_or_exists layer6 x q (d - c)
      (by simp [layer6, hbN, show 0 < c by omega, hcd, hdN, hbc, hbd])
      (fun δ => decide (3 ≤ δ ∧ δ % 2 = 1) && pWinsAt x b c d δ) fun δ hdl => by
        dsimp [layer6]
        simp only [decide_eq_true_eq]
        split_ifs with h2d hpd
        · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp [evalL, show 3 ≤ δ by omega, hpd]
        · simp [hpd, maxVal_constFalse]
        · simp [show ¬ 3 ≤ δ by omega, maxVal_constFalse]]
  simp [evalL, pSameLenBeats, hbN, hc0, hcd, hdN, hbc, hbd, and_assoc]

private theorem evalL_6_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 0 b c d j.val)) := by
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N ∧ b ≠ c ∧ b + (d - c) < N
  · exact evalL_6_a0_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
  · rw [getLayer_6]
    exact evalGate_false layer6 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer6]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_6_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 3 b c d j.val)) := by
  rw [getLayer_6]
  by_cases hbN : b < N
  · rw [← evalGate_or_exists layer6 x q N (by simp [layer6, hbN])
        (fun s => decide (1 ≤ s ∧ s + b < N) && pIsFrame x s (s + b)) fun s hs => by
          dsimp [layer6]
          simp only [decide_eq_true_eq]
          split_ifs with hs0 hsb
          · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            by_cases hb0 : 0 < b <;> simp [evalL, pIsFrame, show 1 ≤ s by omega,
              hb0, hsb, show s < s + b ↔ 0 < b by omega]
          · simp [hsb, maxVal_constFalse]
          · simp [show ¬ 1 ≤ s by omega, maxVal_constFalse]]
    simp [evalL, pLenExists, hbN, and_assoc]
  · exact evalGate_false layer6 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by simp [layer6, hbN])

private theorem evalL_6_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 1 b c d j.val)) := by
  rw [getLayer_6]
  by_cases h1c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer6 x q (by simp [layer6, show 0 < b by omega, h1c.2.1, h1c.2.2])]
    dsimp [layer6]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, h1c.1, h1c.2.1, h1c.2.2]
  · exact evalGate_false layer6 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (fun h => h1c h.2), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer6, opNot]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_6_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 6 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N 2 b c d j.val)) := by
  rw [getLayer_6]
  by_cases h2c : 1 ≤ b ∧ b < c ∧ c < N
  · rw [← evalGate_not layer6 x q (by simp [layer6, show 0 < b by omega, h2c.2.1, h2c.2.2])]
    dsimp [layer6]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    by_cases h4 : b + 4 ≤ c ∧ (c - b) % 2 = 0 <;>
      simp [evalL, pGoodData, h2c.1, h2c.2.1, h2c.2.2, h4]
  · exact evalGate_false layer6 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => h2c h.2),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer6, opNot]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

/-- Layer `6` semantic gate evaluation. -/
theorem evalL_6 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 6 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 6).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 6).2.wire N a b c d j.val)) :=
  evalL_cases4 layer6 q x (getLayer_6 q) (evalL_6_a0 q x) (evalL_6_a1 q x)
    (evalL_6_a2 q x) (evalL_6_a3 q x)
    (fun _ _ _ _ => by
      simp only [evalL]
      split_ifs <;> first | rfl | omega)
    (fun h0 h1 h2 h3 => by simp [layer6, h0, h1, h2, h3])

private theorem evalL_7_a0_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b ≤ c) (hcN : c < N) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) := by
  rw [getLayer_7, ← evalGate_and2 layer7 x q
      (by simp [layer7, show 0 < b by omega, hbc, hcN])]
  dsimp [layer7]
  by_cases hlt : b < c
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBadFrame, hb0, hbc, hlt, hlt.ne, hcN]
  · obtain rfl : b = c := by omega
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
      maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBadFrame, hb0, hcN]

private theorem evalL_7_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 0 b c d j.val)) := by
  by_cases hcond : 1 ≤ b ∧ b ≤ c ∧ c < N
  · exact evalL_7_a0_pos q x hcond.1 hcond.2.1 hcond.2.2
  · rw [getLayer_7]
    exact evalGate_false layer7 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (fun h => hcond h.2), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer7]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_7_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 1 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hb : b ≤ N
  · rw [← evalGate_or_exists layer7 x q N (by simp [layer7, hb])
        (fun d' => decide (b ≤ d') && pLenExists x d')
        (fun d' hd' => by
          dsimp [layer7]
          simp only [decide_eq_true_eq]
          split_ifs with hbd
          · rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp [evalL, hd', show b ≤ d' by omega]
          · simp [show ¬ b ≤ d' by omega, maxVal_constFalse])]
    simp [evalL, pLenGe, hb]
  · exact evalGate_false layer7 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by
        dsimp only [layer7]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_7_a2_pos (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (hbN : b < N) (hc0 : 1 ≤ c) (hcd : c < d) (hdN : d < N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) := by
  rw [getLayer_7, ← evalGate_or2 layer7 x q
      (by simp [layer7, hbN, show 0 < c by omega, hcd, hdN])]
  dsimp [layer7]
  by_cases hbeq : b = c
  · subst hbeq
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
  by_cases hb0 : b = 0
  · subst hb0
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, maxVal_constTrue]
  by_cases hbd : b + (d - c) < N
  · simp only [hbeq, hb0, hbd, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, hbeq, hb0, hbd, show 1 ≤ b by omega,
      show b < b + (d - c) by omega]
  · simp [evalL, pBeatsOrNotFrame, hbN, hc0, hcd, hdN, hbeq, hb0, hbd,
      maxVal_constTrue, maxVal_constFalse]

private theorem evalL_7_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 2 b c d j.val)) := by
  by_cases hcond : b < N ∧ 1 ≤ c ∧ c < d ∧ d < N
  · exact evalL_7_a2_pos q x hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · rw [getLayer_7]
    exact evalGate_false layer7 x q
      (by
        simp only [evalL]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => hcond h.2),
          ite_eq_right (by omega)])
      (by
        dsimp only [layer7, opOr]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

private theorem evalL_7_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 7 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N 3 b c d j.val)) := by
  rw [getLayer_7]
  by_cases hcond : b ≤ N ∧ c < N
  · rcases hcond with ⟨hb, hcN⟩
    rw [← evalGate_and2 layer7 x q (by simp [layer7, hb, hcN])]
    dsimp [layer7]
    repeat rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    have h7 : evalL q 7 N x 3 b c d = pCountEq x b c := by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hcN⟩]
    have h3 : ∀ c' d', c' ≤ N → evalL q 3 N x 3 b c' d' = pCountGe x b c' := fun _ _ hc' => by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨trivial, hb, hc'⟩]
    have h4 : ∀ c' d', c' ≤ N → evalL q 4 N x 1 b c' d' = !pCountGe x b c' := fun _ _ hc' => by
      simp only [evalL]
      rw [ite_eq_right (by omega), ite_eq_left ⟨trivial, hb, hc'⟩]
    rw [h7, h3 _ _ (by omega), h4 _ _ (by omega), Bool.eq_iff_iff]
    simp only [pCountEq, pCountGe, hb, hcN, hcN.le, show c + 1 ≤ N by omega,
      and_self, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · exact evalGate_false layer7 x q
      (by
        simp only [evalL]
        split_ifs <;> first | rfl | omega)
      (by
        dsimp only [layer7]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | omega)

/-- Layer `7` semantic gate evaluation. -/
theorem evalL_7 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 7 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 7).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 7).2.wire N a b c d j.val)) :=
  evalL_cases4 layer7 q x (getLayer_7 q) (evalL_7_a0 q x) (evalL_7_a1 q x)
    (evalL_7_a2 q x) (evalL_7_a3 q x)
    (fun _ _ _ _ => by
      simp only [evalL]
      split_ifs <;> first | rfl | omega)
    (fun h0 h1 h2 h3 => by simp [layer7, h0, h1, h2, h3])


end Cslib.Complexity.ContinuousTime
