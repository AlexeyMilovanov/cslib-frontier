/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform polynomial-time evaluation of the `𝔽₂` low-degree polynomial HSG

This module certifies uniform deterministic multi-tape Turing-machine polynomial-time evaluation
of `Cslib.BitString.f2LowDegreeHSG` (`CslibFrontier/Probability/Fooling/LowDegreeHSG/F2HSG.lean`)
on unary parameters `(n, d, t)` and arbitrary seed words `s : List Bool`.

Given output width `n`, degree bound `d`, and error parameter `t`, the binary-field degree is
`m = f2HSGSmallBiasExp n = max 1 (Nat.clog 2 (4 * n))`, so the field size `2 ^ m ≤ 8 * n + 2` is
polynomially bounded in unary `n`. `f2LowDegreeHSGWord` constructs the canonical binary-field
multiplication table `Cslib.BinaryField.fieldTable m` (including trial-division search for the
least irreducible modulus), splits the seed into `k = f2HSGNumDirs d t = 4 * d + 3 * t` blocks of
length `2 * m + 1`, evaluates each selected `(1 / 4)`-biased direction via square-and-multiply
(`Cslib.BinaryField.powerWordBinary`) and inner products (`listDot`), and XORs the selected
directions at width `n` (`listXor`).

## Main definitions

* `Cslib.BitString.f2LowDegreeHSGWord`: word-level evaluator for `f2LowDegreeHSG`.

## Main results

* `Cslib.BitString.f2LowDegreeHSGWord_eq_ofFn`: exact coordinatewise agreement with
  `Cslib.BitString.f2LowDegreeHSG` on every seed of length `f2HSGSeedLen n d t`.
* `Cslib.BitString.f2LowDegreeHSGWord_polyTime`: uniform polynomial-time certificate on unary
  `(n, d, t)` and raw bit-string seed `s`.
-/

public section

namespace Cslib.BitString

open Turing.MultiTapeTM ComputableInPolyTime

/-- Word-level evaluator for `f2LowDegreeHSG`: unpacks `f2HSGNumDirs d t = 4 * d + 3 * t` blocks
of width `2 * f2HSGSmallBiasExp n + 1` from `s` (padding missing bits with `false`), builds the
binary-field multiplication table `BinaryField.fieldTable (f2HSGSmallBiasExp n)`, evaluates each
selected `(1 / 4)`-biased powering direction via `BinaryField.powerWordBinary`, and XORs the
selected directions at width `n`. -/
@[expose] def f2LowDegreeHSGWord (n d t : ℕ) (s : List Bool) : List Bool :=
  let m := f2HSGSmallBiasExp n
  let k := f2HSGNumDirs d t
  let tab := BinaryField.fieldTable m
  listXor n ((listRows k (2 * m + 1) s).map fun blk =>
    if blk.getD (2 * m) false then
      let x := listRow m 0 blk
      let y := listRow m 1 blk
      (List.range n).map fun i => listDot (listRow m 0 (BinaryField.powerWordBinary tab x i)) y
    else [])

/-- `f2LowDegreeHSGWord` always outputs a bit list of length `n`. -/
@[simp] theorem f2LowDegreeHSGWord_length (n d t : ℕ) (s : List Bool) :
    (f2LowDegreeHSGWord n d t s).length = n := by
  simp [f2LowDegreeHSGWord]

/-- On every seed `s : BitString (f2HSGSeedLen n d t)`, `f2LowDegreeHSGWord` agrees coordinatewise
with `f2LowDegreeHSG`. -/
theorem f2LowDegreeHSGWord_eq_ofFn (n d t : ℕ) (s : BitString (f2HSGSeedLen n d t)) :
    f2LowDegreeHSGWord n d t (List.ofFn s) = List.ofFn (f2LowDegreeHSG n d t s) := by
  let m := f2HSGSmallBiasExp n
  let k := f2HSGNumDirs d t
  have hlen : f2HSGSeedLen n d t = k * (2 * m + 1) := rfl
  let tab := BinaryField.fieldTable m
  let dirWord : List Bool → List Bool := fun blk =>
    if blk.getD (2 * m) false then
      let x := listRow m 0 blk
      let y := listRow m 1 blk
      (List.range n).map fun i => listDot (listRow m 0 (BinaryField.powerWordBinary tab x i)) y
    else []
  have hblocks : listRows k (2 * m + 1) (List.ofFn s) =
      List.ofFn fun j : Fin k => listRow (2 * m + 1) j.val (List.ofFn s) := by
    rw [listRows, List.map_range_eq_ofFn]
  change listXor n ((listRows k (2 * m + 1) (List.ofFn s)).map dirWord) =
    List.ofFn (f2LowDegreeHSG n d t s)
  rw [hblocks, List.map_ofFn, listXor_eq_ofFn_sum]
  congr 1
  simp only [f2LowDegreeHSG, linearCombGen, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hblk_get {r : ℕ} (hr : r < 2 * m + 1) :
      (listRow (2 * m + 1) j.val (List.ofFn s)).getD r false =
        s ⟨j.val * (2 * m + 1) + r, by nlinarith [j.isLt, hr, hlen]⟩ := by
    rw [getD_listRow hr, List.getD_ofFn_of_lt]
  have hsel : (listRow (2 * m + 1) j.val (List.ofFn s)).getD (2 * m) false =
      s ⟨j.val * (2 * m + 1) + 2 * m, by nlinarith [j.isLt, hlen]⟩ :=
    hblk_get (by omega)
  dsimp only [dirWord]
  rw [hsel]
  split_ifs with h
  · have hx : listRow m 0 (listRow (2 * m + 1) j.val (List.ofFn s)) =
        List.ofFn (fun r : Fin m =>
          s ⟨j.val * (2 * m + 1) + r.val, by nlinarith [j.isLt, r.isLt, hlen]⟩) := by
      apply List.ext_getElem (by simp)
      intro r hr _
      simp only [length_listRow] at hr
      rw [getElem_listRow hr, Nat.zero_mul, Nat.zero_add, hblk_get (by omega), List.getElem_ofFn]
    have hy : listRow m 1 (listRow (2 * m + 1) j.val (List.ofFn s)) =
        List.ofFn (fun r : Fin m =>
          s ⟨j.val * (2 * m + 1) + m + r.val, by nlinarith [j.isLt, r.isLt, hlen]⟩) := by
      apply List.ext_getElem (by simp)
      intro r hr _
      simp only [length_listRow] at hr
      rw [getElem_listRow hr, Nat.one_mul, hblk_get (by omega), List.getElem_ofFn]
      congr 1
      ext
      dsimp only
      omega
    funext i
    change ((List.range n).map fun i =>
      listDot (listRow m 0 (BinaryField.powerWordBinary tab _ i)) _).getD i.val false = _
    rw [List.getD_map_range _ false i.isLt, hx, hy, listRow_zero, listDot_ofFn]
    rfl
  · funext i
    simp [ofList, Bool.zero_eq_false]

private theorem two_pow_f2HSGSmallBiasExp_le (n : ℕ) :
    2 ^ f2HSGSmallBiasExp n ≤ 8 * n + 2 := by
  unfold f2HSGSmallBiasExp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hclog : 1 ≤ Nat.clog 2 (4 * n) := by nat_log
    rw [Nat.max_eq_right hclog]
    have hlt : 2 ^ (Nat.clog 2 (4 * n) - 1) < 4 * n :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow : 2 ^ Nat.clog 2 (4 * n) = 2 * 2 ^ (Nat.clog 2 (4 * n) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hclog, pow_succ']
    omega

private theorem poweringWordBinary_polyTime {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {m n : α → ℕ} {x y : α → List Bool}
    (htab : ComputableInPolyTime tab encIn BinaryField.encTable)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i =>
        listDot (listRow (m a) 0 (BinaryField.powerWordBinary (tab a) (x a) i)) (y a))
      encIn encBits := by
  polytime

/-- Uniform deterministic polynomial-time evaluation of `f2LowDegreeHSGWord`: given unary output
width `n`, degree bound `d`, error parameter `t`, and arbitrary seed word `s`, evaluating
`f2LowDegreeHSGWord n d t s` runs in polynomial time on a multi-tape Turing machine, including
exhaustive irreducible-modulus search, binary-field multiplication-table construction,
square-and-multiply powering, and linear combination of selected directions. -/
@[fun_prop]
theorem f2LowDegreeHSGWord_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n d t : α → ℕ} {s : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun a => f2LowDegreeHSGWord (n a) (d a) (t a) (s a)) encIn encBits := by
  have hm : ComputableInPolyTime (fun a => f2HSGSmallBiasExp (n a)) encIn encUnary := by
    polytime [f2HSGSmallBiasExp]
  have hk : ComputableInPolyTime (fun a => f2HSGNumDirs (d a) (t a)) encIn encUnary := by
    polytime [f2HSGNumDirs]
  have hsize : PolyBounded (fun a => (encIn a).length) (fun a => 2 ^ f2HSGSmallBiasExp (n a)) := by
    growth_poly [two_pow_f2HSGSmallBiasExp_le]
  have htab := BinaryField.computableInPolyTime_fieldTable hm hsize
  have hm' : ComputableInPolyTime (fun p : α × List Bool => f2HSGSmallBiasExp (n p.1))
      (encProd encIn encBits) encUnary :=
    hm.comp (fst encIn encBits)
  unfold f2LowDegreeHSGWord
  exact bitsXorWithInput hn (mapWithInput (by polytime)
    (ite' (by polytime)
      (poweringWordBinary_polyTime (htab.comp (fst encIn encBits)) hm'
        (hn.comp (fst encIn encBits)) (by polytime) (by polytime))
      (const [])))

end Cslib.BitString
