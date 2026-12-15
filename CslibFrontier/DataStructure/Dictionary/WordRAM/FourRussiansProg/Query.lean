/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Basic
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Realize

/-!
# `O(1)` Four-Russians Query Programs and `nibbleSizeGenProg`

This module implements and verifies the read-only `O(1)` Word-RAM lookup routines over initialized
Four-Russians tables (`FRTablesRep`): `lookupPopcountProg`, `lookupSelect1Prog`,
`lookupFirstZeroSliceProg`, `lookupFindKickProg`, `log2SmallGenProg`, and the 4-limb
`nibbleSizeGenProg`.

## Main definitions

* `lookupPopcountProg`, `lookupSelect1Prog`, `lookupFirstZeroSliceProg`, `lookupFindKickProg`:
  constant-time table queries matching `popcountEntry`, `select1Entry`, `firstZeroSliceEntry`, and
  `findKickPure`.
* `log2SmallGenProg`: `O(1)` computation of `Nat.log 2 x` for `x < p.powB` (`0` when `x = 0` or
  `p.powB ≤ x`) via `popcountTab` + `select1Tab`.
* `nibbleSizeGenProg`: `O(1)` computation of `nibbleSize v` for `v < 2 ^ (4 * p.b)` via 4-limb
  decomposition and `log2SmallGenProg`.
* `FRQuerySpec`: pure read-only specification record bundling `ValidHistory`, exact `clientResult`,
  and state preservation `clientState = s`.

## Main results

* `realizesBounded_lookupPopcount`, `realizesBounded_lookupSelect1`,
  `realizesBounded_lookupFirstZeroSlice`, `realizesBounded_lookupFindKick`,
  `realizesBounded_log2SmallGen`, `realizesBounded_nibbleSizeGen`: frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `framedTriple_lookupPopcount`, `framedTriple_lookupSelect1`,
  `framedTriple_lookupFirstZeroSlice`, `framedTriple_lookupFindKick`,
  `framedTriple_log2SmallGen`, `framedTriple_nibbleSizeGen`: `Memory.FramedTriple` specifications
  with empty modification frame.
* `FRQuerySpec.of_framedTriple`, `lookupPopcountProg_spec`, `lookupSelect1Prog_spec`,
  `lookupFirstZeroSliceProg_spec`, `lookupFindKickProg_spec`, `nibbleSizeGenProg_spec`: pure
  `FRQuerySpec` bridge and corollaries.

## Implementation notes

* All queries are strictly read-only (`S = ∅`), costing at most `2` memory operations for
  single-table lookups and at most `4` for `log2SmallGenProg` and `nibbleSizeGenProg`.
* `log2SmallGenProg` recovers `Nat.log 2 x` for `x < p.powB` by querying `popcountTab` and then
  `select1Tab` at `popcount - 1`; `nibbleSizeGenProg` isolates the highest nonzero `p.b`-bit limb
  via `topLimb` and delegates its base-2 logarithm to `log2SmallGenProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: `O(1)` Four-Russians Query Programs -/

/-- `O(1)` lookup of `popcountEntry p.b x` in `popcountTab`. -/
def lookupPopcountProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, x) => readPackedGenProg (((p.base, p.offPop), (p.b, p.w)), x)

/-- `O(1)` lookup of `select1Entry p.b x k` in `select1Tab`. -/
def lookupSelect1Prog : FRTablesParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (p, (x, k)) => readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), x * p.b + k)

/-- `O(1)` lookup of the least `0`-bit in `[0, len)` (`len ≤ p.b`) of `x` (`p.b` if all `1`). -/
def lookupFirstZeroSliceProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (p, (x, len)) => do
    let mask ← pure ((1 <<< len) - 1)
    let masked ← pure (x &&& mask)
    let inv ← pure (masked ^^^ mask)
    lookupSelect1Prog (p, (inv, 0))

/-- `O(1)` lookup of `findKickPure p.b word bS thr` in `findKickTab`. -/
def lookupFindKickProg : FRTablesParams × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (p, (word, (bS, thr))) =>
    readPackedGenProg (((p.base, p.offKick), (p.b, p.w)), (word * p.b + bS) * p.b + thr)

/-- `O(1)` Word-RAM computation of `Nat.log 2 x` for `x < p.powB` (`0` when `x = 0` or
`p.powB ≤ x`) via `popcountTab` + `select1Tab`. -/
def log2SmallGenProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, x) => do
    if x = 0 then
      pure 0
    else if x < p.powB then
      let cnt ← lookupPopcountProg (p, x)
      if cnt = 0 then
        pure 0
      else
        let rk ← pure (cnt - 1)
        if rk < p.b then
          lookupSelect1Prog (p, (x, rk))
        else
          pure 0
    else
      pure 0

/-- `O(1)` Word-RAM computation of `nibbleSize v` for `v < 2 ^ (4 * p.b)` via 4-limb split and
`log2SmallGenProg`. -/
def nibbleSizeGenProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, v) => do
    if v = 0 then
      pure 0
    else
      let mask ← pure ((1 <<< p.b) - 1)
      let b2 ← pure (2 * p.b)
      let b3 ← pure (3 * p.b)
      let v0 ← pure (v &&& mask)
      let v1 ← pure ((v >>> p.b) &&& mask)
      let v2 ← pure ((v >>> b2) &&& mask)
      let v3 ← pure ((v >>> b3) &&& mask)
      let topPair ←
        if v3 = 0 then
          if v2 = 0 then
            if v1 = 0 then pure (0, v0)
            else pure (p.b, v1)
          else pure (b2, v2)
        else pure (b3, v3)
      let bitPos ← log2SmallGenProg (p, topPair.2)
      if bitPos < p.b then
        let lg ← pure (topPair.1 + bitPos)
        pure (lg / 4 + 1)
      else pure 0

/-! ## Section 2: Frontier-Bounded `RealizesBounded .exact` Certificates -/

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupPopcountProg`. -/
theorem realizesBounded_lookupPopcount :
    RealizesBounded .exact lookupPopcountProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, x) s => p.w = w ∧ p.Valid s.frontier ∧ x < p.powB) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨p, x⟩
  obtain ⟨hwEq, hv, hx⟩ := h
  subst hwEq
  exact ⟨p.powB, rfl, hv.w_pos, hv.b_le_w, hx, hmem.frontier_fits.of_le hv.pop_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupSelect1Prog`. -/
theorem realizesBounded_lookupSelect1 :
    RealizesBounded .exact lookupSelect1Prog
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, x, k) s => p.w = w ∧ p.Valid s.frontier ∧ x < p.powB ∧ k < p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨p, x, k⟩
    obtain ⟨hwEq, hv, hx, hk⟩ := h
    subst hwEq
    have hidx := p.selIdx_lt hx hk)
  all_goals first
    | exact hidx.trans hv.powB_mul_b_lt
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, hidx,
        hmem.frontier_fits.of_le hv.sel_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupFirstZeroSliceProg`. -/
theorem realizesBounded_lookupFirstZeroSlice :
    RealizesBounded .exact lookupFirstZeroSliceProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, _, len) s => p.w = w ∧ p.Valid s.frontier ∧ len ≤ p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_lookupSelect1]
  all_goals (
    rcases d with ⟨p, x, len⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hlen⟩ := h
    subst hwEq
    have h1l : (1 <<< len) = 2 ^ len := by rw [Nat.shiftLeft_eq, one_mul]
    have h2l_b : 2 ^ len ≤ 2 ^ p.b := Nat.pow_le_pow_right two_pos hlen
    have h2b_w := hv.two_pow_b_lt_two_pow_w
    have h2l_w : (1 <<< len) < 2 ^ p.w := by
      rw [h1l]
      exact h2l_b.trans_lt h2b_w
    have hinv_b : (x &&& (1 <<< len - 1)) ^^^ (1 <<< len - 1) < p.powB := by
      rw [h1l, hv.powB_eq]
      exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
        (Nat.sub_lt (Nat.two_pow_pos len) one_pos)).trans_le h2l_b
    have hinv_w : (x &&& (1 <<< len - 1)) ^^^ (1 <<< len - 1) < 2 ^ p.w :=
      hinv_b.trans (hv.powB_eq ▸ h2b_w)
    try unfold Fits)
  all_goals first
    | exact h2l_w
    | (rw [h1l]
       exact Nat.one_le_two_pow)
    | exact hinv_w
    | exact rfl
    | exact hv
    | exact hinv_b
    | exact hv.b_pos

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupFindKickProg`. -/
theorem realizesBounded_lookupFindKick :
    RealizesBounded .exact lookupFindKickProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, word, bS, thr) s =>
        p.w = w ∧ p.Valid s.frontier ∧ word < p.powBHalf ∧ bS < p.b ∧ thr < p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨p, word, bS, thr⟩
    obtain ⟨hwEq, hv, hwd, hbS, hthr⟩ := h
    subst hwEq
    have hb := hv.b_pos
    have hpK := hv.powBHalf_mul_cube_lt
    have h1 : word * p.b + bS < p.powBHalf * p.b := by
      rw [Nat.mul_comm word p.b]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hwd hbS
    have h2 := p.kickIdx_lt hwd hbS hthr
    have hp_le : p.powBHalf * p.b ≤ p.powBHalf * p.b * p.b * p.b := by
      calc p.powBHalf * p.b ≤ p.powBHalf * p.b * p.b := Nat.le_mul_of_pos_right _ hb
        _ ≤ p.powBHalf * p.b * p.b * p.b := Nat.le_mul_of_pos_right _ hb
    have h2_le : p.powBHalf * p.b * p.b ≤ p.powBHalf * p.b * p.b * p.b :=
      Nat.le_mul_of_pos_right _ hb)
  all_goals first
    | exact h1.trans (hp_le.trans_lt hpK)
    | exact h2.trans (h2_le.trans_lt hpK)
    | exact ⟨p.powBHalf * p.b * p.b, rfl, hv.w_pos, hv.b_le_w, h2,
        hmem.frontier_fits.of_le hv.kick_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `log2SmallGenProg`. -/
theorem realizesBounded_log2SmallGen :
    RealizesBounded .exact log2SmallGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_lookupPopcount, realizesBounded_lookupSelect1]
  all_goals (
    rcases d with ⟨p, x⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.w_pos
    have := hv.two_le_b
    have := hv.four_b_lt_w
    have := hv.powB_eq
    have := @Nat.lt_two_pow_self p.w
    have := hv.powB_eq ▸ hv.two_pow_b_lt_two_pow_w)
  all_goals first
    | exact rfl
    | exact hv
    | assumption
    | omega

/-- Frontier-bounded `RealizesBounded .exact` certificate for `nibbleSizeGenProg`. -/
theorem realizesBounded_nibbleSizeGen :
    RealizesBounded .exact nibbleSizeGenProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_log2SmallGen]
  all_goals (
    rcases d with ⟨p, v⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have h4bw : 4 * p.b < p.w := hv.four_b_lt_w
    have h1b : (1 <<< p.b) = 2 ^ p.b := by rw [Nat.shiftLeft_eq, one_mul]
    have h2b_w := hv.two_pow_b_lt_two_pow_w
    have hm_b : ∀ x, x &&& (1 <<< p.b - 1) < p.powB := fun x => by
      rw [h1b, hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    have hm_w : ∀ x, x &&& (1 <<< p.b - 1) < 2 ^ p.w := fun x =>
      (hm_b x).trans (hv.powB_eq ▸ h2b_w)
    have := hv.b_pos
    have := hv.w_pos)
  all_goals first
    | fits
    | (have hlt : 3 * p.b + p.b < 2 ^ p.w :=
         (by omega : 3 * p.b + p.b ≤ 4 * p.b).trans_lt
           (h4bw.trans (@Nat.lt_two_pow_self p.w))
       omega)
    | (rw [h1b]
       exact Nat.one_le_two_pow)

/-! ## Section 3: `Memory.FramedTriple` Specifications -/

section FramedTriples

variable {p : FRTablesParams}

/-- `Memory.FramedTriple` specification for `lookupPopcountProg`. -/
theorem framedTriple_lookupPopcount {x : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) :
    Memory.FramedTriple p.w s (lookupPopcountProg (p, x)) 2 ∅ fun res t =>
      t = s ∧ res = popcountEntry p.b x :=
  (framedTriple_readPackedGen hv.w_pos hx hv.pop_in_bounds).mono le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.pop_eq x hx)⟩

/-- `Memory.FramedTriple` specification for `lookupSelect1Prog`. -/
theorem framedTriple_lookupSelect1 {x k : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) (hk : k < p.b) :
    Memory.FramedTriple p.w s (lookupSelect1Prog (p, (x, k))) 2 ∅ fun res t =>
      t = s ∧ res = select1Entry p.b x k :=
  (framedTriple_readPackedGen hv.w_pos (p.selIdx_lt hx hk)
    hv.sel_in_bounds).mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.sel_eq x hx k hk)⟩

/-- `Memory.FramedTriple` specification for `lookupFirstZeroSliceProg`. -/
theorem framedTriple_lookupFirstZeroSlice {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    Memory.FramedTriple p.w s (lookupFirstZeroSliceProg (p, (x, len))) 2 ∅ fun res t =>
      t = s ∧ res = firstZeroSliceEntry p.b len x := by
  have h1l : (1 <<< len) = 2 ^ len := by rw [Nat.shiftLeft_eq, one_mul]
  have hinv_b : (x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1) < p.powB := by
    rw [hv.powB_eq]
    exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
      (Nat.sub_lt (Nat.two_pow_pos len) one_pos)).trans_le
      (Nat.pow_le_pow_right two_pos hlen)
  have hsel := (framedTriple_lookupSelect1 hv hrep hinv_b (k := 0) hv.b_pos).mono
    (Q' := fun res t =>
      res = select1Entry p.b ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)) 0 ∧ t = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  unfold lookupFirstZeroSliceProg
  framed_triple [h1l]
  exact ⟨rfl, (firstZeroSliceEntry_eq_select1 hlen).symm⟩

/-- `Memory.FramedTriple` specification for `lookupFindKickProg`. -/
theorem framedTriple_lookupFindKick {word bS thr : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hthr : thr < p.b) :
    Memory.FramedTriple p.w s (lookupFindKickProg (p, (word, (bS, thr)))) 2 ∅ fun res t =>
      t = s ∧ res = findKickPure p.b word bS thr :=
  (framedTriple_readPackedGen hv.w_pos
    (p.kickIdx_lt hwd hbS hthr) hv.kick_in_bounds).mono le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.kick_eq word hwd bS hbS thr hthr)⟩

private theorem limb_log_eq {b v d k : ℕ} (hv0 : 0 < v) (hd : 0 < d)
    (hd_eq : v / (2 ^ b) ^ k = d) :
    k * b + Nat.log 2 d = Nat.log 2 v := by
  have hpow : 2 ^ (k * b) = (2 ^ b) ^ k := by rw [Nat.pow_mul']
  have hBpow : 0 < (2 ^ b) ^ k := Nat.pow_pos (Nat.two_pow_pos b)
  have hdiv : d * 2 ^ (k * b) ≤ v := by
    rw [hpow]
    exact (Nat.le_div_iff_mul_le hBpow).mp hd_eq.ge
  have hlt1 : v < (d + 1) * 2 ^ (k * b) := by
    rw [hpow]
    exact (Nat.div_lt_iff_lt_mul hBpow).mp (by omega)
  have h1 : d + 1 ≤ 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two d
  have hlo : 2 ^ (k * b + Nat.log 2 d) ≤ v :=
    (by nat_log : 2 ^ (k * b + Nat.log 2 d) ≤ d * 2 ^ (k * b)).trans hdiv
  have hhi : v < 2 ^ (k * b + Nat.log 2 d + 1) := hlt1.trans_le (by nat_log)
  exact le_antisymm (Nat.le_log_of_pow_le Nat.one_lt_two hlo)
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hv0.ne' hhi))

private theorem limb_div_pow_lt {v B n : ℕ} (hB : 0 < B) (hlt : v < B ^ (n + 1)) :
    v / B ^ n < B :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos hB)).mpr (by
    rw [Nat.pow_succ, Nat.mul_comm] at hlt
    exact hlt)

private theorem limb_lt_of_mod_zero {v B n : ℕ} (hB : 0 < B)
    (hlt : v < B ^ (n + 1)) (hmod : (v / B ^ n) % B = 0) : v < B ^ n := by
  have hdv := limb_div_pow_lt hB hlt
  rw [Nat.mod_eq_of_lt hdv] at hmod
  exact (Nat.div_eq_zero_iff.mp hmod).resolve_left (Nat.pow_pos hB).ne'

/-- Highest nonzero `b`-bit limb of `v < 2 ^ (4 * b)`, paired with its bit offset. -/
private def topLimb (b v : ℕ) : ℕ × ℕ :=
  let mask := 2 ^ b - 1
  let v0 := v &&& mask
  let v1 := (v >>> b) &&& mask
  let v2 := (v >>> (2 * b)) &&& mask
  let v3 := (v >>> (3 * b)) &&& mask
  if v3 = 0 then
    if v2 = 0 then
      if v1 = 0 then (0, v0) else (b, v1)
    else (2 * b, v2)
  else (3 * b, v3)

private structure TopLimbSpec (b v : ℕ) (top : ℕ × ℕ) : Prop where
  val_pos : 0 < top.2
  val_lt : top.2 < 2 ^ b
  log_eq : top.1 + Nat.log 2 top.2 = Nat.log 2 v

private theorem topLimb_spec {b v : ℕ} (hv0 : 0 < v) (hvb : v < 2 ^ (4 * b)) :
    TopLimbSpec b v (topLimb b v) := by
  unfold topLimb
  dsimp only
  set B := 2 ^ b
  have hmodB : ∀ a, a &&& (B - 1) = a % B := fun a => Nat.and_two_pow_sub_one_eq_mod a b
  have hshr : ∀ a k, a >>> k = a / 2 ^ k := Nat.shiftRight_eq_div_pow
  have hpow : ∀ n, 2 ^ (n * b) = B ^ n := fun n => by rw [Nat.pow_mul']
  have hlt4 : v < B ^ 4 := by simpa [B, ← Nat.pow_mul', Nat.mul_comm 4 b] using hvb
  have hBpos : 0 < B := Nat.two_pow_pos b
  have hd3 := limb_div_pow_lt hBpos hlt4
  simp only [hmodB, hshr, hpow, Nat.mod_eq_of_lt hd3]
  split_ifs with h3 h2 h1
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hlt2 := limb_lt_of_mod_zero (n := 2) hBpos hlt3 (by simpa using h2)
    have hlt1 := limb_lt_of_mod_zero (n := 1) hBpos hlt2 (by simpa using h1)
    rw [Nat.pow_one] at hlt1
    rw [Nat.mod_eq_of_lt hlt1]
    exact ⟨hv0, hlt1, Nat.zero_add _⟩
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hlt2 := limb_lt_of_mod_zero (n := 2) hBpos hlt3 (by simpa using h2)
    have hd1 : v / 2 ^ b < B := by
      simpa [B, Nat.pow_one] using limb_div_pow_lt (n := 1) hBpos hlt2
    rw [Nat.mod_eq_of_lt hd1] at h1 ⊢
    exact ⟨Nat.pos_of_ne_zero h1, hd1, by
      simpa [Nat.one_mul, B] using limb_log_eq (b := b) (d := v / B) (k := 1) hv0
        (Nat.pos_of_ne_zero h1) (by simp [B])⟩
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hd2 := limb_div_pow_lt (n := 2) hBpos hlt3
    rw [Nat.mod_eq_of_lt hd2] at h2 ⊢
    exact ⟨Nat.pos_of_ne_zero h2, hd2, limb_log_eq hv0 (Nat.pos_of_ne_zero h2) rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h3, hd3, limb_log_eq hv0 (Nat.pos_of_ne_zero h3) rfl⟩

/-- `Memory.FramedTriple` specification for `log2SmallGenProg` (`cost ≤ 4`, empty frame). -/
theorem framedTriple_log2SmallGen {x : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) :
    Memory.FramedTriple p.w s (log2SmallGenProg (p, x)) 4 ∅ fun res t =>
      t = s ∧ res = Nat.log 2 x := by
  by_cases hx0 : x = 0
  · subst hx0
    unfold log2SmallGenProg
    simp only [↓reduceIte]
    framed_triple
  · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
    have hx_pow : x < 2 ^ p.b := hv.powB_eq ▸ hx
    have hlog_lt : Nat.log 2 x < p.b := Nat.log_lt_of_lt_pow hx0 hx_pow
    have hpop_pos : 0 < popcountEntry p.b x := by
      have hlt := FourRussians.rank1_lt_popcount_of_testBit p.b ⟨x, hx_pow⟩ hlog_lt
        (Nat.log2_eq_log_two ▸ Nat.testBit_log2 hx0)
      simpa only [popcountEntry, Nat.mod_eq_of_lt hx_pow] using
        Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hpop_lt : popcountEntry p.b x - 1 < p.b := by
      have := popcountEntry_le p.b x
      omega
    have hsel_eq : select1Entry p.b x (popcountEntry p.b x - 1) = Nat.log 2 x :=
      select1Entry_popcount_sub_one_eq_log hx_pos hx_pow
    have hP := (framedTriple_lookupPopcount hv hrep hx).mono
      (Q' := fun res t => res = popcountEntry p.b x ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    have hS := (framedTriple_lookupSelect1 hv hrep hx hpop_lt).mono
      (Q' := fun res t => res = select1Entry p.b x (popcountEntry p.b x - 1) ∧ t = s)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    unfold log2SmallGenProg
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => absurd h hx0, ite_eq_left hx]
    refine Memory.FramedTriple.call_eq hP (Set.empty_subset _) (c₂ := 2) ?_
    simp only [hpop_pos.ne', ↓reduceIte, pure_bind, hpop_lt]
    exact hS.mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h2, h1.trans hsel_eq⟩

private theorem nibbleSize_afterTop_ft {v : ℕ} {s : Memory.State} {top : ℕ × ℕ}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hv0 : v ≠ 0) (htop : TopLimbSpec p.b v top) :
    Memory.FramedTriple p.w s
      (do
        let bitPos ← log2SmallGenProg (p, top.2)
        if bitPos < p.b then do
          let lg ← pure (top.1 + bitPos)
          pure (lg / 4 + 1)
        else pure 0)
      4 ∅ fun res t => t = s ∧ res = nibbleSize v := by
  have htop_pow : top.2 < p.powB := hv.powB_eq ▸ htop.val_lt
  have hlog_lt : Nat.log 2 top.2 < p.b := Nat.log_lt_of_lt_pow htop.val_pos.ne' htop.val_lt
  have hlg := (framedTriple_log2SmallGen hv hrep htop_pow).mono
    (Q' := fun res t => res = Nat.log 2 top.2 ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  refine Memory.FramedTriple.call_eq hlg (Set.empty_subset _) (c₂ := 0) ?_
  simp only [hlog_lt, ↓reduceIte]
  framed_triple
  simp only [nibbleSize, hv0, ↓reduceIte, htop.log_eq]
  exact ⟨trivial, trivial⟩

/-- `Memory.FramedTriple` specification for `nibbleSizeGenProg` (`cost ≤ 4`, empty frame). -/
theorem framedTriple_nibbleSizeGen {v : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hv_lt : v < 2 ^ (4 * p.b)) :
    Memory.FramedTriple p.w s (nibbleSizeGenProg (p, v)) 4 ∅ fun res t =>
      t = s ∧ res = nibbleSize v := by
  by_cases hv0 : v = 0
  · subst hv0
    unfold nibbleSizeGenProg nibbleSize
    simp only [↓reduceIte]
    framed_triple
  · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
    have h1b : (1 <<< p.b) = 2 ^ p.b := by rw [Nat.shiftLeft_eq, one_mul]
    have htop := topLimb_spec hv_pos hv_lt
    unfold nibbleSizeGenProg
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => absurd h hv0]
    iterate 7 rw [pure_bind]
    simp only [h1b]
    unfold topLimb at htop
    dsimp only at htop
    split_ifs with h3 h2 h1
    · rw [pure_bind]
      simp only [h3, h2, h1, ↓reduceIte] at htop
      exact nibbleSize_afterTop_ft hv hrep hv0 htop
    · rw [pure_bind]
      simp only [h3, h2, h1, ↓reduceIte] at htop
      exact nibbleSize_afterTop_ft hv hrep hv0 htop
    · rw [pure_bind]
      simp only [h3, h2, ↓reduceIte] at htop
      exact nibbleSize_afterTop_ft hv hrep hv0 htop
    · rw [pure_bind]
      simp only [h3, ↓reduceIte] at htop
      exact nibbleSize_afterTop_ft hv hrep hv0 htop

end FramedTriples

/-! ## Section 4: Pure Read-Only Query Specifications (`FRQuerySpec`) -/

/-- Pure read-only specification of a Four-Russians query program: valid execution history at word
width `w`, exact width-independent return value `val`, and unchanged memory state `s`. -/
structure FRQuerySpec (w : ℕ) (s : Memory.State) (prog : Memory.Prog ℕ) (val : ℕ) : Prop where
  /-- Execution history is admissible at word width `w`. -/
  validHistory : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog)
  /-- Returned value equals `val`. -/
  result_eq : (Memory.spec 0).clientResult s prog = val
  /-- Memory state is unchanged. -/
  state_eq : (Memory.spec 0).clientState s prog = s

/-- Derive `FRQuerySpec` directly from a read-only `Memory.FramedTriple`. -/
theorem FRQuerySpec.of_framedTriple {w c val : ℕ} {s : Memory.State} {prog : Memory.Prog ℕ}
    (h : Memory.FramedTriple w s prog c ∅ fun res t => t = s ∧ res = val) :
    FRQuerySpec w s prog val := by
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width w]
    exact h.post.2
  · rw [← clientState_width w]
    exact h.post.1

section PureSpecs

variable {p : FRTablesParams}

/-- Pure specification corollary of `framedTriple_lookupPopcount`. -/
theorem lookupPopcountProg_spec {x : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) :
    FRQuerySpec p.w s (lookupPopcountProg (p, x)) (popcountEntry p.b x) :=
  FRQuerySpec.of_framedTriple (framedTriple_lookupPopcount hv hrep hx)

/-- Pure specification corollary of `framedTriple_lookupSelect1`. -/
theorem lookupSelect1Prog_spec {x k : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) (hk : k < p.b) :
    FRQuerySpec p.w s (lookupSelect1Prog (p, (x, k))) (select1Entry p.b x k) :=
  FRQuerySpec.of_framedTriple (framedTriple_lookupSelect1 hv hrep hx hk)

/-- Pure specification corollary of `framedTriple_lookupFirstZeroSlice`. -/
theorem lookupFirstZeroSliceProg_spec {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    FRQuerySpec p.w s (lookupFirstZeroSliceProg (p, (x, len))) (firstZeroSliceEntry p.b len x) :=
  FRQuerySpec.of_framedTriple (framedTriple_lookupFirstZeroSlice (x := x) hv hrep hlen)

/-- Pure specification corollary of `framedTriple_lookupFindKick`. -/
theorem lookupFindKickProg_spec {word bS thr : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hthr : thr < p.b) :
    FRQuerySpec p.w s (lookupFindKickProg (p, (word, (bS, thr))))
      (findKickPure p.b word bS thr) :=
  FRQuerySpec.of_framedTriple (framedTriple_lookupFindKick hv hrep hwd hbS hthr)

/-- Pure specification corollary of `framedTriple_nibbleSizeGen`. -/
theorem nibbleSizeGenProg_spec {v : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hv_lt : v < 2 ^ (4 * p.b)) :
    FRQuerySpec p.w s (nibbleSizeGenProg (p, v)) (nibbleSize v) :=
  FRQuerySpec.of_framedTriple (framedTriple_nibbleSizeGen hv hrep hv_lt)

end PureSpecs

end Cslib.DataStructure.Dictionary.WordRAM.FourRussians

end
