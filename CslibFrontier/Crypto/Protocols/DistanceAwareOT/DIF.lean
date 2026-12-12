/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic
public import CslibFrontier.Crypto.Protocols.MPC.DCF
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sublinear 1D Distance-Aware Random OT (`da-ROT`) from Distributed Interval Functions

Original formalization of preprocessing DIF-based 1D distance-aware random oblivious transfer
(`da-ROT`), motivated by Piske, Singh, Trieu, Kolesnikov, and Zikas
([PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025) and stacked on
`CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic`,
`CslibFrontier.Crypto.Protocols.MPC.DCF`, and
`CslibFrontier.Foundations.Data.BitString.BinaryOrder`:

1. **Cyclic window decomposition** (`cycWindow_sum`): splits the cyclic window
   `[c, c + L] mod 2 ^ w` (for `L < 2 ^ w`) into two disjoint non-wrapping intervals
   `[c, min (c + L) (2 ^ w - 1)]` and `[0, c + L - 2 ^ w]` over any `[AddZeroClass G]`.
2. **Preprocessing DIF-based 1D `da-ROT`** (`DIFOutcome`, `daROT1DOfDIF`, `daROT1DOfDIF_correct`,
   `daROT1DOfDIF_keys`, `daROT1DOfDIF_far_collision`): a dealer samples mask `r` (shared as
   `(rS, r - rS)`), payload `β`, and pad `s` (shared as `(s, s - β)`), and generates two
   `MPC.DCF.difGenZMod` key pairs over `BitString.highBits`. Under only the padding guard
   `B + δ ≤ 2 ^ w` (`x, y < B`), online evaluation yields `keyR = keyS` on near inputs,
   `keyS - keyR = β` on far inputs, exact ideal key distribution
   `idealKeys (ZMod (2 ^ m)) (decide (NatNear δ x y))` on `(keyS, keyR)`, and exact `2 ^ (-m)` far
   collision probability.

## Scope

* Original formalization motivated by [PiskeSinghTrieuKolesnikovZikas2025]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* **Privacy boundary**: `DIFOutcome` retains only `(payload, keyS, keyR)`, and this module proves
  exact output correctness and the exact `idealKeys` key distribution law on `(keyS, keyR)` for
  `daROT1DOfDIF` (exposing `daROT1DOfDIF` so downstream view-recording follow-ups can relate their
  output projection directly to `daROT1DOfDIF`). Full computational two-key + online-message view
  simulation (lifting `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable` to joint
  two-key and online views with polynomial-growth `(w(lam), m(lam))` families) remains open and
  tracked under `#14000` / `#5293`.

## Main definitions

* `Cslib.Crypto.Protocols.DistanceAwareOT.DIFOutcome`, `.daROT1DOfDIF`: outcome record and
  preprocessing DIF-based 1D `da-ROT` program.

## Main results

* `Cslib.Crypto.Protocols.DistanceAwareOT.cycWindow_sum`: additive decomposition of the cyclic
  window indicator into two non-wrapping intervals.
* `Cslib.Crypto.Protocols.DistanceAwareOT.daROT1DOfDIF_correct`, `.daROT1DOfDIF_keys`,
  `.daROT1DOfDIF_far_collision`: exact near correctness, exact `idealKeys` output key law, and
  exact `2 ^ (-m)` far collision probability under `B + δ ≤ 2 ^ w`.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*][PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025, pp. 4679–4691.
* [E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, and M. Rathee, *Function Secret
  Sharing for Mixed-Mode and Fixed-Point Secure
  Computation*][BoyleChandranGilboaGuptaIshaiKumarRathee2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.Protocols.DistanceAwareOT

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC.DCF Cslib.Probability
open scoped ENNReal

private theorem intervalFn_highBits {G : Type*} [Zero G] {w a b z : ℕ} (ha : a < 2 ^ w)
    (hz : z < 2 ^ w) (β : G) :
    intervalFn (highBits w a) (highBits w b) β (highBits w z) =
      if a ≤ z ∧ z ≤ min b (2 ^ w - 1) then β else 0 := by
  rw [intervalFn, binaryValue_ofFn_highBits, binaryValue_ofFn_highBits,
    binaryValue_ofFn_highBits, min_eq_left (Nat.le_sub_one_of_lt ha),
    min_eq_left (Nat.le_sub_one_of_lt hz)]

/-- The two non-wrapping interval functions sum to the cyclic window indicator when `L < 2 ^ w`
(so the two intervals are disjoint). -/
theorem cycWindow_sum {G : Type*} [AddZeroClass G] (β : G) {w L c z : ℕ} (hc : c < 2 ^ w)
    (hz : z < 2 ^ w) (hL : L < 2 ^ w) :
    ((if c ≤ z ∧ z ≤ min (c + L) (2 ^ w - 1) then β else 0) +
        if z ≤ c + L - 2 ^ w then (if 2 ^ w ≤ c + L then β else 0) else 0) =
      if ((z : ZMod (2 ^ w)) - c).val ≤ L then β else 0 := by
  have := cyclicWindow_iff (L := L) hc hz
  split_ifs <;> first | (exfalso; omega) | simp

/-- Execution outcome of `daROT1DOfDIF`: dealer's secret payload `payload = β`, sender key `keyS`,
and receiver key `keyR`. -/
structure DIFOutcome (m : ℕ) where
  /-- Dealer's hidden uniform payload `β` (given to neither party). -/
  payload : ZMod (2 ^ m)
  /-- Sender's output key `k_S`. -/
  keyS : ZMod (2 ^ m)
  /-- Receiver's output key `k_R`. -/
  keyR : ZMod (2 ^ m)

variable (prg : List Bool → List Bool) (lam m w δ : ℕ)

/-- **Preprocessing DIF-based 1D `da-ROT`**: a dealer samples input mask `r` (shared as
`(rS, r - rS)`), payload `β`, and pad `s` (shared as `(s, s - β)`), and generates two `difGenZMod`
key pairs covering `[r - δ, r + δ] mod 2 ^ w` via `[c, min (c + 2 * δ) (2 ^ w - 1)]` and
`[0, c + 2 * δ - 2 ^ w]` with `c = (r - δ).val`. Online, the parties exchange masked inputs
`rS - x` and `(r - rS) + y`, evaluate both keys at `highBits w (r + y - x).val`, and output
`k_S = s - e_S`, `k_R = (s - β) + e_R`. -/
@[expose] noncomputable def daROT1DOfDIF (x y : ℕ) : ProbComp (DIFOutcome m) := do
  let r ← ProbComp.uniform (ZMod (2 ^ w))
  let rS ← ProbComp.uniform (ZMod (2 ^ w))
  let β ← ProbComp.uniform (ZMod (2 ^ m))
  let s ← ProbComp.uniform (ZMod (2 ^ m))
  let c := (r - (δ : ZMod (2 ^ w))).val
  let κ ← difGenZMod prg lam m w (highBits w c) (highBits w (min (c + 2 * δ) (2 ^ w - 1))) β
  let κ' ← difGenZMod prg lam m w (highBits w 0) (highBits w (c + 2 * δ - 2 ^ w))
    (if 2 ^ w ≤ c + 2 * δ then β else 0)
  let z := highBits w ((rS - (x : ZMod (2 ^ w))) + ((r - rS) + (y : ZMod (2 ^ w)))).val
  let conv := fun bits : BitString m => wordToZModPow2 m (List.ofFn bits)
  let convLeaf := fun bits : BitString lam => wordToZModPow2 m (List.ofFn bits)
  let ev : DIFKey lam w (ZMod (2 ^ m)) → ZMod (2 ^ m) :=
    fun k => difEval prg conv convLeaf k z
  pure ⟨β, s - (ev κ.1 + ev κ'.1), (s - β) + (ev κ.2 + ev κ'.2)⟩

private theorem difWindow_eval_sum {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B)
    (r rS : ZMod (2 ^ w)) (β : ZMod (2 ^ m))
    {κ κ' : DIFKey lam w (ZMod (2 ^ m)) × DIFKey lam w (ZMod (2 ^ m))}
    (hκ : κ ∈ (ProbComp.eval (difGenZMod prg lam m w
      (highBits w (r - (δ : ZMod (2 ^ w))).val)
      (highBits w (min ((r - (δ : ZMod (2 ^ w))).val + 2 * δ) (2 ^ w - 1))) β)).support)
    (hκ' : κ' ∈ (ProbComp.eval (difGenZMod prg lam m w (highBits w 0)
      (highBits w ((r - (δ : ZMod (2 ^ w))).val + 2 * δ - 2 ^ w))
      (if 2 ^ w ≤ (r - (δ : ZMod (2 ^ w))).val + 2 * δ then β else 0))).support) :
    let z := highBits w ((rS - (x : ZMod (2 ^ w))) + ((r - rS) + (y : ZMod (2 ^ w)))).val
    let conv := fun bits : BitString m => wordToZModPow2 m (List.ofFn bits)
    let convLeaf := fun bits : BitString lam => wordToZModPow2 m (List.ofFn bits)
    (difEval prg conv convLeaf κ.1 z + difEval prg conv convLeaf κ'.1 z) +
        (difEval prg conv convLeaf κ.2 z + difEval prg conv convLeaf κ'.2 z) =
      if NatNear δ x y then β else 0 := by
  rw [difGenZMod_eq] at hκ hκ'
  set c := (r - (δ : ZMod (2 ^ w))).val
  set zv := (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val
  have hcl : c < 2 ^ w := ZMod.val_lt _
  have hzl : zv < 2 ^ w := ZMod.val_lt _
  have h1 := difEval_add_eq_intervalFn prg lam m w _ _ _ _ β hκ (highBits w zv)
  have h2 := difEval_add_eq_intervalFn prg lam m w _ _ _ _ _ hκ' (highBits w zv)
  rw [intervalFn_highBits hcl hzl, min_eq_left (min_le_right _ _)] at h1
  rw [intervalFn_highBits (Nat.two_pow_pos w) hzl] at h2
  have hdiff : ((zv : ZMod (2 ^ w)) - c) = (y : ZMod (2 ^ w)) - x + δ := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hsum :
      ((if c ≤ zv ∧ zv ≤ min (c + 2 * δ) (2 ^ w - 1) then β else 0) +
          if 0 ≤ zv ∧ zv ≤ min (c + 2 * δ - 2 ^ w) (2 ^ w - 1) then
            (if 2 ^ w ≤ c + 2 * δ then β else 0) else 0) =
        if NatNear δ x y then β else 0 := by
    by_cases hδ : 2 * δ < 2 ^ w
    · have hmin : min (c + 2 * δ - 2 ^ w) (2 ^ w - 1) = c + 2 * δ - 2 ^ w :=
        min_eq_left (by omega)
      have hwin : ((zv : ZMod (2 ^ w)) - c).val ≤ 2 * δ ↔ NatNear δ x y := by
        rw [hdiff, shiftedWindow_iff_natNear hB hx hy]
      simpa only [Nat.zero_le, true_and, hmin, hwin] using cycWindow_sum β hcl hzl hδ
    · have hnear : NatNear δ x y := by
        unfold NatNear
        omega
      have hzv : zv = (c + (y + δ - x)) % 2 ^ w := by
        have e : (zv : ZMod (2 ^ w)) = ((c + (y + δ - x) : ℕ) : ZMod (2 ^ w)) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add]
          linear_combination hdiff
        rw [← Nat.mod_eq_of_lt hzl, ← ZMod.val_natCast, e, ZMod.val_natCast]
      have hzv_mod : zv = c + (y + δ - x) ∨ zv + 2 ^ w = c + (y + δ - x) := by
        by_cases hlt : c + (y + δ - x) < 2 ^ w
        · left
          rw [Nat.mod_eq_of_lt hlt] at hzv
          exact hzv
        · right
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hzv
          omega
      simp only [hnear, ↓reduceIte]
      split_ifs <;> first | (exfalso; omega) | simp
  linear_combination h1 + h2 + hsum

/-- **Exact correctness of `daROT1DOfDIF`**: under the padding guard `B + δ ≤ 2 ^ w` (`x, y < B`),
every execution satisfies `keyR = keyS` on near inputs and `keyS - keyR = payload` on far inputs. -/
theorem daROT1DOfDIF_correct {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B)
    {o : DIFOutcome m}
    (ho : o ∈ (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).support) :
    (NatNear δ x y → o.keyR = o.keyS) ∧ (¬ NatNear δ x y → o.keyS - o.keyR = o.payload) := by
  supp_cases ho [daROT1DOfDIF] with ⟨r, rS, β, s, κ, hκ, κ', hκ', rfl⟩
  have hsum := difWindow_eval_sum prg lam m w δ hB hx hy r rS β hκ hκ'
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination hsum
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination -hsum

/-- **Exact ideal key distribution of `daROT1DOfDIF`**: under `B + δ ≤ 2 ^ w` (`x, y < B`), the
output pair `(keyS, keyR)` has the exact `idealKeys (ZMod (2 ^ m)) (decide (NatNear δ x y))` law
(equal uniform keys on near inputs, independent uniform keys on far inputs). -/
theorem daROT1DOfDIF_keys {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).map (fun o => (o.keyS, o.keyR)) =
      idealKeys (ZMod (2 ^ m)) (decide (NatNear δ x y)) := by
  simp only [daROT1DOfDIF, pmf_norm, ProbComp.eval_uniform]
  have htail :
      ((PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun _ =>
          (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (2 ^ m))).map fun k =>
              (k, if NatNear δ x y then k else k - β)) =
        idealKeys (ZMod (2 ^ m)) (decide (NatNear δ x y)) := by
    simp only [PMF.bind_const]
    by_cases hn : NatNear δ x y
    · have hm : ∀ k : ZMod (2 ^ m),
          (PMF.uniformOfFintype (ZMod (2 ^ m))).map (fun _ => (k, k)) = PMF.pure (k, k) :=
        fun k => PMF.map_const _ (k, k)
      simp only [hn, decide_true, ↓reduceIte, idealKeys, PMF.bind_const, hm]
      rfl
    · simp only [hn, decide_false, ↓reduceIte, idealKeys_false]
      let e : (ZMod (2 ^ m) × ZMod (2 ^ m)) ≃ (ZMod (2 ^ m) × ZMod (2 ^ m)) :=
        { toFun p := (p.2, p.2 - p.1)
          invFun p := (p.1 - p.2, p.1)
          left_inv p := Prod.ext (by ring) rfl
          right_inv p := Prod.ext rfl (by ring) }
      relabel_uniform e with p
  refine Eq.trans ?_ htail
  refine PMF.bind_congr_on_support _ _ _ fun r _ => PMF.bind_congr_on_support _ _ _ fun rS _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  rw [PMF.bind_comm]
  refine (PMF.bind_congr_on_support _ _ _ fun κ hκ => ?_).trans (PMF.bind_const _ _)
  rw [PMF.bind_comm]
  refine (PMF.bind_congr_on_support _ _ _ fun κ' hκ' => ?_).trans (PMF.bind_const _ _)
  have hsum := difWindow_eval_sum prg lam m w δ hB hx hy r rS β hκ hκ'
  let z := highBits w ((rS - (x : ZMod (2 ^ w))) + ((r - rS) + (y : ZMod (2 ^ w)))).val
  let conv := fun bits : BitString m => wordToZModPow2 m (List.ofFn bits)
  let convLeaf := fun bits : BitString lam => wordToZModPow2 m (List.ofFn bits)
  let eS := difEval prg conv convLeaf κ.1 z + difEval prg conv convLeaf κ'.1 z
  relabel_uniform (Equiv.subRight eS) with s
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  simp only [Equiv.subRight_apply, eS, z, conv, convLeaf]
  split_ifs at hsum ⊢ <;> linear_combination hsum

/-- **Far collision probability**: on far inputs under `B + δ ≤ 2 ^ w` (`x, y < B`), the parties'
keys collide with probability exactly `2 ^ (-m)` (precisely when the dealer's hidden payload is
`0`). -/
theorem daROT1DOfDIF_far_collision {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B)
    (hn : ¬ NatNear δ x y) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).toOuterMeasure {o | o.keyR = o.keyS} =
      (Fintype.card (ZMod (2 ^ m)) : ℝ≥0∞)⁻¹ := by
  set μ := ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)
  have hset : {o | o.keyR = o.keyS} ∩ μ.support = (DIFOutcome.payload ⁻¹' {0}) ∩ μ.support := by
    ext o
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, ho⟩ => ⟨?_, ho⟩, fun ⟨h, ho⟩ => ⟨?_, ho⟩⟩
    · rw [← (daROT1DOfDIF_correct prg lam m w δ hB hx hy ho).2 hn, h, sub_self]
    · have hsub := (daROT1DOfDIF_correct prg lam m w δ hB hx hy ho).2 hn
      rw [h] at hsub
      exact (sub_eq_zero.mp hsub).symm
  have hpay : μ.map DIFOutcome.payload = PMF.uniformOfFintype (ZMod (2 ^ m)) := by
    simp only [μ, daROT1DOfDIF, pmf_norm, ProbComp.eval_uniform, PMF.bind_const]
  rw [← PMF.toOuterMeasure_apply_inter_support, hset, PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_map_apply, hpay, PMF.toOuterMeasure_uniformOfFintype]
  simp [Finset.filter_eq']

/-! ### Concrete Non-Vacuity Witnesses -/

/- Concrete witnesses on `w = 4, 2 ^ w = 16, lam = 16, m = 8`:
1. `cycWindow_sum` on `G = ℕ` (`AddZeroClass` without `AddCommGroup`), `L = 4`, wrapping window
   `c = 14`, `z = 1` (`[14, 15] ∪ [0, 2]`).
2. `B = 8, δ = 2`: `daROT1DOfDIF_correct` and `daROT1DOfDIF_keys` on near pair `(3, 4)`, plus
   `daROT1DOfDIF_far_collision` at `2 ^ (-8)` on far pair `(0, 7)`.
3. Large-radius boundary `B = 6, δ = 10` (`B + δ = 16 ≤ 2 ^ 4` while `2 * δ = 20 ≥ 2 ^ 4`):
   `daROT1DOfDIF_keys` on `(1, 5)` without any `2 * δ < 2 ^ w` guard. -/
private example (prg : List Bool → List Bool) :
    ((if 14 ≤ 1 ∧ 1 ≤ min (14 + 4) (2 ^ 4 - 1) then (7 : ℕ) else 0) +
        if 1 ≤ 14 + 4 - 2 ^ 4 then (if 2 ^ 4 ≤ 14 + 4 then (7 : ℕ) else 0) else 0) =
      (if ((1 : ZMod (2 ^ 4)) - 14).val ≤ 4 then (7 : ℕ) else 0) ∧
      (∀ o ∈ (ProbComp.eval (daROT1DOfDIF prg 16 8 4 2 3 4)).support, o.keyR = o.keyS) ∧
      (ProbComp.eval (daROT1DOfDIF prg 16 8 4 2 3 4)).map (fun o => (o.keyS, o.keyR)) =
        idealKeys (ZMod (2 ^ 8)) true ∧
      (ProbComp.eval (daROT1DOfDIF prg 16 8 4 2 0 7)).toOuterMeasure {o | o.keyR = o.keyS} =
        (Fintype.card (ZMod (2 ^ 8)) : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (daROT1DOfDIF prg 16 8 4 10 1 5)).map (fun o => (o.keyS, o.keyR)) =
        idealKeys (ZMod (2 ^ 8)) true := by
  refine ⟨cycWindow_sum (7 : ℕ) (w := 4) (L := 4) (c := 14) (z := 1) (by decide) (by decide)
      (by decide),
    fun o ho => (daROT1DOfDIF_correct prg 16 8 4 2 (B := 8) (by decide) (by decide)
      (by decide) ho).1 (by decide),
    daROT1DOfDIF_keys prg 16 8 4 2 (B := 8) (by decide) (by decide) (by decide),
    daROT1DOfDIF_far_collision prg 16 8 4 2 (B := 8) (by decide) (by decide) (by decide)
      (by decide),
    daROT1DOfDIF_keys prg 16 8 4 10 (B := 6) (by decide) (by decide) (by decide)⟩

end Cslib.Crypto.Protocols.DistanceAwareOT
