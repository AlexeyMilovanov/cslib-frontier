/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth–wire bootstrapping for finite-group word languages over unweighted threshold circuits

This module formalizes the geometric depth–wire bootstrapping framework of Chen and Tell
[ChenTell2019] (sharpening the self-reducibility amplification of [AllenderKoucky2010]) in the
library's unweighted-threshold (`Threshold.signature` / `TC0Wires`) and 1-bit finite-group word
language model (`groupWordLanguage enc`).

Model boundary: (a) the bootstrapping core treats 1-bit identity-product languages
`groupWordLanguage enc` over finite groups (matching [ChenTell2019] Section 2.1 for `S₅` and
finite groups); multi-bit functional word problems over general finite monoids (Theorem 19,
Corollary 21) are out of scope; (b) circuits use unweighted threshold gates plus negation
(`Threshold.signature`, matching `TC0Wires`) rather than arbitrary-weight linear threshold
functions (LTFs). In `TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`, an unweighted
`Threshold.signature` wire lower bound is a weaker hypothesis than a weighted-LTF wire lower bound
(via `WeightedThreshold.ofThreshold`), while the conclusion separates unweighted `TC0Wires ⊂ NC 1`;
for the upper-bound bootstrapping theorems, the input hypothesis assumes unweighted
`Threshold.signature` circuits and finite groups.

1. **Finite-group word-language bootstrapping (`exists_depth_wire_tradeoff_groupWordLanguage`):**
   for any group `G` with an injective `w`-bit block encoding `enc : G ↪ BitString w` (`w ≥ 1`), if
   `groupWordLanguage enc` has depth-`d₀` unweighted threshold circuits (`Threshold.signature`)
   with at most `C₀ * m ^ k` wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then
   there is a constant `C > 0` (independent of `d` and `n`) such that for every `d ≥ 1` and all
   sufficiently large `n`, `(groupWordLanguage enc).slice n` is computed by an unweighted threshold
   circuit of depth at most `d * (d₀ + 2) + 2` and wire count at most
   `C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))`.
2. **Geometric-level construction:** setting `β = k / (k - 1)`, `γ = 1 / (β ^ d - 1)`, and
   `s_i = γ * β ^ i`, level `i < d` partitions `N_i` group elements into
   `N_{i+1} = ⌈N_i / m_i⌉` blocks of size `m_i = ⌈n ^ (s_i / (k - 1))⌉₊`. Using the exact ceiling
   composition `⌈⌈a / b⌉ / c⌉ = ⌈a / (b * c)⌉` and the telescoping identity
   `∑_{j < i} s_j / (k - 1) = s_i - γ`, we obtain `N_d = 1` and uniform per-level wire cost
   `O(n ^ (1 + γ))` with zero `2 ^ d` rounding accumulation.
3. **`S₅` word language and `TC0Wires` vs. `NC¹` separation form
   (`exists_depth_wire_tradeoff_s5WordLanguage`,
   `exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires`,
   `TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`):** instantiating at
   `Equiv.Perm (Fin 5)` with `encPermFive` shows that if for every `γ > 1` there are infinitely
   many depths `D` (`∃ᶠ D in atTop`) at which infinitely many lengths force more than
   `C * n ^ (1 + γ ^ (-D))` wires in depth-`≤ D` unweighted `Threshold.signature` circuits for
   `s5WordLanguage` (for every constant `C`), then `TC0Wires ⊂ NC 1`.
4. **Unconditional `parity` instantiation (`Threshold.exists_parity_depth_wire_tradeoff`):**
   instantiating at `Multiplicative (ZMod 2)` with `k = 2` via `Threshold.parityCircuit`
   unconditionally gives depth-`≤ 6 * d + 3` unweighted threshold circuits for `parity n` with
   `O(d * n ^ (1 + 1 / (2 ^ d - 1)))` wires for every `d ≥ 1`, witnessing non-vacuity of the
   general theorem.

## Main results

* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_groupWordLanguage`: geometric depth–wire
  bootstrapping for any 1-bit finite-group word language `groupWordLanguage enc` over unweighted
  `Threshold.signature` circuits ([ChenTell2019] Section 2.1 specialization).
* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage`: quantitative unweighted
  threshold bootstrapping for `s5WordLanguage`.
* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires`: class form
  from `s5WordLanguage ∈ TC0Wires` (unweighted-`TC0Wires` form of [ChenTell2019] Theorem 2).
* `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`: conditional
  separation `TC0Wires ⊂ NC 1` from `Ω(n ^ (1 + γ ^ (-D)))` unweighted `Threshold.signature` wire
  lower bounds on `s5WordLanguage` at infinitely many depths `D` (unweighted-`TC0Wires` form of
  [ChenTell2019] Corollary 3).
* `Cslib.Circuits.Boolean.Threshold.exists_parity_depth_wire_tradeoff`: unconditional
  `O(d * n ^ (1 + 1 / (2 ^ d - 1)))` wire upper bound for depth-`O(d)` unweighted threshold
  circuits computing `parity`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset

/-! ### Elementary ceiling and geometric-sequence helpers -/

section ArithmeticHelpers

private theorem cast_ceilDiv_le_div_add_one {a b : ℕ} (hb : 0 < b) :
    ((a ⌈/⌉ b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hltR : ((a ⌈/⌉ b : ℕ) : ℝ) * (b : ℝ) < (a : ℝ) + (b : ℝ) := by
    exact_mod_cast Nat.ceilDiv_mul_lt (a := a) hb
  have hdiv := (lt_div_iff₀ hbR).2 hltR
  rw [add_div, div_self hbR.ne'] at hdiv
  linarith

/-- Cumulative geometric block-exponent sum: for `β = k / (k - 1)`, `γ = 1 / (β ^ d - 1)`,
and `s j = γ * β ^ j`, `∑ j ∈ range i, s j / (k - 1) = γ * (β ^ i - 1)`. -/
private theorem sum_geom_exp {k d : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    ∑ j ∈ range i, (γ * β ^ j) / ((k : ℝ) - 1) = γ * (β ^ i - 1) := by
  intro β γ
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hβ_sub : β - 1 = 1 / ((k : ℝ) - 1) := by
    dsimp only [β]
    field_simp
    ring
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih]
    have hstep : γ * β ^ i / ((k : ℝ) - 1) = γ * β ^ i * (β - 1) := by
      rw [hβ_sub, mul_one_div]
    rw [hstep, pow_succ]
    ring

end ArithmeticHelpers

/-! ### Basic threshold circuit gadgets (constants, `OR`, block equality) -/

section ThresholdGadgets

/-- Constant Boolean gate in `Threshold.signature`: depth `1`, `0` wires. -/
private def thrConst {n : ℕ} (b : Bool) : Circuit Threshold.signature n 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold 0 (if b then 0 else 1)) Fin.elim0

private theorem eval_thrConst {n : ℕ} (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConst b).eval Threshold.interpretation x o = b := by
  rw [Subsingleton.elim o 0]
  cases b <;>
    simp [thrConst, Threshold.interpretation_threshold, threshold_apply,
      BitString.weight_eq_sum_toNat]

private theorem depth_thrConst {n : ℕ} (b : Bool) : (thrConst (n := n) b).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem totalFanIn_thrConst {n : ℕ} (b : Bool) :
    (thrConst (n := n) b).totalFanIn = 0 := by
  cases b <;> exact Circuit.totalFanIn_oneGate _ _

/-- Unbounded-fan-in `OR` gate (`Th^m_1`) in `Threshold.signature`: depth `1`, `m` wires. -/
private def thrOr (m : ℕ) : Circuit Threshold.signature m 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold m 1) id

private theorem eval_thrOr {m : ℕ} (x : BitString m) :
    (thrOr m).eval Threshold.interpretation x 0 = true ↔ ∃ i : Fin m, x i = true := by
  simp only [thrOr, Circuit.eval_oneGate, Threshold.interpretation_threshold, id_eq]
  rw [threshold_one_right, decide_eq_true_iff]

private theorem depth_thrOr (m : ℕ) : (thrOr m).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem totalFanIn_thrOr (m : ℕ) : (thrOr m).totalFanIn = m :=
  Circuit.totalFanIn_oneGate (σ := Threshold.signature) (.threshold m 1) id

/-- Depth-`≤ 2` threshold circuit testing equality of a `w`-bit block with a fixed `target`, using
at most `2 * w` wires. -/
private def eqBlockCircuit {w : ℕ} (target : BitString w) : Circuit Threshold.signature w 1 :=
  let matchBit : Fin w → Circuit Threshold.signature w 1 := fun j =>
    if target j then Circuit.wiring Threshold.signature fun _ => j
    else Circuit.oneGate (σ := Threshold.signature) .not fun _ => j
  (Circuit.oneGate (σ := Threshold.signature) (.threshold w w) id).comp (Circuit.pi matchBit)

private theorem eval_eqBlockCircuit {w : ℕ} (target x : BitString w) :
    (eqBlockCircuit target).eval Threshold.interpretation x 0 = decide (x = target) := by
  dsimp only [eqBlockCircuit]
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Threshold.interpretation_threshold, threshold_self,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [id_eq, Circuit.eval_pi]
  constructor
  · intro h
    funext j
    have hj := h j
    cases htj : target j <;> simp only [htj, Bool.false_eq_true, ↓reduceIte,
      Circuit.eval_wiring, Circuit.eval_oneGate, Threshold.interpretation_not,
      Bool.not_eq_true'] at hj
    · exact hj
    · exact hj
  · rintro rfl j
    cases hxj : x j <;> simp [hxj]

private theorem depth_eqBlockCircuit_le {w : ℕ} (target : BitString w) :
    (eqBlockCircuit target).depth ≤ 2 := by
  circuit_bound [eqBlockCircuit]

private theorem totalFanIn_eqBlockCircuit_le {w : ℕ} (target : BitString w) :
    (eqBlockCircuit target).totalFanIn ≤ 2 * w := by
  rw [eqBlockCircuit, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate, Circuit.totalFanIn_pi]
  have hsum : ∑ j : Fin w,
      (if target j then Circuit.wiring Threshold.signature fun _ => j
       else Circuit.oneGate (σ := Threshold.signature) .not fun _ => j).totalFanIn ≤ w := by
    refine (sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
    split_ifs <;> simp [Threshold.signature]
  exact (Nat.add_le_add_right hsum w).trans_eq (by omega)

end ThresholdGadgets

/-! ### One block-contraction level for `groupWordLanguage enc` -/

section BlockContractionLevel

/-- Constant wire index inside `N * w + (1 + 1)` holding `false` or `true`. -/
private def levelConstWire (N w : ℕ) (b : Bool) : Fin (N * w + (1 + 1)) :=
  if b then Fin.natAdd (N * w) (Fin.natAdd 1 0) else Fin.natAdd (N * w) (Fin.castAdd 1 0)

/-- Wiring for the `(r, idx)` identity query in `contractLevelCircuit`: prepends `enc (eG idx)⁻¹`
before the `m` blocks starting at `r * m` (padded by `enc 1` past `N`). -/
private noncomputable def levelBlockQueryArgs {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N m : ℕ)
    (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) (p : Fin ((m + 1) * w)) :
    Fin (N * w + (1 + 1)) :=
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  if p.val / w = 0 then
    levelConstWire N w (enc (eG idx)⁻¹ ⟨p.val % w, Nat.mod_lt p.val hw⟩)
  else
    let pos := r.val * m + (p.val / w - 1)
    if hpos : pos < N then
      Fin.castAdd (1 + 1) ⟨pos * w + p.val % w, by
        have h1 : (pos + 1) * w ≤ N * w := Nat.mul_le_mul_right w hpos
        have h2 := Nat.mod_lt p.val hw
        nlinarith⟩
    else
      levelConstWire N w (enc 1 ⟨p.val % w, Nat.mod_lt p.val hw⟩)

/-- Decode bit `t` of block `r` from the indicator array `R * |G|` by a single unbounded `OR`. -/
private noncomputable def decodeGroupBitGate {G : Type*} [Fintype G] {w R : ℕ}
    (enc : G ↪ BitString w) (r : Fin R) (t : Fin w) :
    Circuit Threshold.signature (R * Fintype.card G) 1 :=
  let cG := Fintype.card G
  let eG : Fin cG ≃ G := (Fintype.equivFin G).symm
  let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) t
  (thrOr L.length).comp
    (Circuit.wiring Threshold.signature fun i : Fin L.length =>
      finProdFinEquiv (r, L[i.val]'i.isLt))

@[local circuit_bound]
private theorem depth_decodeGroupBitGate_le {G : Type*} [Fintype G] {w R : ℕ}
    (enc : G ↪ BitString w) (r : Fin R) (t : Fin w) :
    (decodeGroupBitGate enc r t).depth ≤ 1 := by
  circuit_bound [decodeGroupBitGate, depth_thrOr]

private theorem totalFanIn_decodeGroupBitGate_le {G : Type*} [Fintype G] {w R : ℕ}
    (enc : G ↪ BitString w) (r : Fin R) (t : Fin w) :
    (decodeGroupBitGate enc r t).totalFanIn ≤ Fintype.card G := by
  simp only [decodeGroupBitGate, Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring, zero_add,
    totalFanIn_thrOr]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- Appends shared `false` and `true` constant wires to `N * w` input bits. -/
private def levelWithConsts (N w : ℕ) :
    Circuit Threshold.signature (N * w) (N * w + (1 + 1)) :=
  (Circuit.wiring Threshold.signature id).append ((thrConst false).append (thrConst true))

/-- Parallel indicator layer computing `blockProd r = eG idx` for every `(r, idx)`. -/
private noncomputable def levelAllInd {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    Circuit Threshold.signature (N * w + (1 + 1)) ((N ⌈/⌉ m) * Fintype.card G) :=
  Circuit.pi fun p : Fin ((N ⌈/⌉ m) * Fintype.card G) =>
    let rc := finProdFinEquiv.symm p
    D.comp (Circuit.wiring Threshold.signature (levelBlockQueryArgs hw enc N m rc.1 rc.2))

/-- Parallel bit-decoding layer outputting `N ⌈/⌉ m` encoded `w`-bit blocks. -/
private noncomputable def levelAllBits {G : Type*} [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (R : ℕ) :
    Circuit Threshold.signature (R * Fintype.card G) (R * w) :=
  Circuit.pi fun p : Fin (R * w) =>
    let r : Fin R := ⟨p.val / w, Nat.div_lt_of_lt_mul (by linarith [p.isLt, mul_comm R w])⟩
    let t : Fin w := ⟨p.val % w, Nat.mod_lt p.val hw⟩
    decodeGroupBitGate enc r t

/-- Given an identity-test threshold circuit `D` for `m + 1` blocks of `w` bits (`m ≥ 1`), build a
single threshold circuit contracting `N` blocks of `w` bits into `R = ⌈N / m⌉` blocks of `w` bits,
preserving the total group product in depth `≤ D.depth + 2` and wire count
`≤ R * (|G| * D.totalFanIn + w * |G|)`. -/
private noncomputable def contractLevelCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    Circuit Threshold.signature (N * w) ((N ⌈/⌉ m) * w) :=
  ((levelAllBits hw enc (N ⌈/⌉ m)).comp (levelAllInd hw enc N D)).comp (levelWithConsts N w)

private noncomputable def levelElemAt {G : Type*} [Group G] {w : ℕ} (enc : G ↪ BitString w)
    (N : ℕ) (x : BitString (N * w)) (pos : ℕ) : G :=
  if hpos : pos < N then
    decodeGroupBlock enc fun j : Fin w =>
      x ⟨pos * w + j.val, by
        have := Nat.mul_le_mul_right w hpos
        nlinarith [j.isLt]⟩
  else 1

private noncomputable def levelBlockProd {G : Type*} [Group G] {w : ℕ} (enc : G ↪ BitString w)
    (N m : ℕ) (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) : G :=
  (List.ofFn fun col : Fin m => levelElemAt enc N x (r.val * m + col.val)).prod

private theorem eval_levelWithConsts_in {N w : ℕ} (x : BitString (N * w)) (i : Fin (N * w)) :
    (levelWithConsts N w).eval Threshold.interpretation x (Fin.castAdd (1 + 1) i) = x i := by
  dsimp only [levelWithConsts]
  rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
  rfl

private theorem eval_levelWithConsts_const {N w : ℕ} (x : BitString (N * w)) (b : Bool) :
    (levelWithConsts N w).eval Threshold.interpretation x (levelConstWire N w b) = b := by
  dsimp only [levelWithConsts, levelConstWire]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_append, Fin.append_right,
      Fin.append_left, eval_thrConst]
  · simp only [↓reduceIte, Circuit.eval_append, Fin.append_right, eval_thrConst]

private theorem eval_levelBlockQueryArgs_zero {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N m : ℕ) (x : BitString (N * w))
    (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) (j : Fin w)
    (hj : 0 * w + j.val < (m + 1) * w) :
    (levelWithConsts N w).eval Threshold.interpretation x
        (levelBlockQueryArgs hw enc N m r idx ⟨0 * w + j.val, hj⟩) =
      enc ((Fintype.equivFin G).symm idx)⁻¹ j := by
  dsimp only [levelBlockQueryArgs]
  rw [ite_eq_left (block_div hw 0 j), eval_levelWithConsts_const]
  exact congrArg (enc ((Fintype.equivFin G).symm idx)⁻¹) (Fin.ext (block_mod 0 j))

private theorem eval_levelBlockQueryArgs_succ {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N m : ℕ) (x : BitString (N * w))
    (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) (col : ℕ) (j : Fin w)
    (hj : (col + 1) * w + j.val < (m + 1) * w) :
    (levelWithConsts N w).eval Threshold.interpretation x
        (levelBlockQueryArgs hw enc N m r idx ⟨(col + 1) * w + j.val, hj⟩) =
      if hpos : r.val * m + col < N then
        x ⟨(r.val * m + col) * w + j.val, by
          have := Nat.mul_le_mul_right w hpos
          nlinarith [j.isLt]⟩
      else enc 1 j := by
  dsimp only [levelBlockQueryArgs]
  have hne : ((col + 1) * w + j.val) / w ≠ 0 := by
    rw [block_div hw]
    omega
  rw [ite_eq_right hne]
  have hcol : ((col + 1) * w + j.val) / w - 1 = col := by
    rw [block_div hw]
    omega
  have hrem : ((col + 1) * w + j.val) % w = j.val := block_mod (col + 1) j
  by_cases hpos : r.val * m + col < N
  · have hpos' : r.val * m + (((col + 1) * w + j.val) / w - 1) < N := by rwa [hcol]
    rw [dite_eq_left hpos', dite_eq_left hpos, eval_levelWithConsts_in]
    exact congrArg x (Fin.ext (by simp only [hcol, hrem]))
  · have hpos' : ¬ r.val * m + (((col + 1) * w + j.val) / w - 1) < N := by rwa [hcol]
    rw [dite_eq_right hpos', dite_eq_right hpos, eval_levelWithConsts_const]
    exact congrArg (enc 1) (Fin.ext hrem)

private theorem eval_levelAllInd_cell {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) :
    (levelAllInd hw enc N D).eval Threshold.interpretation
        ((levelWithConsts N w).eval Threshold.interpretation x) (finProdFinEquiv (r, idx)) =
      decide (levelBlockProd enc N m x r = (Fintype.equivFin G).symm idx) := by
  dsimp only [levelAllInd]
  rw [Circuit.eval_pi]
  dsimp only
  rw [Equiv.symm_apply_apply, Circuit.eval_comp, Circuit.eval_wiring]
  rw [congrFun (hD _) 0, single_apply, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff,
    decide_eq_true_iff]
  have hdiv_len : ((m + 1) * w) / w = m + 1 := Nat.mul_div_cancel _ hw
  let lhsFn (i : Fin (((m + 1) * w) / w)) : G :=
    decodeGroupBlock enc fun j : Fin w =>
      (levelWithConsts N w).eval Threshold.interpretation x
        (levelBlockQueryArgs hw enc N m r idx ⟨i.val * w + j.val, by
          have h1 : (i.val + 1) * w ≤ (((m + 1) * w) / w) * w := Nat.mul_le_mul_right w i.isLt
          have h2 : (((m + 1) * w) / w) * w ≤ (m + 1) * w :=
            Nat.mul_comm w _ ▸ Nat.mul_div_le _ _
          nlinarith [j.isLt]⟩)
  have hblocks : List.ofFn lhsFn =
      ((Fintype.equivFin G).symm idx)⁻¹ ::
        List.ofFn fun col : Fin m => levelElemAt enc N x (r.val * m + col.val) :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_cons, List.length_ofFn, hdiv_len])
      fun i _ h₂ => by
        rw [List.getElem_ofFn]
        dsimp only [lhsFn]
        rcases i with _ | col
        · rw [List.getElem_cons_zero]
          have h0 : ∀ j : Fin w, 0 * w + j.val < (m + 1) * w := fun j =>
            lt_of_lt_of_le (by simpa only [zero_mul, zero_add] using j.isLt)
              (Nat.le_mul_of_pos_left w (Nat.succ_pos m))
          have henc : (fun j : Fin w => (levelWithConsts N w).eval Threshold.interpretation x
              (levelBlockQueryArgs hw enc N m r idx ⟨0 * w + j.val, h0 j⟩)) =
              enc ((Fintype.equivFin G).symm idx)⁻¹ :=
            funext fun j => eval_levelBlockQueryArgs_zero hw enc N m x r idx j (h0 j)
          rw [henc, decodeGroupBlock_enc]
        · rw [List.getElem_cons_succ, List.getElem_ofFn]
          have hc_lt : col < m := by
            rw [List.length_cons, List.length_ofFn] at h₂
            omega
          have hc : ∀ j : Fin w, (col + 1) * w + j.val < (m + 1) * w := fun j => by
            have : (col + 2) * w ≤ (m + 1) * w := Nat.mul_le_mul_right w (by omega)
            nlinarith [j.isLt]
          dsimp only [levelElemAt]
          by_cases hpos : r.val * m + col < N
          · rw [dite_eq_left hpos]
            congr 1
            funext j
            rw [eval_levelBlockQueryArgs_succ hw enc N m x r idx col j (hc j), dite_eq_left hpos]
          · rw [dite_eq_right hpos]
            have henc : (fun j : Fin w => (levelWithConsts N w).eval Threshold.interpretation x
                (levelBlockQueryArgs hw enc N m r idx ⟨(col + 1) * w + j.val, hc j⟩)) = enc 1 :=
              funext fun j => by
                rw [eval_levelBlockQueryArgs_succ hw enc N m x r idx col j (hc j),
                  dite_eq_right hpos]
            rw [henc, decodeGroupBlock_enc]
  change (List.ofFn lhsFn).prod = 1 ↔ _
  rw [hblocks, List.prod_cons, inv_mul_eq_one, eq_comm]
  rfl

private theorem eval_contractLevelCircuit_block {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) :
    (fun j : Fin w =>
      (contractLevelCircuit hw enc N D).eval Threshold.interpretation x
        ⟨r.val * w + j.val, by
          have := Nat.mul_le_mul_right w r.isLt
          nlinarith [j.isLt]⟩) =
      enc (levelBlockProd enc N m x r) := by
  classical
  let cG := Fintype.card G
  let eG : Fin cG ≃ G := (Fintype.equivFin G).symm
  funext j
  have hr_eq : (⟨(r.val * w + j.val) / w, Nat.div_lt_of_lt_mul (by
      have := r.isLt
      nlinarith [j.isLt])⟩ : Fin (N ⌈/⌉ m)) = r := Fin.ext (block_div hw r.val j)
  have hj_eq : (⟨(r.val * w + j.val) % w, Nat.mod_lt _ hw⟩ : Fin w) = j :=
    Fin.ext (block_mod r.val j)
  dsimp only [contractLevelCircuit, levelAllBits]
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_pi]
  dsimp only
  rw [hr_eq, hj_eq]
  dsimp only [decodeGroupBitGate]
  rw [Circuit.eval_comp, Circuit.eval_wiring, Bool.eq_iff_iff, eval_thrOr]
  let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) j
  constructor
  · rintro ⟨i, hi⟩
    have hcell := eval_levelAllInd_cell hw enc N D hD x r (L[i.val]'i.isLt)
    have hi' : levelBlockProd enc N m x r = eG (L[i.val]'i.isLt) :=
      decide_eq_true_iff.1 (hcell.symm.trans hi)
    exact hi' ▸ (List.mem_filter.1 (List.getElem_mem i.isLt)).2
  · intro hbit
    let idx₀ := eG.symm (levelBlockProd enc N m x r)
    have hmem : idx₀ ∈ L := List.mem_filter.2 ⟨List.mem_finRange idx₀, by
      simpa only [idx₀, Equiv.apply_symm_apply] using hbit⟩
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    change (levelAllInd hw enc N D).eval Threshold.interpretation
      ((levelWithConsts N w).eval Threshold.interpretation x) (finProdFinEquiv (r, L[i]'hi_lt)) =
        true
    rw [eval_levelAllInd_cell hw enc N D hD x r (L[i]'hi_lt), hi_eq, decide_eq_true_iff]
    simp only [idx₀, eG, Equiv.apply_symm_apply]

private theorem eval_contractLevelCircuit_and_range {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) :
    (∀ r : Fin (N ⌈/⌉ m), ∃ g : G,
      (fun j : Fin w =>
        (contractLevelCircuit hw enc N D).eval Threshold.interpretation x
          ⟨r.val * w + j.val, by
            have := Nat.mul_le_mul_right w r.isLt
            nlinarith [j.isLt]⟩) = enc g) ∧
    (List.ofFn fun r : Fin (N ⌈/⌉ m) =>
      decodeGroupBlock enc fun j : Fin w =>
        (contractLevelCircuit hw enc N D).eval Threshold.interpretation x
          ⟨r.val * w + j.val, by
            have := Nat.mul_le_mul_right w r.isLt
            nlinarith [j.isLt]⟩).prod =
      (List.ofFn fun i : Fin N =>
        decodeGroupBlock enc fun j : Fin w =>
          x ⟨i.val * w + j.val, by
            have := Nat.mul_le_mul_right w i.isLt
            nlinarith [j.isLt]⟩).prod := by
  classical
  let R := N ⌈/⌉ m
  have hout := eval_contractLevelCircuit_block hw enc N D hD x
  refine ⟨fun r => ⟨levelBlockProd enc N m x r, hout r⟩, ?_⟩
  have hlist_eq :
      (List.ofFn fun r : Fin R => decodeGroupBlock enc fun j : Fin w =>
        (contractLevelCircuit hw enc N D).eval Threshold.interpretation x
          ⟨r.val * w + j.val, by
            have := Nat.mul_le_mul_right w r.isLt
            nlinarith [j.isLt]⟩) =
        List.ofFn fun r : Fin R => levelBlockProd enc N m x r :=
    congrArg List.ofFn (funext fun r => by rw [hout r, decodeGroupBlock_enc])
  rw [hlist_eq]
  dsimp only [levelBlockProd]
  rw [prod_ofFn_prod_ofFn (levelElemAt enc N x)]
  exact prod_ofFn_pad_ones (Nat.le_ceilDiv_mul hm) fun i hi =>
    decodeGroupBlock enc fun j : Fin w =>
      x ⟨i * w + j.val, by
        have := Nat.mul_le_mul_right w hi
        nlinarith [j.isLt]⟩

private theorem depth_contractLevelCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    (contractLevelCircuit hw enc N D).depth ≤ D.depth + 2 := by
  circuit_bound [contractLevelCircuit, levelWithConsts, levelAllInd, levelAllBits, depth_thrConst]

private theorem totalFanIn_contractLevelCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    (contractLevelCircuit hw enc N D).totalFanIn ≤
      (N ⌈/⌉ m) * (Fintype.card G * D.totalFanIn + w * Fintype.card G) := by
  have hwc : (levelWithConsts N w).totalFanIn = 0 := by
    simp only [levelWithConsts, Circuit.totalFanIn_append, Circuit.totalFanIn_wiring,
      totalFanIn_thrConst]
  have hInd : (levelAllInd hw enc N D).totalFanIn =
      (N ⌈/⌉ m) * Fintype.card G * D.totalFanIn := by
    simp only [levelAllInd, Circuit.totalFanIn_pi, Circuit.totalFanIn_comp,
      Circuit.totalFanIn_wiring, zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hBits : (levelAllBits hw enc (N ⌈/⌉ m)).totalFanIn ≤
      (N ⌈/⌉ m) * w * Fintype.card G := by
    rw [levelAllBits, Circuit.totalFanIn_pi]
    exact (sum_le_sum (g := fun _ => Fintype.card G) fun _ _ =>
      totalFanIn_decodeGroupBitGate_le enc _ _).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  simp only [contractLevelCircuit, Circuit.totalFanIn_comp, hwc, hInd, zero_add]
  calc (N ⌈/⌉ m) * Fintype.card G * D.totalFanIn + (levelAllBits hw enc (N ⌈/⌉ m)).totalFanIn
      ≤ (N ⌈/⌉ m) * Fintype.card G * D.totalFanIn + (N ⌈/⌉ m) * w * Fintype.card G := by omega
    _ = (N ⌈/⌉ m) * (Fintype.card G * D.totalFanIn + w * Fintype.card G) := by ring

end BlockContractionLevel

/-! ### Iterating `d` geometric contraction levels -/

section IteratedLevels

/-- Block count remaining after `i` levels of contraction with block sizes `m 0, ..., m (i - 1)`. -/
private def levelBlocks (N₀ : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀
  | i + 1 => levelBlocks N₀ m i ⌈/⌉ m i

private theorem levelBlocks_eq_ceilDiv_prod (N₀ : ℕ) (m : ℕ → ℕ)
    (hm : ∀ j, 1 ≤ m j) :
    ∀ i : ℕ, levelBlocks N₀ m i = N₀ ⌈/⌉ ∏ j ∈ range i, m j := by
  intro i
  induction i with
  | zero => simp [levelBlocks]
  | succ i ih =>
    rw [levelBlocks, ih, prod_range_succ,
      Nat.ceilDiv_ceilDiv (Finset.prod_pos fun j _ => hm j) (hm i)]

private theorem levelBlocks_pos {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j) :
    ∀ i : ℕ, 1 ≤ levelBlocks N₀ m i := by
  intro i
  induction i with
  | zero => exact hN₀
  | succ i ih =>
    rw [levelBlocks, Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.le_div_iff_mul_le (hm i)).2 (by omega)

/-- Compose `i` levels of `contractLevelCircuit` from `N₀ * w` inputs to `levelBlocks N₀ m i * w`
outputs. -/
private noncomputable def iteratedContractCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1) :
    (i : ℕ) → Circuit Threshold.signature (N₀ * w) (levelBlocks N₀ m i * w)
  | 0 => Circuit.wiring Threshold.signature id
  | i + 1 =>
    (contractLevelCircuit hw enc (levelBlocks N₀ m i) (D i)).comp
      (iteratedContractCircuit hw enc N₀ m D i)

private theorem eval_iteratedContractCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m j + 1) * w))))
    (x : BitString (N₀ * w)) :
    ∀ i : ℕ,
      (List.ofFn fun r : Fin (levelBlocks N₀ m i) =>
        decodeGroupBlock enc fun j : Fin w =>
          (iteratedContractCircuit hw enc N₀ m D i).eval Threshold.interpretation x
            ⟨r.val * w + j.val, by
              have := Nat.mul_le_mul_right w r.isLt
              nlinarith [j.isLt]⟩).prod =
        (List.ofFn fun r : Fin N₀ =>
          decodeGroupBlock enc fun j : Fin w =>
            x ⟨r.val * w + j.val, by
              have := Nat.mul_le_mul_right w r.isLt
              nlinarith [j.isLt]⟩).prod := by
  intro i
  induction i with
  | zero =>
    dsimp only [iteratedContractCircuit, levelBlocks]
    simp only [Circuit.eval_wiring, Function.comp_id]
  | succ i ih =>
    dsimp only [iteratedContractCircuit, levelBlocks]
    have hcomp :
        ((contractLevelCircuit hw enc (levelBlocks N₀ m i) (D i)).comp
          (iteratedContractCircuit hw enc N₀ m D i)).eval Threshold.interpretation x =
        (contractLevelCircuit hw enc (levelBlocks N₀ m i) (D i)).eval Threshold.interpretation
          ((iteratedContractCircuit hw enc N₀ m D i).eval Threshold.interpretation x) :=
      Circuit.eval_comp _ _ _
    simp only [hcomp]
    rw [(eval_contractLevelCircuit_and_range hw enc (levelBlocks N₀ m i) (hm i) (D i) (hD i) _).2]
    exact ih

private theorem range_iteratedContractCircuit_succ {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m j + 1) * w))))
    (x : BitString (N₀ * w)) (i : ℕ) (r : Fin (levelBlocks N₀ m (i + 1))) :
    ∃ g : G,
      (fun j : Fin w =>
        (iteratedContractCircuit hw enc N₀ m D (i + 1)).eval Threshold.interpretation x
          ⟨r.val * w + j.val, by
            have := Nat.mul_le_mul_right w r.isLt
            nlinarith [j.isLt]⟩) = enc g := by
  dsimp only [iteratedContractCircuit, levelBlocks]
  have hcomp :
      ((contractLevelCircuit hw enc (levelBlocks N₀ m i) (D i)).comp
        (iteratedContractCircuit hw enc N₀ m D i)).eval Threshold.interpretation x =
      (contractLevelCircuit hw enc (levelBlocks N₀ m i) (D i)).eval Threshold.interpretation
        ((iteratedContractCircuit hw enc N₀ m D i).eval Threshold.interpretation x) :=
    Circuit.eval_comp _ _ _
  simp only [hcomp]
  exact (eval_contractLevelCircuit_and_range hw enc (levelBlocks N₀ m i) (hm i) (D i) (hD i) _).1 r

private theorem depth_iteratedContractCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    {d₀ : ℕ} (hd : ∀ j, (D j).depth ≤ d₀) :
    ∀ i : ℕ, (iteratedContractCircuit hw enc N₀ m D i).depth ≤ i * (d₀ + 2) := by
  intro i
  induction i with
  | zero =>
    change (Circuit.wiring Threshold.signature (id : Fin (N₀ * w) → Fin (N₀ * w))).depth ≤ 0 * _
    rw [Circuit.depth_wiring]
    exact Nat.zero_le _
  | succ i ih =>
    have := depth_contractLevelCircuit_le hw enc (levelBlocks N₀ m i) (D i)
    have := hd i
    circuit_bound [iteratedContractCircuit, levelBlocks]

private theorem totalFanIn_iteratedContractCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1) :
    ∀ i : ℕ, (iteratedContractCircuit hw enc N₀ m D i).totalFanIn ≤
      ∑ j ∈ range i,
        levelBlocks N₀ m (j + 1) * (Fintype.card G * (D j).totalFanIn + w * Fintype.card G) := by
  intro i
  induction i with
  | zero =>
    simp only [iteratedContractCircuit, levelBlocks, Circuit.totalFanIn_wiring, range_zero,
      sum_empty, le_refl]
  | succ i ih =>
    rw [sum_range_succ]
    dsimp only [iteratedContractCircuit, levelBlocks]
    rw [Circuit.totalFanIn_comp]
    exact Nat.add_le_add ih (totalFanIn_contractLevelCircuit_le hw enc (levelBlocks N₀ m i) (D i))

private theorem totalFanIn_wrap_eqBlock_le {n N₀ w M : ℕ}
    (truncWire : Fin (N₀ * w) → Fin n)
    (core : Circuit Threshold.signature (N₀ * w) M)
    (castOut : Fin w → Fin M)
    (target : BitString w) :
    (((eqBlockCircuit target).comp (Circuit.wiring Threshold.signature castOut)).comp
      (core.comp (Circuit.wiring Threshold.signature truncWire))).totalFanIn ≤
      core.totalFanIn + 2 * w := by
  simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring, zero_add]
  have heq := totalFanIn_eqBlockCircuit_le target
  omega

private theorem wrap_iteratedContractCircuit_computes {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) {n d : ℕ} (hd : 1 ≤ d)
    (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m j + 1) * w))))
    (hNd : levelBlocks (n / w) m d = 1) :
    let truncFn : Fin ((n / w) * w) → Fin n := fun i =>
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_comm w (n / w) ▸ Nat.mul_div_le n w)⟩
    let castFn : Fin w → Fin (levelBlocks (n / w) m d * w) := fun j =>
      ⟨j.val, by
        rw [hNd, one_mul]
        exact j.isLt⟩
    (((eqBlockCircuit (enc 1)).comp (Circuit.wiring Threshold.signature castFn)).comp
      ((iteratedContractCircuit hw enc (n / w) m D d).comp
        (Circuit.wiring Threshold.signature truncFn))).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice n)) := by
  intro truncFn castFn x
  funext o
  rw [Subsingleton.elim o 0, single_apply, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp,
    eval_eqBlockCircuit, Bool.eq_iff_iff, decide_eq_true_iff, slice_groupWordLanguage_eq_true_iff]
  let x' : BitString ((n / w) * w) :=
    (Circuit.wiring Threshold.signature truncFn).eval Threshold.interpretation x
  let y : BitString (levelBlocks (n / w) m d * w) :=
    (iteratedContractCircuit hw enc (n / w) m D d).eval Threshold.interpretation x'
  have hcore := eval_iteratedContractCircuit hw enc (n / w) m hm D hD x' d
  have hcast_eq : (Circuit.wiring Threshold.signature castFn).eval Threshold.interpretation y =
      fun j : Fin w => y ⟨0 * w + j.val, by
        rw [hNd, one_mul, zero_mul, zero_add]
        exact j.isLt⟩ := by
    funext j
    simp only [Circuit.eval_wiring, castFn, Function.comp_apply, zero_mul, zero_add]
  have hsingleton :
      (List.ofFn fun r : Fin (levelBlocks (n / w) m d) =>
        decodeGroupBlock enc fun j : Fin w =>
          y ⟨r.val * w + j.val, by
            have := Nat.mul_le_mul_right w r.isLt
            nlinarith [j.isLt]⟩) =
      [decodeGroupBlock enc
        ((Circuit.wiring Threshold.signature castFn).eval Threshold.interpretation y)] := by
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_singleton, hNd])
      fun i _ hi₂ => ?_
    rw [List.length_singleton] at hi₂
    have hi0 : i = 0 := by omega
    subst hi0
    rw [List.getElem_ofFn, List.getElem_singleton, hcast_eq]
  have hprod_eq :
      decodeGroupBlock enc
        ((Circuit.wiring Threshold.signature castFn).eval Threshold.interpretation y) =
      (List.ofFn fun i : Fin (n / w) => decodeGroupBlock enc fun j : Fin w =>
        x ⟨i.val * w + j.val, by
          have h1 : (i.val + 1) * w ≤ (n / w) * w := Nat.mul_le_mul_right w i.isLt
          have h2 : (n / w) * w ≤ n := Nat.mul_comm w (n / w) ▸ Nat.mul_div_le n w
          nlinarith [j.isLt]⟩).prod := by
    rw [hsingleton, List.prod_singleton] at hcore
    exact hcore
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hpos_r : 0 < levelBlocks (n / w) m (d' + 1) := by
    rw [← hd', hNd]
    omega
  obtain ⟨g, hg⟩ := range_iteratedContractCircuit_succ hw enc (n / w) m hm D hD x' d' ⟨0, hpos_r⟩
  have hcast_enc :
      (Circuit.wiring Threshold.signature castFn).eval Threshold.interpretation y = enc g := by
    rw [hcast_eq]
    convert hg using 1
    subst hd'
    rfl
  rw [← hprod_eq, hcast_enc, decodeGroupBlock_enc, enc.apply_eq_iff_eq]

private theorem wrap_iteratedContractCircuit_depth_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) {n d d₀ : ℕ}
    (m : ℕ → ℕ) (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).depth ≤ d₀)
    (truncFn : Fin ((n / w) * w) → Fin n)
    (castFn : Fin w → Fin (levelBlocks (n / w) m d * w)) :
    (((eqBlockCircuit (enc 1)).comp (Circuit.wiring Threshold.signature castFn)).comp
      ((iteratedContractCircuit hw enc (n / w) m D d).comp
        (Circuit.wiring Threshold.signature truncFn))).depth ≤ d * (d₀ + 2) + 2 := by
  have := depth_eqBlockCircuit_le (enc 1)
  have := depth_iteratedContractCircuit_le hw enc (n / w) m D hD d
  circuit_bound

end IteratedLevels

/-! ### Geometric level schedule and wire-count bounds -/

section GeometricSchedule

private noncomputable def geomBlockSize (k d n j : ℕ) : ℕ :=
  let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  let γ : ℝ := 1 / (β ^ d - 1)
  Nat.ceil ((n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1)))

private theorem geom_exp_props {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let s : ℕ → ℝ := fun i => γ * β ^ i
    (0 < (k : ℝ) - 1) ∧ (1 < β) ∧ (0 < γ) ∧
      (∀ i, γ ≤ s i) ∧ (s d = 1 + γ) ∧ (∀ i ≤ d, s i ≤ 1 + γ) ∧
      (∀ i, (k : ℝ) * (s i / ((k : ℝ) - 1)) = s (i + 1)) := by
  intro β γ s
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hβ_gt1 : (1 : ℝ) < β := by
    dsimp only [β]
    rw [one_lt_div hk1_pos]
    linarith
  have hβd_gt1 : (1 : ℝ) < β ^ d := one_lt_pow₀ hβ_gt1 (by omega)
  have hγ_pos : 0 < γ := one_div_pos.2 (by linarith)
  have hs_d : s d = 1 + γ := by
    dsimp only [s, γ]
    have hne : β ^ d - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hk1_pos, hβ_gt1, hγ_pos, fun i => ?_, hs_d, fun i hi => ?_, fun i => ?_⟩
  · dsimp only [s]
    have h1 : (1 : ℝ) ≤ β ^ i := one_le_pow₀ hβ_gt1.le
    nlinarith
  · rw [← hs_d]
    dsimp only [s]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ_gt1.le hi) hγ_pos.le
  · dsimp only [s, β]
    rw [pow_succ]
    field_simp

private theorem geomBlockSize_bounds {k d n : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (j : ℕ) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let e : ℝ := (γ * β ^ j) / ((k : ℝ) - 1)
    (n : ℝ) ^ e ≤ (geomBlockSize k d n j : ℝ) ∧
      1 ≤ geomBlockSize k d n j ∧
      (geomBlockSize k d n j : ℝ) ≤ 2 * (n : ℝ) ^ e := by
  intro β γ e
  obtain ⟨hk1_pos, hβ_gt1, hγ_pos, -, -, -, -⟩ := geom_exp_props hk hd
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    linarith only [hβ_gt1]
  have he_nn : 0 ≤ e := div_nonneg (mul_nonneg hγ_pos.le (pow_nonneg hβ_nn j)) hk1_pos.le
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ e := Real.one_le_rpow hnR_ge1 he_nn
  have hge : (n : ℝ) ^ e ≤ (geomBlockSize k d n j : ℝ) := Nat.le_ceil _
  have hge1 : 1 ≤ geomBlockSize k d n j := by exact_mod_cast (h1.trans hge)
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ e)
  refine ⟨hge, hge1, ?_⟩
  dsimp only [geomBlockSize]
  linarith only [h1, hlt]

private theorem prod_geomBlockSize_ge {k d n : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (i : ℕ) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    (n : ℝ) ^ (γ * β ^ i - γ) ≤ ((∏ j ∈ range i, geomBlockSize k d n j : ℕ) : ℝ) := by
  intro β γ
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (n : ℝ) ^ (∑ j ∈ range i, (γ * β ^ j) / ((k : ℝ) - 1)) =
      ∏ j ∈ range i, (n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1)) :=
    Real.rpow_sum_of_pos hnR_pos _ _
  have hsum : ∑ j ∈ range i, (γ * β ^ j) / ((k : ℝ) - 1) = γ * β ^ i - γ := by
    rw [sum_geom_exp (d := d) hk i]
    ring
  rw [← hsum, h1, Nat.cast_prod]
  gcongr with j _
  exact (geomBlockSize_bounds hk hd hn j).1

private theorem levelBlocks_geom_eq_one {w k d n : ℕ} (hw : 1 ≤ w) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hnw : w ≤ n) :
    levelBlocks (n / w) (geomBlockSize k d n) d = 1 := by
  have hn1 : 1 ≤ n := hw.trans hnw
  have hN₀_pos : 1 ≤ n / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
  have hm_ge1 : ∀ j, 1 ≤ geomBlockSize k d n j := fun j => (geomBlockSize_bounds hk hd hn1 j).2.1
  have hge1 := levelBlocks_pos hN₀_pos (geomBlockSize k d n) hm_ge1 d
  obtain ⟨-, -, -, -, hs_d, -, -⟩ := geom_exp_props hk hd
  have hle1 : levelBlocks (n / w) (geomBlockSize k d n) d ≤ 1 := by
    rw [levelBlocks_eq_ceilDiv_prod (n / w) _ hm_ge1 d,
      Nat.ceilDiv_le_iff (Finset.prod_pos fun j _ => hm_ge1 j), one_mul]
    have hprod_n : (n : ℝ) ≤ ((∏ j ∈ range d, geomBlockSize k d n j : ℕ) : ℝ) := by
      have h := prod_geomBlockSize_ge hk hd hn1 d
      dsimp only at h
      have h1 : (1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)) *
          ((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1) = 1 := by
        linarith only [hs_d]
      rw [h1, Real.rpow_one] at h
      exact h
    have hprod_nat : n ≤ ∏ j ∈ range d, geomBlockSize k d n j := by exact_mod_cast hprod_n
    exact (Nat.div_le_self n w).trans hprod_nat
  omega

private theorem levelBlocks_geom_le {w k d n j : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hj : j < d) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    (levelBlocks (n / w) (geomBlockSize k d n) (j + 1) : ℝ) ≤
      2 * (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) := by
  intro β γ
  obtain ⟨-, -, -, -, -, hs_le_sd, -⟩ := geom_exp_props hk hd
  have hm_ge1 : ∀ l, 1 ≤ geomBlockSize k d n l := fun l => (geomBlockSize_bounds hk hd hn l).2.1
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [levelBlocks_eq_ceilDiv_prod (n / w) _ hm_ge1 (j + 1)]
  have hprod_pos : 0 < ∏ l ∈ range (j + 1), geomBlockSize k d n l :=
    Finset.prod_pos fun l _ => hm_ge1 l
  have hceil := cast_ceilDiv_le_div_add_one (a := n / w) hprod_pos
  have hN₀R : ((n / w : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n w
  have hdiv_le : ((n / w : ℕ) : ℝ) / ((∏ l ∈ range (j + 1), geomBlockSize k d n l : ℕ) : ℝ) ≤
      (n : ℝ) / (n : ℝ) ^ (γ * β ^ (j + 1) - γ) :=
    div_le_div₀ (by positivity) hN₀R (by positivity) (prod_geomBlockSize_ge hk hd hn (j + 1))
  have hrpow_div : (n : ℝ) / (n : ℝ) ^ (γ * β ^ (j + 1) - γ) =
      (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) := by real_log
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) :=
    Real.one_le_rpow hnR_ge1 (by linarith only [hs_le_sd (j + 1) (by omega)])
  linarith only [hceil, hdiv_le, hrpow_div, h1_le]

private theorem level_wire_bound_geom {w k d n j cG totalW : ℕ} {C₁ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (hj : j < d) (hC₁ : 0 ≤ C₁)
    (hD : (totalW : ℝ) ≤ C₁ * (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ^ k) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let C_blk : ℝ := (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k + (w : ℝ) * (cG : ℝ)
    ((levelBlocks (n / w) (geomBlockSize k d n) (j + 1) * (cG * totalW + w * cG) : ℕ) : ℝ) ≤
      2 * C_blk * (n : ℝ) ^ (1 + γ) := by
  intro β γ C_blk
  obtain ⟨-, hβ_gt1, hγ_pos, -, -, -, hs_step⟩ := geom_exp_props hk hd
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨-, hm_ge1, hm_le2⟩ := geomBlockSize_bounds hk hd hn j
  have hN_le := levelBlocks_geom_le (w := w) hk hd hn hj
  have hm1 : (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ≤
      4 * (w : ℝ) * (n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1)) := by
    have hm1_nat : geomBlockSize k d n j + 1 ≤ 2 * geomBlockSize k d n j := by omega
    cast_nlinarith only [hm1_nat, hm_le2]
  have hpow_k : (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ^ k ≤
      (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
    calc (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ^ k
        ≤ (4 * (w : ℝ) * (n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1))) ^ k :=
          pow_le_pow_left₀ (by positivity) hm1 k
      _ = (4 * (w : ℝ)) ^ k * ((n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1))) ^ k := mul_pow _ _ _
      _ = (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
          rw [show ((n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1))) ^ k = (n : ℝ) ^ (γ * β ^ (j + 1)) by
            real_log [hs_step j]]
  have hDj : (totalW : ℝ) ≤ C₁ * ((4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1))) :=
    hD.trans (mul_le_mul_of_nonneg_left hpow_k hC₁)
  have h1_le_ns : (1 : ℝ) ≤ (n : ℝ) ^ (γ * β ^ (j + 1)) :=
    Real.one_le_rpow hnR_ge1 (mul_nonneg hγ_pos.le (pow_nonneg (by linarith) _))
  have hD_le : ((cG * totalW + w * cG : ℕ) : ℝ) ≤ C_blk * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
    have hterm1 : (cG : ℝ) * (totalW : ℝ) ≤
        (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
      have h := mul_le_mul_of_nonneg_left hDj (Nat.cast_nonneg cG)
      linarith only [h]
    have hterm2 : (w : ℝ) * (cG : ℝ) ≤ (w : ℝ) * (cG : ℝ) * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
      have hwc_nn : (0 : ℝ) ≤ (w : ℝ) * (cG : ℝ) := by positivity
      nlinarith only [h1_le_ns, hwc_nn]
    push_cast
    have hCblk : C_blk * (n : ℝ) ^ (γ * β ^ (j + 1)) =
        (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) +
          (w : ℝ) * (cG : ℝ) * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
      dsimp only [C_blk]
      ring
    linarith only [hterm1, hterm2, hCblk]
  push_cast at hD_le ⊢
  calc (levelBlocks (n / w) (geomBlockSize k d n) (j + 1) : ℝ) *
        ((cG : ℝ) * (totalW : ℝ) + (w : ℝ) * (cG : ℝ))
      ≤ (2 * (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1))) * (C_blk * (n : ℝ) ^ (γ * β ^ (j + 1))) :=
        mul_le_mul hN_le hD_le (by positivity) (by positivity)
    _ = 2 * C_blk * ((n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) * (n : ℝ) ^ (γ * β ^ (j + 1))) := by ring
    _ = 2 * C_blk * (n : ℝ) ^ (1 + γ) := by
        rw [← Real.rpow_add hnR_pos, sub_add_cancel]

private theorem geomBlockSize_ge_of_ge_Nmin {w k d M₀ n : ℕ} (hw : 1 ≤ w) (hk : 2 ≤ k)
    (hd : 1 ≤ d)
    (hn : max (max w 2) (Nat.ceil (((M₀ + 1 : ℕ) : ℝ) ^
      (((k : ℝ) - 1) / (1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)))) + 1) ≤ n) (j : ℕ) :
    M₀ ≤ (geomBlockSize k d n j + 1) * w := by
  obtain ⟨hk1_pos, -, hγ_pos, hs_ge_γ, -, -, -⟩ := geom_exp_props hk hd
  let γ : ℝ := 1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)
  have hn1 : 1 ≤ n := hw.trans ((le_trans (le_max_left w 2) (le_max_left _ _)).trans hn)
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hceil : (((M₀ + 1 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / γ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
  have hγ_pos' : 0 < γ := hγ_pos
  have hM0_rpow : ((M₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (γ / ((k : ℝ) - 1)) := by real_log [hceil]
  have hexp_le := div_le_div_of_nonneg_right (hs_ge_γ j) hk1_pos.le
  have h1 : ((M₀ + 1 : ℕ) : ℝ) ≤ (geomBlockSize k d n j : ℝ) :=
    hM0_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hnR_ge1 hexp_le).trans
      (geomBlockSize_bounds hk hd hn1 j).1)
  have : M₀ + 1 ≤ geomBlockSize k d n j := by exact_mod_cast h1
  exact (by omega : M₀ ≤ geomBlockSize k d n j).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hw))

end GeometricSchedule

/-! ### Main unweighted-threshold finite-group bootstrapping theorems -/

/-- **Unweighted-threshold finite-group depth–wire bootstrapping** (1-bit finite-group,
unweighted-`Threshold.signature` form after [ChenTell2019] Section 2.1, sharpening
[AllenderKoucky2010]; general finite monoids and weighted LTFs are out of scope): for any group
`G` with an injective `w`-bit block encoding `enc : G ↪ BitString w` (`w ≥ 1`), if
`groupWordLanguage enc` has depth-`d₀` unweighted threshold circuits with at most `C₀ * m ^ k`
wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then there is a constant `C > 0`
(independent of `d` and `n`) such that for every `d ≥ 1` and all sufficiently large `n`,
`(groupWordLanguage enc).slice n` is computed by an unweighted threshold circuit of depth at most
`d * (d₀ + 2) + 2` and wire count at most `C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))`. -/
theorem exists_depth_wire_tradeoff_groupWordLanguage {G : Type*} [Group G] {w : ℕ} (hw : 1 ≤ w)
    (enc : G ↪ BitString w) {k d₀ : ℕ} {C₀ : ℝ} (hk : 2 ≤ k)
    (hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single ((groupWordLanguage enc).slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ C₀ * (m : ℝ) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single ((groupWordLanguage enc).slice n)) ∧
        D.depth ≤ d * (d₀ + 2) + 2 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((k : ℝ) / (k - 1)) ^ d - 1)) := by
  classical
  have : Fintype G := Fintype.ofInjective enc enc.injective
  let cG : ℕ := Fintype.card G
  let C₁ : ℝ := max C₀ 1
  let C_blk : ℝ := (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k + (w : ℝ) * (cG : ℝ)
  let C : ℝ := 2 * C_blk + 2 * (w : ℝ)
  have hC_pos : 0 < C := by
    have hcG : (0 : ℝ) < cG := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨1⟩)
    have hC₁ : (0 : ℝ) < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
    have hwR : (0 : ℝ) < w := Nat.cast_pos.2 hw
    dsimp only [C, C_blk]
    positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hC
  refine ⟨C, hC_pos, fun d hd => ?_⟩
  obtain ⟨-, -, hγ_pos, -, -, -, -⟩ := geom_exp_props hk hd
  let γ : ℝ := 1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)
  let N_min : ℕ := max (max w 2) (Nat.ceil (((M₀ + 1 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / γ)) + 1)
  filter_upwards [eventually_ge_atTop N_min] with n hn
  have hnw : w ≤ n := (le_trans (le_max_left w 2) (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := hw.trans hnw
  let m : ℕ → ℕ := geomBlockSize k d n
  have hm_ge1 : ∀ j, 1 ≤ m j := fun j => (geomBlockSize_bounds hk hd hn1 j).2.1
  choose D hD_comp hD_depth hD_wires using fun j =>
    hM₀ ((m j + 1) * w) (geomBlockSize_ge_of_ge_Nmin hw hk hd hn j)
  have hNd_eq1 : levelBlocks (n / w) m d = 1 := levelBlocks_geom_eq_one hw hk hd hnw
  let truncFn : Fin ((n / w) * w) → Fin n := fun i =>
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_comm w (n / w) ▸ Nat.mul_div_le n w)⟩
  let castFn : Fin w → Fin (levelBlocks (n / w) m d * w) := fun j =>
    ⟨j.val, by
      rw [hNd_eq1, one_mul]
      exact j.isLt⟩
  let core := iteratedContractCircuit hw enc (n / w) m D d
  let fullCirc : Circuit Threshold.signature n 1 :=
    ((eqBlockCircuit (enc 1)).comp (Circuit.wiring Threshold.signature castFn)).comp
      (core.comp (Circuit.wiring Threshold.signature truncFn))
  refine ⟨fullCirc,
    wrap_iteratedContractCircuit_computes hw enc hd m hm_ge1 D hD_comp hNd_eq1,
    wrap_iteratedContractCircuit_depth_le hw enc m D hD_depth truncFn castFn, ?_⟩
  have hfull_R : (fullCirc.totalFanIn : ℝ) ≤ (core.totalFanIn : ℝ) + 2 * (w : ℝ) := by
    exact_mod_cast totalFanIn_wrap_eqBlock_le truncFn core castFn (enc 1)
  have hcore_R : (core.totalFanIn : ℝ) ≤ ∑ j ∈ range d,
      ((levelBlocks (n / w) m (j + 1) * (cG * (D j).totalFanIn + w * cG) : ℕ) : ℝ) := by
    exact_mod_cast totalFanIn_iteratedContractCircuit_le hw enc (n / w) m D d
  have hsum_R : (core.totalFanIn : ℝ) ≤ (d : ℝ) * (2 * C_blk * (n : ℝ) ^ (1 + γ)) := by
    refine hcore_R.trans ((sum_le_sum (g := fun _ => 2 * C_blk * (n : ℝ) ^ (1 + γ))
      fun j hj => ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
    exact level_wire_bound_geom hk hd hn1 (mem_range.1 hj) (zero_le_one.trans (le_max_right C₀ 1))
      ((hD_wires j).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)))
  have h1_le_ng : (1 : ℝ) ≤ (n : ℝ) ^ (1 + γ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by linarith only [hγ_pos])
  have hdn : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (1 + γ) := by cast_nlinarith only [hd, h1_le_ng]
  have h2w_le : 2 * (w : ℝ) ≤ 2 * (w : ℝ) * (d : ℝ) * (n : ℝ) ^ (1 + γ) := by
    cast_nlinarith only [hdn]
  change (fullCirc.totalFanIn : ℝ) ≤ (2 * C_blk + 2 * (w : ℝ)) * (d : ℝ) * (n : ℝ) ^ (1 + γ)
  linarith only [hfull_R, hsum_R, h2w_le]

/-- **Unweighted-threshold bootstrapping for `s5WordLanguage`** (unweighted `Threshold.signature`
form after [ChenTell2019] Section 2.1 and [AllenderKoucky2010]; arbitrary-weight LTF circuits are
out of scope): if `s5WordLanguage` has depth-`d₀` unweighted threshold circuits with at most
`C₀ * m ^ k` wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then for every `d ≥ 1`
it has unweighted threshold circuits of depth `≤ d * (d₀ + 2) + 2` and at most
`C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))` wires at all sufficiently large lengths `n`. -/
theorem exists_depth_wire_tradeoff_s5WordLanguage
    {k d₀ : ℕ} {C₀ : ℝ} (hk : 2 ≤ k)
    (hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ C₀ * (m : ℝ) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
        D.depth ≤ d * (d₀ + 2) + 2 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((k : ℝ) / (k - 1)) ^ d - 1)) :=
  exists_depth_wire_tradeoff_groupWordLanguage (by decide) encPermFive hk hC

/-- **Unweighted-threshold bootstrapping for `s5WordLanguage`, `TC0Wires` class form**
(unweighted-`TC0Wires` form of [ChenTell2019] Theorem 2; arbitrary-weight LTF circuits are out of
scope): if `s5WordLanguage ∈ TC0Wires`, then there exist `β > 1`, `a : ℕ`, and `C > 0` such that
for every `d ≥ 1` and all sufficiently large `n`, `s5WordLanguage.slice n` has unweighted threshold
circuits of depth `≤ a * d + a` and wire count `≤ C * d * n ^ (1 + 1 / (β ^ d - 1))`. -/
theorem exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires
    (h : s5WordLanguage ∈ TC0Wires) :
    ∃ (β : ℝ) (a : ℕ) (C : ℝ), 1 < β ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
        D.depth ≤ a * d + a ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (β ^ d - 1)) := by
  rw [TC0Wires_eq_constDepthWires_threshold] at h
  obtain ⟨d₀, s, hs, hS⟩ := h
  obtain ⟨c_s, k_s, hk_s⟩ := polynomiallyBounded_iff_le.1 hs
  let k : ℕ := max k_s 2
  have hk2 : 2 ≤ k := le_max_right k_s 2
  have hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ ((c_s * 2 ^ k : ℕ) : ℝ) * (m : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨D, hDc, hDd, _, hDw⟩ := hS m
    refine ⟨D, hDc, hDd, ?_⟩
    have hsm : D.totalFanIn ≤ c_s * 2 ^ k * m ^ k := by
      calc D.totalFanIn ≤ s m := hDw
        _ ≤ c_s * (m + 1) ^ k_s := hk_s m
        _ ≤ c_s * (2 * m) ^ k := by
            refine Nat.mul_le_mul_left c_s ?_
            exact (Nat.pow_le_pow_left (by omega) k_s).trans
              (Nat.pow_le_pow_right (by omega) (le_max_left k_s 2))
        _ = c_s * 2 ^ k * m ^ k := by
            rw [Nat.mul_pow]
            ring
    exact_mod_cast hsm
  obtain ⟨C, hC_pos, htrade⟩ := exists_depth_wire_tradeoff_s5WordLanguage hk2 hC
  let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hβ_gt1 : (1 : ℝ) < β := by
    dsimp only [β]
    rw [one_lt_div (by cast_linarith)]
    cast_linarith
  refine ⟨β, d₀ + 2, C, hβ_gt1, hC_pos, fun d hd => ?_⟩
  filter_upwards [htrade d hd] with n ⟨D, hDc, hDd, hDw⟩
  refine ⟨D, hDc, ?_, hDw⟩
  have : d * (d₀ + 2) + 2 ≤ (d₀ + 2) * d + (d₀ + 2) := by
    rw [mul_comm d (d₀ + 2)]
    omega
  exact hDd.trans this

private theorem eventually_depth_exponent_dominates {β : ℝ} (hβ : 1 < β) (a : ℕ) :
    let a' : ℕ := max a 1
    let γ : ℝ := β ^ (1 / (2 * (a' : ℝ)))
    ∀ᶠ D : ℕ in atTop,
      let d : ℕ := D / a' - 1
      1 ≤ d ∧ a * d + a ≤ D ∧ 1 / (β ^ d - 1) ≤ γ ^ (-(D : ℝ)) := by
  intro a' γ
  have ha'_ge1 : 1 ≤ a' := le_max_right a 1
  have ha_le : a ≤ a' := le_max_left a 1
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.2 ha'_ge1
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hβ (by positivity)
  have htend : Tendsto (fun D : ℕ => γ ^ D) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hγ_gt1
  filter_upwards [htend.eventually_ge_atTop (2 * β ^ 2), eventually_ge_atTop (2 * a')] with
    D hγD hD2a
  have hdiv_ge2 : 2 ≤ D / a' := (Nat.le_div_iff_mul_le ha'_ge1).2 (by omega)
  set d : ℕ := D / a' - 1
  have hd_succ : d + 1 = D / a' := by omega
  have hda : a * d + a ≤ D := by
    calc a * d + a = a * (d + 1) := by ring
      _ ≤ a' * (D / a') := hd_succ ▸ Nat.mul_le_mul_right _ ha_le
      _ ≤ D := Nat.mul_div_le D a'
  refine ⟨by omega, hda, ?_⟩
  have hD_lt : D < a' * (d + 2) := by
    have hmod := Nat.mod_lt D ha'_ge1
    have hdm := Nat.div_add_mod D a'
    nlinarith
  have hd_ge_div : (D : ℝ) / (a' : ℝ) - 2 ≤ (d : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ ha'_pos]
    cast_nlinarith only [hD_lt]
  have hγD_pos : 0 < γ ^ D := pow_pos (zero_lt_one.trans hγ_gt1) D
  have hγD_ge1 : (1 : ℝ) ≤ γ ^ D := one_le_pow₀ hγ_gt1.le
  have hsq_le : (γ ^ D) ^ 2 / β ^ 2 ≤ β ^ d := by
    have hsq_eq : (γ ^ D) ^ 2 / β ^ 2 = β ^ ((D : ℝ) / (a' : ℝ) - 2) := by
      rw [← Real.rpow_natCast γ D]
      real_log [γ]
    rw [hsq_eq, ← Real.rpow_natCast β d]
    exact Real.rpow_le_rpow_of_exponent_le hβ.le hd_ge_div
  have hden_le : γ ^ D ≤ β ^ d - 1 := by
    have hdiv : γ ^ D + 1 ≤ (γ ^ D) ^ 2 / β ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hβ_pos)]
      nlinarith
    linarith
  rw [Real.rpow_neg (zero_lt_one.trans hγ_gt1).le, Real.rpow_natCast, ← one_div]
  exact one_div_le_one_div_of_le hγD_pos hden_le

/-- **Unweighted-threshold `TC0Wires ⊂ NC 1` separation from depth-`D` wire lower bounds**
(unweighted-`TC0Wires` form of [ChenTell2019] ECCC TR18-199 Section 1.1.1, Corollary 3, p. 3; the
unweighted `Threshold.signature` hypothesis is weaker than a weighted-LTF lower bound via
`WeightedThreshold.ofThreshold`, while the conclusion separates unweighted `TC0Wires ⊂ NC 1`): if
for every `γ > 1` there are infinitely many depths `D` (`∃ᶠ D in atTop`) at which infinitely many
lengths force more than `C * n ^ (1 + γ ^ (-D))` wires in depth-`≤ D` unweighted
`Threshold.signature` circuits for `s5WordLanguage` (for every constant `C`), then
`TC0Wires ⊂ NC 1`. -/
theorem TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound
    (hlb : ∀ γ : ℝ, 1 < γ → ∃ᶠ D in atTop, ∀ C : ℝ, ∃ᶠ n in atTop,
      ∀ E : Circuit Threshold.signature n 1,
        E.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → E.depth ≤ D →
          C * (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) < E.totalFanIn) :
    TC0Wires ⊂ NC 1 := by
  refine (Set.ssubset_iff_of_subset TC0Wires_subset_NC_one).2
    ⟨s5WordLanguage, s5WordLanguage_mem_NC_one, fun hmem => ?_⟩
  obtain ⟨β, a, C, hβ, hC_pos, htrade⟩ :=
    exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires hmem
  let a' : ℕ := max a 1
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast (le_max_right a 1)
  let γ : ℝ := β ^ (1 / (2 * (a' : ℝ)))
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hβ (by positivity)
  obtain ⟨D, hD_low, hd1, ha_le, hexp_le⟩ :=
    ((hlb γ hγ_gt1).and_eventually (eventually_depth_exponent_dominates hβ a)).exists
  set d : ℕ := D / a' - 1
  have hev := (htrade d hd1).and (eventually_ge_atTop 1)
  obtain ⟨n, hlow, ⟨E, hEc, hEd, hEw⟩, hn1⟩ := ((hD_low (C * d)).and_eventually hev).exists
  have hgt := hlow E hEc (hEd.trans ha_le)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow_le : (n : ℝ) ^ (1 + 1 / (β ^ d - 1)) ≤ (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hle : (E.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) :=
    hEw.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
  exact not_lt_of_ge hle hgt

/-! ### Unconditional non-vacuous instantiation on `parity` (`k = 2`) -/

section ParityInstantiation

private theorem exists_zModTwo_quad_threshold_circuit :
    ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single ((groupWordLanguage encZModTwo).slice m)) ∧
      D.depth ≤ 4 ∧ (D.totalFanIn : ℝ) ≤ (4 : ℝ) * (m : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  let notG : Circuit Threshold.signature 1 1 := Circuit.oneGate .not id
  refine ⟨notG.comp (Threshold.parityCircuit m), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp]
    simp only [notG, Circuit.eval_oneGate, Threshold.interpretation_not, id_eq, single_apply]
    rw [congrFun (Threshold.computes_parityCircuit x) 0, single_apply,
      slice_groupWordLanguage_encZModTwo]
  · have := Threshold.depth_parityCircuit_le (n := m)
    circuit_bound [notG]
  · have hw1 : (notG.comp (Threshold.parityCircuit m)).totalFanIn ≤ 4 * m ^ 2 := by
      simp only [Circuit.totalFanIn_comp, notG, Circuit.totalFanIn_oneGate, Threshold.signature,
        Threshold.Op.arity]
      have hp := Threshold.totalFanIn_parityCircuit_le m
      nlinarith
    exact_mod_cast hw1

/-- **Unconditional unweighted-threshold wire bound for `parity`** (instantiating
`exists_depth_wire_tradeoff_groupWordLanguage` on `Multiplicative (ZMod 2)` at `k = 2` via
`Threshold.parityCircuit`): there is a constant `C > 0` such that for every `d ≥ 1` and all
sufficiently large `n`, `parity n` is computed by an unweighted threshold circuit of depth
`≤ 6 * d + 3` and at most `C * d * n ^ (1 + 1 / (2 ^ d - 1))` wires. -/
theorem Threshold.exists_parity_depth_wire_tradeoff :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (parity n)) ∧
        D.depth ≤ 6 * d + 3 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
  obtain ⟨C, hC_pos, htrade⟩ := exists_depth_wire_tradeoff_groupWordLanguage le_rfl encZModTwo
    (k := 2) (d₀ := 4) le_rfl exists_zModTwo_quad_threshold_circuit
  refine ⟨C + 1, by linarith, fun d hd => ?_⟩
  filter_upwards [htrade d hd, eventually_ge_atTop 1] with n ⟨D, hDc, hDd, hDw⟩ hn1
  let notG : Circuit Threshold.signature 1 1 := Circuit.oneGate .not id
  have h21 : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) = (2 : ℝ) := by norm_num
  rw [h21] at hDw
  refine ⟨notG.comp D, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp]
    simp only [notG, Circuit.eval_oneGate, Threshold.interpretation_not, id_eq, single_apply]
    rw [congrFun (hDc x) 0, single_apply, slice_groupWordLanguage_encZModTwo, Bool.not_not]
  · circuit_bound [notG]
  · have hnot : (notG.comp D).totalFanIn = D.totalFanIn + 1 := by
      simp only [Circuit.totalFanIn_comp, notG, Circuit.totalFanIn_oneGate, Threshold.signature,
        Threshold.Op.arity]
    have h1_le_exp : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h2d : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) :=
        Real.one_le_rpow hnR (by positivity)
      nlinarith
    rw [hnot, Nat.cast_add, Nat.cast_one]
    linarith

end ParityInstantiation

end Cslib.Circuits.Boolean
