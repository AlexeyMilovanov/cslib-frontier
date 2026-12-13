/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.DCF
public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder
public import CslibFrontier.Probability.IID

import CslibFrontier.Foundations.Data.List.Flatten
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.SuppCases

/-!
# Succinct function secret sharing for `L_∞` balls from distributed interval functions

A two-party randomized function secret sharing scheme for a `d`-dimensional `L_∞` ball on unsigned
`w`-bit coordinates — reconstructing to a payload `v` inside the ball and to a uniform group
element outside it — built from one distributed interval function (DIF) key pair per coordinate
(`Cslib.Crypto.Protocols.MPC.DCF.difGen`). Such succinct ball encodings are the building block of
the structure-aware PSI protocols of Garimella–Rosulek–Singh [GarimellaRosulekSingh2022]; the
construction and analysis below are original to this library, after that paper, and do not
formalize a numbered statement of it.

Coordinate `r` uses the clamped interval `[max 0 (x r - δ), min (2 ^ w - 1) (x r + δ)]`, whose
endpoints `Cslib.BitString.highBits` produces, so interval membership is exactly
`|y r - x r| ≤ δ`, with no modular wraparound. Party 0 additionally holds fresh uniform offsets
`u`, and coordinate `r` carries the DIF payload `(if r = 0 then v else 0) - u r`. The
reconstruction `∑ r, (Eval₀ r + Eval₁ r + u r)` is therefore `v` at every point of the ball, while
outside the ball it contains the fresh offset `u r` of some missed coordinate, so it is exactly
uniform.

## Main definitions

* `Cslib.Crypto.Protocols.StructureAwarePSI.bitsPoint`: the integer lattice point of a tuple of
  `w`-bit coordinates, read most significant bit first.
* `Cslib.Crypto.Protocols.StructureAwarePSI.BallDIFKey`: per-coordinate DIF keys and additive
  offsets.
* `Cslib.Crypto.Protocols.StructureAwarePSI.ballDIFGen`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.ballDIFEval`: key generation and evaluation.
* `Cslib.Crypto.Protocols.StructureAwarePSI.encodeBallDIFKey`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.encBallDIFKey`: fixed-width injective wire encoding
  over `ZMod (2 ^ m)`.

Interface lemmas (`eval_ballDIFGen`, `encBallDIFKey_apply`) expose the generated `PMF` law
(including Party 1's zero offsets) and embedding application across `module` boundaries.

## Main results

* `intervalFn_highBits`: the clamped interval around `c` is exactly `{y | |y - c| ≤ δ}`.
* `ballDIFEval_add_of_mem_ballLinf`: inside the ball the two evaluations sum to the payload.
* `map_ballDIFEval_add_of_not_mem_ballLinf`: outside the ball the sum is exactly uniform.
* `length_encodeBallDIFKey`: a key has `d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m)`
  bits, independent of the radius `δ`.

## Scope

Correctness and outside-ball uniformity hold for every abelian group `G`, every function
`prg : List Bool → List Bool` and every converter pair. Computational key privacy (from
`Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable`), concrete Stage-2 instantiation
in structure-aware PSI, and asymptotic `Gen`/`Eval` efficiency certificates remain open
(`#14000`, `#5293`).

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
-/

public section

namespace Cslib.Crypto.Protocols.StructureAwarePSI

open Cslib Cslib.BitString Cslib.Crypto.Protocols.MPC.DCF Cslib.Probability

/-- The integer lattice point `r ↦ binaryValue (x r)` of a tuple of `w`-bit coordinates, each read
most significant bit first. -/
@[expose] def bitsPoint {d w : ℕ} (x : Fin d → BitString w) : Fin d → ℤ :=
  fun r ↦ binaryValue (List.ofFn (x r))

/-- **Exact clamped intervals.** The interval `[highBits w (c - δ), highBits w (c + δ)]`, whose
endpoints clamp `c - δ` at `0` (truncated subtraction) and `c + δ` at `2 ^ w - 1`, contains exactly
the `y` with `|y - c| ≤ δ`: there is no modular wraparound. -/
theorem intervalFn_highBits {w : ℕ} {G : Type*} [Zero G] (δ : ℕ) (c y : BitString w) (β : G) :
    intervalFn (highBits w (binaryValue (List.ofFn c) - δ))
        (highBits w (binaryValue (List.ofFn c) + δ)) β y =
      if ((binaryValue (List.ofFn y) : ℤ) - binaryValue (List.ofFn c)).natAbs ≤ δ then β
      else 0 := by
  have hc := binaryValue_lt_two_pow (List.ofFn c)
  have hy := binaryValue_lt_two_pow (List.ofFn y)
  rw [List.length_ofFn] at hc hy
  simp only [intervalFn, binaryValue_ofFn_highBits]
  exact if_congr (by omega) rfl rfl

/-- A key of the succinct `L_∞`-ball scheme: one DIF key and one additive offset per coordinate.
Party 1's offsets are `0`. -/
@[ext]
structure BallDIFKey (lam d w : ℕ) (G : Type*) where
  /-- Per-coordinate DIF keys. -/
  coordKeys : Fin d → DIFKey lam w G
  /-- Per-coordinate additive offsets. -/
  offsets : Fin d → G

section Scheme

variable {G : Type} [AddCommGroup G]

/-- **Key generation.** Samples uniform offsets `u`, then runs `difGen` independently on each
clamped interval `[highBits w (x r - δ), highBits w (x r + δ)]` with payload
`(if r = 0 then v else 0) - u r`. Party 0 keeps the offsets `u`; Party 1's offsets are `0`. -/
noncomputable def ballDIFGen [Fintype G] (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    (x : Fin d → BitString w) (δ : ℕ) (v : G) :
    ProbComp (BallDIFKey lam d w G × BallDIFKey lam d w G) := do
  let u ← ProbComp.uniform (Fin d → G)
  let ks ← OracleComp.pi fun r ↦
    difGen prg lam m w conv convLeaf
      (highBits w (binaryValue (List.ofFn (x r)) - δ))
      (highBits w (binaryValue (List.ofFn (x r)) + δ))
      ((if r = 0 then v else 0) - u r)
  pure (⟨fun r ↦ (ks r).1, u⟩, ⟨fun r ↦ (ks r).2, 0⟩)

/-- PMF evaluation law for `ballDIFGen`: sample uniform offsets `u`, independently run `difGen` on
each clamped coordinate interval with payload `(if r = 0 then v else 0) - u r`, and set Party 1's
offsets to `0`. -/
theorem eval_ballDIFGen [Fintype G] (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    (x : Fin d → BitString w) (δ : ℕ) (v : G) :
    ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v) =
      (PMF.uniformOfFintype (Fin d → G)).bind fun u ↦
        (PMF.piFin fun r ↦ ProbComp.eval (difGen prg lam m w conv convLeaf
          (highBits w (binaryValue (List.ofFn (x r)) - δ))
          (highBits w (binaryValue (List.ofFn (x r)) + δ))
          ((if r = 0 then v else 0) - u r))).map fun ks ↦
          (⟨fun r ↦ (ks r).1, u⟩, ⟨fun r ↦ (ks r).2, 0⟩) := by
  simp only [ballDIFGen, pmf_norm, ProbComp.eval_uniform, ProbComp.eval_pi_eq_piFin]
  rfl

/-- **Evaluation.** The sum over coordinates of the DIF evaluation plus the key's offset. -/
@[expose] def ballDIFEval (prg : List Bool → List Bool) {lam m d w : ℕ} (conv : BitString m → G)
    (convLeaf : BitString lam → G) (key : BallDIFKey lam d w G) (y : Fin d → BitString w) : G :=
  ∑ r, (difEval prg conv convLeaf (key.coordKeys r) (y r) + key.offsets r)

/-- On every generated key pair, coordinate `r` contributes the payload share if `y r` is within
`δ` of `x r` and Party 0's offset otherwise. -/
private theorem ballDIFEval_add_of_mem_support [Fintype G] (prg : List Bool → List Bool)
    (lam m w : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} {v : G} {K : BallDIFKey lam d w G × BallDIFKey lam d w G}
    (hK : K ∈ (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).support)
    (y : Fin d → BitString w) :
    ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y =
      ∑ r, if (bitsPoint y r - bitsPoint x r).natAbs ≤ δ then (if r = 0 then v else 0)
        else K.1.offsets r := by
  supp_cases hK [ballDIFGen] with ⟨u, ks, hks, rfl⟩
  rw [ProbComp.mem_support_pi_iff] at hks
  simp only [ballDIFEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := difEval_add_eq_intervalFn prg lam m w conv convLeaf _ _ _ (hks r) (y r)
  rw [intervalFn_highBits] at h
  rw [Pi.zero_apply, add_zero, add_right_comm, h, bitsPoint, bitsPoint]
  split_ifs <;> simp

/-- **Correctness inside the ball.** For every generated key pair and every `y` in the `L_∞` ball
of radius `δ` around `x`, the two evaluations sum to the payload `v`. -/
theorem ballDIFEval_add_of_mem_ballLinf [Fintype G] (prg : List Bool → List Bool) (lam m w : ℕ)
    (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} {v : G} {K : BallDIFKey lam d w G × BallDIFKey lam d w G}
    (hK : K ∈ (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).support)
    {y : Fin d → BitString w} (hy : bitsPoint y ∈ ballLinf δ (bitsPoint x)) :
    ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y = v := by
  have hclose := distLinf_le_iff.mp (mem_ballLinf_iff.mp hy)
  rw [ballDIFEval_add_of_mem_support prg lam m w conv convLeaf hK]
  simp [hclose]

/-- **Exact uniformity outside the ball.** At every `y` outside the `L_∞` ball of radius `δ`
around `x`, the sum of the two evaluations of a generated key pair is uniform on `G`, whatever the
payload `v`. -/
theorem map_ballDIFEval_add_of_not_mem_ballLinf [Fintype G] (prg : List Bool → List Bool)
    (lam m w : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) {d : ℕ} [NeZero d]
    {x : Fin d → BitString w} {δ : ℕ} (v : G) {y : Fin d → BitString w}
    (hy : bitsPoint y ∉ ballLinf δ (bitsPoint x)) :
    (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
        (fun K ↦ ballDIFEval prg conv convLeaf K.1 y + ballDIFEval prg conv convLeaf K.2 y) =
      PMF.uniformOfFintype G := by
  classical
  let close : Fin d → Prop := fun r ↦ (bitsPoint y r - bitsPoint x r).natAbs ≤ δ
  let S := Finset.univ.filter fun r ↦ ¬ close r
  let C := ∑ r ∈ Finset.univ.filter close, if r = 0 then v else 0
  obtain ⟨r, hr⟩ := not_forall.mp fun h ↦ hy (mem_ballLinf_iff.mpr (distLinf_le_iff.mpr h))
  have hoff : (ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
      (fun K ↦ K.1.offsets) = PMF.uniformOfFintype (Fin d → G) := by
    simp only [ballDIFGen, pmf_norm, ProbComp.eval_uniform, PMF.bind_const, PMF.bind_pure]
  calc _ = ((ProbComp.eval (ballDIFGen prg lam m w conv convLeaf x δ v)).map
          (fun K ↦ K.1.offsets)).map (fun u ↦ C + ∑ r ∈ S, u r) := by
        rw [PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun K hK ↦ ?_
        rw [ballDIFEval_add_of_mem_support prg lam m w conv convLeaf hK, Finset.sum_ite]
        rfl
    _ = _ := by
        rw [hoff, show (fun u : Fin d → G ↦ C + ∑ r ∈ S, u r) = (C + ·) ∘ (∑ r ∈ S, · r) from rfl,
          ← PMF.map_comp,
          PMF.uniformOfFintype_map_sum S ⟨r, by simpa [S, close] using hr⟩,
          PMF.uniformOfFintype_map_add_left]

end Scheme

/-- Fixed-width wire encoding of a `ZMod (2 ^ m)` ball key: for each coordinate `r` in order, the
encoded DIF key `encodeDIFKey m (key.coordKeys r)` followed by the `m` low bits of
`key.offsets r`. -/
@[expose] def encodeBallDIFKey {lam d w : ℕ} (m : ℕ) (key : BallDIFKey lam d w (ZMod (2 ^ m))) :
    List Bool :=
  (List.ofFn fun r ↦ encodeDIFKey m (key.coordKeys r) ++ lowBits m (key.offsets r).val).flatten

/-- **Succinct keys.** A ball key has exactly
`d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m)` bits: linear in `d * w * (lam + m)` and
independent of the radius `δ`, whereas the ball has `(2 * δ + 1) ^ d` points. -/
@[simp] theorem length_encodeBallDIFKey {lam d w : ℕ} (m : ℕ)
    (key : BallDIFKey lam d w (ZMod (2 ^ m))) :
    (encodeBallDIFKey m key).length = d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m) := by
  simp [encodeBallDIFKey, List.sum_ofFn]

private theorem encodeBallDIFKey_injective (lam d w m : ℕ) :
    Function.Injective (encodeBallDIFKey (lam := lam) (d := d) (w := w) m) := by
  intro k₁ k₂ h
  let blk (k : BallDIFKey lam d w (ZMod (2 ^ m))) (r : Fin d) : List Bool :=
    encodeDIFKey m (k.coordKeys r) ++ lowBits m (k.offsets r).val
  let c := 2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) + m
  have hlen (k : BallDIFKey lam d w (ZMod (2 ^ m))) (r : Fin d) : (blk k r).length = c := by
    simp [blk, c]
  have hdrop (k : BallDIFKey lam d w (ZMod (2 ^ m))) (r : Fin d) :
      ((encodeBallDIFKey m k).drop (r.val * c)).take c = blk k r := by
    have htake : ((List.ofFn (blk k)).take r.val).flatten.length = r.val * c := by
      have hmap : (List.ofFn (blk k)).map List.length = List.replicate d c := by
        simp [List.map_ofFn, Function.comp_def, hlen, List.ofFn_const]
      rw [List.length_flatten, List.map_take, hmap, List.take_replicate, List.sum_replicate,
        smul_eq_mul, Nat.min_eq_left r.isLt.le]
    have hflat := List.drop_flatten_take (List.ofFn (blk k)) (j := r.val) (by simp)
    rw [htake, List.getElem_ofFn] at hflat
    rw [encodeBallDIFKey, hflat, List.take_left' (hlen k r)]
  have hblk (r : Fin d) : blk k₁ r = blk k₂ r := by
    rw [← hdrop k₁ r, ← hdrop k₂ r, h]
  refine BallDIFKey.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · exact (encDIFKey lam w m).injective
      (by simpa only [encDIFKey_apply] using (List.append_inj (hblk r) (by simp)).1)
  · simpa [wordToZModPow2_lowBits] using
      congrArg (wordToZModPow2 m) (List.append_inj (hblk r) (by simp)).2

/-- Injective flat wire encoding of `ZMod (2 ^ m)` ball DIF keys. -/
def encBallDIFKey (lam d w m : ℕ) : BallDIFKey lam d w (ZMod (2 ^ m)) ↪ List Bool :=
  ⟨encodeBallDIFKey m, encodeBallDIFKey_injective lam d w m⟩

/-- Application law for `encBallDIFKey`. -/
@[simp] theorem encBallDIFKey_apply (lam d w m : ℕ) (key : BallDIFKey lam d w (ZMod (2 ^ m))) :
    encBallDIFKey lam d w m key = encodeBallDIFKey m key := by
  rfl

/- Non-vacuity at a clamping boundary: around `x = (3, 1)` with `w = 2` and `δ = 1`, the point
`(3, 0)` is inside the ball (its first coordinate needs the clamp at `2 ^ w - 1 = 3`), while
`(0, 1)` is outside (it would be inside under wraparound, since `3 + 1 ≡ 0 [MOD 4]`). -/
private example (prg : List Bool → List Bool) (conv : BitString 2 → ZMod 4)
    (convLeaf : BitString 2 → ZMod 4) (v : ZMod 4) :
    let x : Fin 2 → BitString 2 := ![highBits 2 3, highBits 2 1]
    (∃ K ∈ (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).support,
      K.2.offsets = 0 ∧
      ballDIFEval prg conv convLeaf K.1 ![highBits 2 3, highBits 2 0] +
        ballDIFEval prg conv convLeaf K.2 ![highBits 2 3, highBits 2 0] = v) ∧
    (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).map
        (fun K ↦ ballDIFEval prg conv convLeaf K.1 ![highBits 2 0, highBits 2 1] +
          ballDIFEval prg conv convLeaf K.2 ![highBits 2 0, highBits 2 1]) =
      PMF.uniformOfFintype (ZMod 4) := by
  intro x
  obtain ⟨K, hK⟩ := (ProbComp.eval (ballDIFGen prg 2 2 2 conv convLeaf x 1 v)).support_nonempty
  have hzero : K.2.offsets = 0 := by
    have hK' := hK
    rw [eval_ballDIFGen] at hK'
    supp_cases hK' with ⟨_, _, _, rfl⟩
    rfl
  refine ⟨⟨K, hK, hzero, ballDIFEval_add_of_mem_ballLinf prg 2 2 2 conv convLeaf hK ?_⟩,
    map_ballDIFEval_add_of_not_mem_ballLinf prg 2 2 2 conv convLeaf v ?_⟩
  all_goals
    simp only [mem_ballLinf_iff, distLinf_le_iff, Fin.forall_fin_two, bitsPoint, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, binaryValue_ofFn_highBits]
    norm_num

end Cslib.Crypto.Protocols.StructureAwarePSI
