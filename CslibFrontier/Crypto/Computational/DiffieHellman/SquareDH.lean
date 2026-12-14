/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Square Diffie–Hellman to CDH reduction

This module defines the word-level Square Diffie–Hellman game `PrimeOrderGroupFamily.sqDHWordGame`
and the uniform strict-PPT reduction `PrimeOrderGroupFamily.sqDHToCDH` from `sqDHWordGame` to
word-level `cdhWordGame` over any `PrimeOrderGroupFamily` `F`:

* When `F.order d = 2`, `a, b ∈ {0, 1}` so `(a * b) • g = g` iff `a • g = g ∧ b • g = g`, which
  `sqDHToCDH` solves directly with probability `1`.
* When `F.order d` is an odd prime, `sqDHToCDH` queries the Square-DH solver on `u + v` and
  `u - v` (via `F.wordSub`) and outputs `((q + 1) / 2)² • (z₁ - z₂)`. Because
  `(a, b) ↦ (a + b, a - b)` is a bijection on `ZMod q × ZMod q` and `Game.sq_sub_mul_le_bind`
  applies Jensen's inequality over `setup n`,
  `succProbability (sqDHWordGame)^2 ≤ succProbability (cdhWordGame)`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encWordSqDHInput`: canonical input encoding `(1ⁿ, d, pkWord)`
  for word-level Square-DH adversaries.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordZeroCDHSolver`: zero-exponent word-level CDH solver
  returning `F.encode p.1 0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.sqDHWordGame`: word-level Square Diffie–Hellman game.
* `Cslib.Crypto.PrimeOrderGroupFamily.sqDHToCDH`: uniform strict-PPT reduction from word-level
  Square-DH to word-level CDH.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_wordZeroCDHSolver`: uniform strict-PPT certificate
  for `wordZeroCDHSolver`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sqDHToCDH`: `sqDHToCDH` preserves uniform strict PPT.
* `Cslib.Crypto.PrimeOrderGroupFamily.sq_succProbability_sqDHWordGame_le_cdhWordGame`:
  `(Game.succProbability (F.sqDHWordGame setup sqAdv n) : ℝ) ^ 2 ≤
    Game.succProbability (F.cdhWordGame setup (F.sqDHToCDH sqAdv) n)`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

variable (F : PrimeOrderGroupFamily)

/-- Zero-exponent word-level CDH solver returning `F.encode p.1 0`. -/
@[expose] noncomputable def wordZeroCDHSolver :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun _ p => pure (F.encode p.1 0)

/-- `F.wordZeroCDHSolver` is uniform strict PPT. -/
theorem isPPTOn_wordZeroCDHSolver :
    IsPPTOn F.encWordCDHInput encBits (fun x => F.wordZeroCDHSolver x.1 x.2) := by
  have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
      F.encWordCDHInput F.encDesc := by fun_prop
  exact (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).isPPTOn

/-- Input encoding `(1ⁿ, d, pkWord)` for word-level Square Diffie–Hellman adversaries. -/
abbrev encWordSqDHInput : (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Word-level Square Diffie–Hellman game: draw `d ← setup n` and uniform `a : ZMod (F.order d)`,
give `(n, d, F.encode d (a • g))` to `adversary`, and accept when it outputs
`F.encode d ((a * a) • g)`. -/
@[expose] noncomputable def sqDHWordGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← $ᵗ ZMod (F.order d)
    let guess ← adversary n d (F.encode d (a • F.generator d))
    return decide (guess = F.encode d ((a * a) • F.generator d))

/-- Word-level Square-DH to CDH reduction: solves exact group order `2` directly, and for odd
prime order `q` queries `sqAdv` on `u + v` and `u - v` and outputs `((q + 1) / 2)² • (z₁ - z₂)`. -/
@[expose] noncomputable def sqDHToCDH
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool))
    (n : ℕ) (p : F.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  let (d, u, v) := p
  let gWord := F.encode d (F.generator d)
  if decide (F.order d < 3) then
    pure (if u == gWord && v == gWord then gWord else F.encode d 0)
  else do
    let z1 ← sqAdv n d (F.add (d, u, v))
    let z2 ← sqAdv n d (F.wordSub d u v)
    let inv2 := (F.order d + 1) / 2
    pure (F.smul (d, inv2 * inv2, F.wordSub d z1 z2))

/-- `sqDHToCDH` preserves uniform strict PPT whenever `sqAdv` is uniform strict PPT. -/
theorem isPPTOn_sqDHToCDH
    {sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)}
    (hSq : IsPPTOn F.encWordSqDHInput encBits fun p => sqAdv p.1 p.2.1 p.2.2) :
    IsPPTOn F.encWordCDHInput encBits fun x => F.sqDHToCDH sqAdv x.1 x.2 := by
  unfold sqDHToCDH
  realize_ppt

private theorem sqDHToCDH_orderTwo_succ (n : ℕ) (d : F.Desc) (h2 : F.order d = 2)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) :
    (F.cdhWordGame (fun _ => PMF.pure d) (F.sqDHToCDH sqAdv) n) true = 1 := by
  have hlt : F.order d < 3 := by omega
  have h0g : (F.encode d 0 == F.encode d (F.generator d)) = false :=
    beq_false_of_ne fun h => F.generator_ne_zero d (F.encode_injective d h).symm
  have hz2 : ∀ x : ZMod (F.order d), x = 0 ∨ x = 1 := fun x => by
    have hlt_x : x.val < 2 := h2 ▸ x.val_lt
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])
  unfold cdhWordGame Game.withSetup sqDHToCDH
  simp only [hlt, decide_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hpt : ∀ a b : ZMod (F.order d),
      (decide ((if (F.encode d (a • F.generator d) == F.encode d (F.generator d) &&
            F.encode d (b • F.generator d) == F.encode d (F.generator d)) = true then
          F.encode d (F.generator d)
        else F.encode d 0) = F.encode d ((a * b) • F.generator d))) = true := fun a b => by
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [h0g]
  simp_rw [hpt]
  simp [PMF.bind_const]

private theorem zmod_two_mul_half_add_one (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
  rcases hq.odd_of_ne_two h2 with ⟨k, hk⟩
  have hdiv : 2 * ((q + 1) / 2) = q + 1 := by omega
  rw [← Nat.cast_two, ← Nat.cast_mul, hdiv, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

private def polarEquiv (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p :=
    let inv2 : ZMod q := (((q + 1) / 2 : ℕ) : ZMod q)
    (inv2 * (p.1 + p.2), inv2 * (p.1 - p.2))
  left_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m
  right_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m

private theorem sqDHToCDH_odd_pt (n : ℕ) (d : F.Desc) (hn2 : ¬ F.order d < 3)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (a b : ZMod (F.order d)) :
    let inv2 := (F.order d + 1) / 2
    ProbComp.eval (sqAdv n d (F.encode d ((a + b) • F.generator d)))
        (F.encode d (((a + b) * (a + b)) • F.generator d)) *
      ProbComp.eval (sqAdv n d (F.encode d ((a - b) • F.generator d)))
        (F.encode d (((a - b) * (a - b)) • F.generator d)) ≤
      ((ProbComp.eval (sqAdv n d (F.add (d, F.encode d (a • F.generator d),
        F.encode d (b • F.generator d))))).bind fun z1 =>
        (ProbComp.eval (sqAdv n d (F.wordSub d (F.encode d (a • F.generator d))
          (F.encode d (b • F.generator d))))).bind fun z2 =>
          PMF.pure (decide (F.smul (d, inv2 * inv2, F.wordSub d z1 z2) =
            F.encode d ((a * b) • F.generator d)))) true := by
  dsimp only
  have h2 : F.order d ≠ 2 := by have := (F.prime_order d).two_le; omega
  have h2m := zmod_two_mul_half_add_one (F.order d) (F.prime_order d) h2
  have hex : F.smul (d, ((F.order d + 1) / 2) * ((F.order d + 1) / 2),
        F.wordSub d (F.encode d (((a + b) * (a + b)) • F.generator d))
          (F.encode d (((a - b) * (a - b)) • F.generator d))) =
      F.encode d ((a * b) • F.generator d) := by
    rw [F.wordSub_encode, F.smul_encode, ← sub_smul, smul_smul, Nat.cast_mul]
    refine congrArg (fun k : ZMod (F.order d) => F.encode d (k • F.generator d)) ?_
    linear_combination (2 * (((F.order d + 1) / 2 : ℕ) : ZMod (F.order d)) + 1) * (a * b) * h2m
  rw [F.add_encode, F.wordSub_encode, ← add_smul, ← sub_smul, PMF.bind_apply]
  refine (le_tsum (f := fun z1 => ProbComp.eval _ z1 * _)
    (F.encode d (((a + b) * (a + b)) • F.generator d))).trans' (mul_le_mul_right ?_ _)
  rw [PMF.bind_apply]
  refine (le_tsum (f := fun z2 => ProbComp.eval _ z2 * _)
    (F.encode d (((a - b) * (a - b)) • F.generator d))).trans' ?_
  rw [hex]
  simp

private theorem sqDHToCDH_odd_succ_ge (n : ℕ) (d : F.Desc) (hn2 : ¬ F.order d < 3)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) :
    ((F.sqDHWordGame (fun _ => PMF.pure d) sqAdv n) true) ^ 2 ≤
      (F.cdhWordGame (fun _ => PMF.pure d) (F.sqDHToCDH sqAdv) n) true := by
  have h2 : F.order d ≠ 2 := by have := (F.prime_order d).two_le; omega
  let q := F.order d
  let pSucc (s : ZMod q) : ENNReal :=
    ProbComp.eval (sqAdv n d (F.encode d (s • F.generator d)))
      (F.encode d ((s * s) • F.generator d))
  have hG : (F.sqDHWordGame (fun _ => PMF.pure d) sqAdv n) true =
      ∑ s : ZMod q, (q : ENNReal)⁻¹ * pSucc s := by
    unfold sqDHWordGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
    exact Finset.sum_congr rfl fun s _ => congrArg _ (by simp [pSucc, PMF.pure_apply])
  have hsq : (∑ s : ZMod q, (q : ENNReal)⁻¹ * pSucc s) ^ 2 =
      ∑ p : ZMod q × ZMod q, (q : ENNReal)⁻¹ * ((q : ENNReal)⁻¹ * (pSucc p.1 * pSucc p.2)) := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => by ring
  rw [hG, hsq, ← (polarEquiv q (F.prime_order d) h2).sum_comp, Fintype.sum_prod_type]
  unfold cdhWordGame Game.withSetup sqDHToCDH
  simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_right (F.sqDHToCDH_odd_pt n d hn2 sqAdv a b) _

/-- **Quantitative Square-DH to CDH reduction**: squaring the success probability of any word-level
Square-DH adversary `sqAdv` is at most the CDH success probability of `F.sqDHToCDH sqAdv`. -/
theorem sq_succProbability_sqDHWordGame_le_cdhWordGame (setup : ℕ → PMF F.Desc)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (F.sqDHWordGame setup sqAdv n) : ℝ) ^ 2 ≤
      Game.succProbability (F.cdhWordGame setup (F.sqDHToCDH sqAdv) n) := by
  let G (d : F.Desc) := F.sqDHWordGame (fun _ => PMF.pure d) sqAdv n
  let H (d : F.Desc) := F.cdhWordGame (fun _ => PMF.pure d) (F.sqDHToCDH sqAdv) n
  have hbind := Game.sq_sub_mul_le_bind (κ := 0) (setup n) G H fun d _ => ?_
  · have hG : (setup n).bind G = F.sqDHWordGame setup sqAdv n := by
      simp [G, sqDHWordGame, Game.withSetup, ProbComp.eval_bind]
    have hH : (setup n).bind H = F.cdhWordGame setup (F.sqDHToCDH sqAdv) n := by
      simp [H, cdhWordGame, Game.withSetup, ProbComp.eval_bind]
    simpa only [hG, hH, zero_mul, sub_zero] using hbind
  · by_cases hlt : F.order d < 3
    · have h2 : F.order d = 2 := by have := (F.prime_order d).two_le; omega
      have hs1 : Game.succProbability (H d) = 1 := by
        dsimp only [H]
        rw [Game.succProbability, F.sqDHToCDH_orderTwo_succ n d h2 sqAdv, ENNReal.toNNReal_one]
      have hs0 : (Game.succProbability (G d) : ℝ) ≤ 1 := by
        simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
          Probability.PMF.toReal_apply_le_one (G d) true
      rw [hs1, NNReal.coe_one, zero_mul, sub_zero]
      exact pow_le_one₀ (NNReal.coe_nonneg _) hs0
    · have hENN := F.sqDHToCDH_odd_succ_ge n d hlt sqAdv
      ennreal_to_real at hENN
      simpa [G, H, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, sub_zero] using hENN

end Cslib.Crypto.PrimeOrderGroupFamily
