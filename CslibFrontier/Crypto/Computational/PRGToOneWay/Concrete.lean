/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete runtime transfer for PRG-to-OWF

Provides the machine-independent explicit halting-runtime transfer for `PRGToOneWay.test`, building
on `CslibFrontier.Crypto.Computational.PRGToOneWay` (cf. [HILL1999]).

Given a polynomial-time generator `generator` and any inverter `adversary` halting within `TA n m`
steps, `PRGToOneWay.test generator adversary` keeps `(n, word)` via
`Cslib.Probability.ComputesInTimeOn.keep_input`, evaluates `generator preimage == word`, and halts
within `2 * TA n m + c * (n + m + TA n m + 1) ^ d` steps where `c d` depend only on `generator`
(`PRGToOneWay.exists_computesInTime_test`).

Uniform asymptotic `OneWay` security from `IsPPT` adversaries is proven in
`CslibFrontier.Crypto.Computational.PRGToOneWay`.

## Main results

* `Cslib.Crypto.PRGToOneWay.exists_computesInTime_test`: concrete halting runtime transfer for
  `PRGToOneWay.test`.

## References

* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby,
  *A Pseudorandom Generator from Any One-Way Function*][HILL1999]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace PRGToOneWay

/-- There exist constants `c d` depending only on `generator` (and never on the inverter `A`) such
that `PRGToOneWay.test generator A` halts within `2 * TA n m + c * (n + m + TA n m + 1) ^ d`
steps whenever `A` halts within `TA n m` steps. -/
theorem exists_computesInTime_test {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ∃ c d : ℕ, ∀ (A : Inverter) (TA : ℕ → ℕ → ℕ), ComputesInTime encBits TA A →
      ComputesInTime encBool
        (fun n m => 2 * TA n m + c * (n + m + TA n m + 1) ^ d)
        (test generator A) := by
  obtain ⟨c₀, hmap_with⟩ := ComputesInTimeOn.map_with (input := encProd encUnary encBits)
  let check (p : ℕ × List Bool) (preimage : List Bool) : Bool :=
    decide (generator preimage = p.2)
  have hcheck : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => check q.1 q.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime [check]
  obtain ⟨ct, dt, hc⟩ := computableInPolyTime_exists_timeAndSpace hcheck
  refine ⟨c₀ * 2 + ct * 5 ^ dt + 4, max 1 dt, fun A TA hA => ?_⟩
  have hmap := hmap_with hA.on hc (tf' := fun p => ct * (2 * (2 * p.1 + p.2.length + 1) + 1 +
      TA p.1 p.2.length + 1) ^ dt) fun p preimage hpre => by
    have hpreLen : preimage.length ≤ TA p.1 p.2.length := hA.length_le p.1 p.2 hpre
    have hinLen : (encProd (encProd encUnary encBits) encBits (p, preimage)).length ≤
        2 * (2 * p.1 + p.2.length + 1) + 1 + TA p.1 p.2.length := by
      enc_len
    exact Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt)
  have hcongr : ComputesInTime encBool (fun n m =>
      c₀ * (2 * n + m + 2) + 2 * TA n m +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4) (test generator A) :=
    (hmap.congr fun p => by
      simp only [test, check, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
      change PMF.bind _ _ = _
      congr 1; funext a; exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))).mono fun p => by
      have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * p.1 + p.2.length + 2 := by enc_len
      have h1 := Nat.mul_le_mul_left c₀ hlen
      dsimp only
      omega
  refine hcongr.mono fun n m => ?_
  have hd : dt ≤ max 1 dt := le_max_right 1 dt
  have h1 : 1 ≤ max 1 dt := le_max_left 1 dt
  have hp1 : 2 * n + m + 2 ≤ 2 * (n + m + TA n m + 1) ^ max 1 dt := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt h1) (n + m + TA n m + 1)
    nlinarith [Nat.zero_le (TA n m)]
  have hp2 : (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt ≤
      5 ^ dt * (n + m + TA n m + 1) ^ max 1 dt := by
    simpa only [Nat.one_mul] using mul_pow_le_scale (B := n + m + TA n m + 1) (e := 1)
      (D := max 1 dt) (d := dt) (K := 5) (c := 1) (by omega) (by simp [hd])
      (by rw [pow_one]; omega)
  calc c₀ * (2 * n + m + 2) + 2 * TA n m +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4
      ≤ 2 * TA n m + (c₀ * 2 + ct * 5 ^ dt + 4) * (n + m + TA n m + 1) ^ max 1 dt := by
        have hpospow : 1 ≤ (n + m + TA n m + 1) ^ max 1 dt := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith

end PRGToOneWay

end Cslib.Crypto
