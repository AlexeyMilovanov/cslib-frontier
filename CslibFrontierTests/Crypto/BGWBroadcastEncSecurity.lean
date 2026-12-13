/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Word-level Boneh–Gentry–Waters broadcast encryption tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE` and
`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security`:

1. **Concrete pairing fixture and algorithm boundary tests:** reuses `primePairing` and `d7` from
   `CslibFrontierTests.Crypto.Pairing`, checks `bgwPk₁Table` puncturing at `ℓ + 1`, and checks
   `bgwCorruptedKeys` on the mixed mask `[true, false, true]` so target indices (`0`, `2`) return
   `[]` while out-of-target user `1` receives their actual non-empty key `bgwExtract`
   (matching the concrete encoded `ZMod 7` element).
2. **Positive security instantiation:** certifies a non-constant `StaticAdversary P` (`choose`
   depends on `n`) and instantiates `DecisionBDHEHard.staticIndCpa` for `ℓ := fun n => n + 2`.
3. **Nonvacuity witness:** proves `not_decisionBDHEHard_const`, showing `DecisionBDHEHard` fails
   under every constant setup law `fun _ => PMF.pure d` for any pairing group family `P`, and checks
   its concrete `d7` distinguishing advantage `0 < (6 / 49 : ℝ≥0) < 1`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.BGWBroadcastEncSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BGWBroadcastEnc
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### Concrete puncturing and key extraction checks on `ZMod 7` -/

example : (bgwPk₁Table primePairing d7 3 3).getD 4 [] = [] := by
  rw [bgwPk₁Table_eq_bdheG₁Powers, bdheG₁Powers, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by norm_num)]
  rfl

example :
    let sk : SecretKey primePairing := ⟨d7, 3, 3, 5⟩
    let keys := bgwCorruptedKeys primePairing sk [true, false, true]
    keys.getD 0 [] = [] ∧
      keys.getD 2 [] = [] ∧
      keys.getD 1 [] = bgwExtract primePairing sk 1 ∧
      keys.getD 1 [] =
        primePairing.G₀.encode d7 ((5 * 3 ^ 2 : ZMod 7) • primePairing.G₀.generator d7) ∧
      keys.getD 1 [] ≠ [] := by
  dsimp only
  have h0 : (bgwCorruptedKeys primePairing ⟨d7, 3, 3, 5⟩ [true, false, true]).getD 0 [] = [] := by
    simp [bgwCorruptedKeys]
  have h2 : (bgwCorruptedKeys primePairing ⟨d7, 3, 3, 5⟩ [true, false, true]).getD 2 [] = [] := by
    simp [bgwCorruptedKeys]
  have h1 : (bgwCorruptedKeys primePairing ⟨d7, 3, 3, 5⟩ [true, false, true]).getD 1 [] =
      bgwExtract primePairing ⟨d7, 3, 3, 5⟩ 1 := by
    simp [bgwCorruptedKeys]
  have henc : bgwExtract primePairing ⟨d7, 3, 3, 5⟩ 1 =
      primePairing.G₀.encode d7 ((5 * 3 ^ 2 : ZMod 7) • primePairing.G₀.generator d7) := by
    simpa using bgwExtract_eq primePairing ⟨d7, 3, 3, 5⟩ 1
  have hne : primePairing.G₀.encode d7 ((5 * 3 ^ 2 : ZMod 7) • primePairing.G₀.generator d7) ≠
      [] := by
    decide
  exact ⟨h0, h2, h1, h1.trans henc, (h1.trans henc) ▸ hne⟩

private def zeroStaticAdversary (P : PairingGroupFamily) : StaticAdversary P where
  State := Bool
  encState := encBool
  choose n _ := return ([decide (n = 0), false], true)
  distinguish inp := return decide (inp.candKey = [])

private theorem isPPT_zeroStaticAdversary (P : PairingGroupFamily) :
    (zeroStaticAdversary P).IsPPT := by
  constructor <;> realize_ppt [zeroStaticAdversary]

private theorem staticIndCpa_example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hbdhe : DecisionBDHEHard P setup) :
    Negligible fun n =>
      Game.advantage (bgwRealGame P (fun m => m + 2) setup (zeroStaticAdversary P) n)
        (bgwRandomGame P (fun m => m + 2) setup (zeroStaticAdversary P) n) := by
  have hsec := DecisionBDHEHard.staticIndCpa hbdhe
    (ℓ := fun m => m + 2) (by fun_prop) (fun m => by omega)
  exact hsec (zeroStaticAdversary P) (isPPT_zeroStaticAdversary P)

/-! ### Nonvacuity witness: `DecisionBDHEHard` fails under constant setup -/

private def bdheIdentityTest (P : PairingGroupFamily) : BDHEAdversary P :=
  fun _ inp => return decide (inp.candWord = P.GT.encode inp.desc (0 : P.GT.Carrier inp.desc))

private theorem isPPT_bdheIdentityTest (P : PairingGroupFamily) :
    (bdheIdentityTest P).IsPPT := by
  realize_ppt [BDHEAdversary.IsPPT, bdheIdentityTest]

private theorem bdheReal_identityTest_true (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (bdheRealGame P (fun _ => 1) (fun _ => PMF.pure d)
      (bdheIdentityTest P) n) =
      (2 * (P.G₀.order d : ℝ≥0) - 1) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hinj : Function.Injective
      (fun z : ZMod (P.G₀.order d) => P.GT.encode d (z • P.GT.generator d)) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  have htest (α t : ZMod (P.G₀.order d)) :
      decide (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) 1 α t) =
        P.GT.encode d (0 : P.GT.Carrier d)) = decide (t = 0 ∨ α = 0) := by
    have hs : sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) 1 α t =
        (t * α ^ 2) • P.GT.generator d := by
      simp [sessionKey, P.pair_generator]
    have hzero : (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d :=
      (zero_smul _ _).symm
    simp only [hs, hzero, hinj.eq_iff, mul_eq_zero, sq_eq_zero_iff]
  rw [Game.succProbability]
  dsimp only [bdheRealGame, bdheIdentityTest, Bind.bind]
  rw [PMF.pure_bind]
  simp only [ProbComp.eval_pure]
  simp_rw [htest, or_comm]
  simpa only [ZMod.card] using
    PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal
      (0 : ZMod (P.G₀.order d)) (0 : ZMod (P.G₀.order d))

private theorem bdheRandom_identityTest_true (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (bdheRandomGame P (fun _ => 1) (fun _ => PMF.pure d)
      (bdheIdentityTest P) n) = (P.G₀.order d : ℝ≥0)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hinj : Function.Injective
      (fun z : ZMod (P.G₀.order d) => P.GT.encode d (z • P.GT.generator d)) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  have htest (z : ZMod (P.G₀.order d)) :
      decide (P.GT.encode d (z • P.GT.generator d) = P.GT.encode d (0 : P.GT.Carrier d)) =
        decide (0 = z) := by
    have hzero : (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d :=
      (zero_smul _ _).symm
    simp only [hzero, hinj.eq_iff, eq_comm]
  rw [Game.succProbability]
  dsimp only [bdheRandomGame, bdheIdentityTest, Bind.bind]
  rw [PMF.pure_bind]
  simp only [ProbComp.eval_pure]
  simp_rw [htest]
  have hp := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
  rw [ZMod.card] at hp
  have hmass : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun _ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
          PMF.pure (decide (0 = z))) true = (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    simpa only [PMF.bind_apply, PMF.bind_const] using hp
  rw [hmass, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem advantage_bdheIdentityTest_const (P : PairingGroupFamily) (d : P.G₀.Desc)
    (n : ℕ) :
    Game.advantage (bdheRealGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n)
      (bdheRandomGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n) =
      (((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) := by
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  apply NNReal.eq
  rw [Game.coe_advantage, bdheReal_identityTest_true, bdheRandom_identityTest_true]
  have hqReal : (2 : ℝ) ≤ P.G₀.order d := by exact_mod_cast hq2
  push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * P.G₀.order d by exact_mod_cast (by omega)),
    Nat.cast_sub (by omega : 1 ≤ P.G₀.order d)]
  have hdiff : (2 * (P.G₀.order d : ℝ) - 1) / (P.G₀.order d : ℝ) ^ 2 -
      (P.G₀.order d : ℝ)⁻¹ = ((P.G₀.order d : ℝ) - 1) / (P.G₀.order d : ℝ) ^ 2 := by
    have hne : (P.G₀.order d : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by linarith)) (sq_nonneg _)),
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ P.G₀.order d by exact_mod_cast (by omega)),
    NNReal.coe_natCast, NNReal.coe_one]

/-- Nonvacuity witness: `DecisionBDHEHard` fails for every pairing group family `P` under every
constant setup law `fun _ => PMF.pure d`, because a PPT test detects the zero target element with
constant positive advantage `(q - 1) / q ^ 2`. -/
private theorem not_decisionBDHEHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ DecisionBDHEHard P (fun _ => PMF.pure d) := by
  intro hbdhe
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hnegl := hbdhe (fun _ => 1) (by fun_prop) (fun _ => le_rfl)
    (bdheIdentityTest P) (isPPT_bdheIdentityTest P)
  have hconst : ∀ n, Game.advantage (bdheRealGame P (fun _ => 1) (fun _ => PMF.pure d)
        (bdheIdentityTest P) n)
      (bdheRandomGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n) =
      (((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) :=
    advantage_bdheIdentityTest_const P d
  simp_rw [hconst] at hnegl
  refine not_negligible_const (c := ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2)
    ?_ hnegl
  have hnum : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (P.G₀.order d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact div_ne_zero hnum hden

example :
    Game.advantage
        (bdheRealGame primePairing (fun _ => 1) (fun _ => PMF.pure d7)
          (bdheIdentityTest primePairing) 0)
        (bdheRandomGame primePairing (fun _ => 1) (fun _ => PMF.pure d7)
          (bdheIdentityTest primePairing) 0) = (6 / 49 : ℝ≥0) ∧
      (0 : ℝ≥0) < 6 / 49 ∧ (6 / 49 : ℝ≥0) < 1 := by
  rw [advantage_bdheIdentityTest_const primePairing d7 0]
  have hord : primePairing.G₀.order d7 = 7 := rfl
  rw [hord]
  norm_num

end CslibFrontierTests.Crypto.BGWBroadcastEncSecurity
