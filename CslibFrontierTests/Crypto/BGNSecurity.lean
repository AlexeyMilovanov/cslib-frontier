/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BGN.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests and nonvacuity for word-level BGN encryption and IND-CPA privacy step

This module instantiates `Cslib.Crypto.BGN.GroupFamily` with the additive cyclic groups `ZMod n`
and multiplication pairing (`zmodGroupFamily`), constructs a concrete key descriptor `kd15` (`15 = 3
* 5`), checks support-level correctness and additive and multiplicative homomorphisms, and proves
nonvacuity of `Cslib.Crypto.BGN.SubgroupDecisionHard` (`not_subgroupDecisionHard_const`,
`not_subgroupDecisionHard_kd15`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGNSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BGN Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete `ZMod` composite-order pairing group family -/

/-- Modulus `max 1 q` for a natural-number group parameter `q`. -/
def zmodOrder (q : ℕ) : ℕ := max 1 q

theorem zmodOrder_ne_zero (q : ℕ) : zmodOrder q ≠ 0 := by
  simp only [zmodOrder]
  omega

/-- Polynomial-time certificate for `zmodOrder`. -/
theorem computableInPolyTime_zmodOrder :
    ComputableInPolyTime zmodOrder encNat encNat := by
  have hle : ComputableInPolyTime (fun q : ℕ => decide (1 ≤ q)) encNat encBool :=
    ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.const 1).prod ComputableInPolyTime.id')
  convert hle.ite' ComputableInPolyTime.id' (ComputableInPolyTime.const 1) using 1
  funext q
  simp only [zmodOrder, Nat.max_def, decide_eq_true_eq]

private theorem computableInPolyTime_toBits {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => encNat (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp hf

private theorem computableInPolyTime_binaryMod {α : Type} {encIn : α ↪ List Bool}
    {a m : α → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => encNat (a x % m x)) encIn encBits :=
  computableInPolyTime_toBits (ComputableInPolyTime.binary_divMod.comp (ha.prod hm)).snd'

/-- Word-level addition in `ZMod (zmodOrder q)`. -/
def zmodAdd : ℕ × List Bool × List Bool → List Bool
  | (q, x, y) => encNat ((ofBits x + ofBits y) % zmodOrder q)

/-- Word-level scalar multiplication in `ZMod (zmodOrder q)`. -/
def zmodSMul : ℕ × ℕ × List Bool → List Bool
  | (q, a, x) => encNat (a * ofBits x % zmodOrder q)

/-- Word-level bilinear pairing in `ZMod (zmodOrder q)`. -/
def zmodPair : ℕ × List Bool × List Bool → List Bool
  | (q, x, y) => encNat (ofBits x * ofBits y % zmodOrder q)

/-- Concrete `CyclicGroupFamily` of additive groups `ZMod (zmodOrder q)` with generator `1`. -/
@[reducible] def zmodCyclicFamily : CyclicGroupFamily where
  Desc := ℕ
  encDesc := encNat
  order := zmodOrder
  order_ne_zero := zmodOrder_ne_zero
  Carrier q := ZMod (zmodOrder q)
  generator _ := 1
  card_carrier q := Nat.card_zmod (zmodOrder q)
  smul_generator_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encode _ x := encNat x.val
  encode_injective q x y h := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add := zmodAdd
  add_encode q x y := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodAdd, ofBits_encNat, ZMod.val_add]
  smul := zmodSMul
  smul_encode q a x := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodSMul, ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_zmodOrder
  computableInPolyTime_generator := by
    simp only [ZMod.val_one_eq_one_mod]
    exact computableInPolyTime_binaryMod (.const 1) computableInPolyTime_zmodOrder
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.fst')
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')

/-- Concrete composite-order pairing group family with `G = GT = ZMod (zmodOrder q)` and
multiplication pairing. -/
def zmodGroupFamily : GroupFamily where
  G := zmodCyclicFamily
  decodeDesc := ofBits
  decodeDesc_enc := ofBits_encNat
  computableInPolyTime_decodeDesc := ComputableInPolyTime.bitsToNat
  CarrierT q := ZMod (zmodCyclicFamily.order q)
  generatorT _ := 1
  smul_generatorT_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encodeT _ x := encNat x.val
  encodeT_injective q x y h := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    exact ZMod.val_injective _ (encNat.injective h)
  addT := zmodAdd
  addT_encode q x y := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    simp only [zmodAdd, ofBits_encNat, ZMod.val_add]
  smulT := zmodSMul
  smulT_encode q a x := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    simp only [zmodSMul, ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  pair q := LinearMap.mul (ZMod (zmodCyclicFamily.order q)) (ZMod (zmodCyclicFamily.order q))
  pair_generator q := by
    change LinearMap.mul (ZMod (zmodOrder q)) (ZMod (zmodOrder q)) 1 1 = 1
    simp only [LinearMap.mul_apply', mul_one]
  pairEncoded := zmodPair
  pairEncoded_encode q u v := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodPair, ofBits_encNat, LinearMap.mul_apply', ZMod.val_mul]
  computableInPolyTime_addT := zmodCyclicFamily.computableInPolyTime_add
  computableInPolyTime_smulT := zmodCyclicFamily.computableInPolyTime_smul
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.fst')
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')

/-! ### Positive checks on `n = 15 = 3 * 5` -/

/-- Key descriptor for `n = 15 = 3 * 5`. -/
def kd15 : KeyDesc zmodGroupFamily where
  pub := (15 : ℕ)
  q₁ := 3
  q₂ := 5
  prime_q₁ := by norm_num
  prime_q₂ := by norm_num
  q₁_ne_q₂ := by decide
  mul_eq := rfl

/-- Constant descriptor generator returning `kd15`. -/
def constGen15 : ℕ → ProbComp (KeyDesc zmodGroupFamily) :=
  fun _ => pure kd15

private theorem keyGen_constGen15_kd {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {kd : KeyDesc zmodGroupFamily} (hkd : keys.2 = encKeyDesc zmodGroupFamily kd) :
    kd = kd15 := by
  simp only [keyGen, constGen15, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨_, rfl, _, _, h⟩ := hkeys
  exact (encKeyDesc zmodGroupFamily).injective (hkd.symm.trans (congrArg Prod.snd h))

/-- Support-level decryption correctness for `constGen15` on `m = 4 < 5`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 4)).support) :
    decrypt zmodGroupFamily keys.2 ct = some 4 := by
  obtain ⟨kd, hkd, hdec⟩ := decrypt_encrypt hkeys hct
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  simpa only [kd15] using hdec

/-- Support-level additive homomorphism for `constGen15` on `3 + 4 ≡ 2 [MOD 5]`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 3)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 4)).support) :
    decrypt zmodGroupFamily keys.2 (addCiphertexts zmodGroupFamily keys.1 ct₁ ct₂) = some 2 := by
  obtain ⟨kd, hkd, hdec⟩ := decrypt_addCiphertexts hkeys hct₁ hct₂
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  simpa only [kd15] using hdec

/-- Support-level multiplicative homomorphism for `constGen15` on `2 * 3 ≡ 1 [MOD 5]`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct₁ ct₂ ctProd : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 2)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 3)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts zmodGroupFamily n keys.1 ct₁ ct₂)).support) :
    decryptT zmodGroupFamily keys.2 ctProd = some 1 := by
  obtain ⟨kd, hkd, hdec⟩ := decryptT_mulCiphertexts hkeys hct₁ hct₂ hprod
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  simpa only [kd15] using hdec

/-! ### Nonvacuity of `SubgroupDecisionHard` -/

/-- Distinguisher that tests whether `q₁ • x = 0` on encoded elements. -/
def subgroupOrderTest (F : GroupFamily) (q₁ : ℕ) : SubgroupDecisionDistinguisher F :=
  fun _ d x => pure (decide (F.G.smul (d, q₁, F.G.encode d x) = F.G.encode d 0))

theorem subgroupOrderTest_isPPT (F : GroupFamily) (q₁ : ℕ) :
    (subgroupOrderTest F q₁).IsPPT := by
  unfold SubgroupDecisionDistinguisher.IsPPT subgroupOrderTest
  have hid : ComputableInPolyTime id (encSubgroupDecisionInput F) (encSubgroupDecisionInput F) :=
    ComputableInPolyTime.id'
  have hd := encSubgroupDecisionInput_groupParameters_polyTime F hid
  have hx := encSubgroupDecisionInput_challenge_polyTime F hid
  have hlhs := F.G.computableInPolyTime_smul_comp hd (ComputableInPolyTime.const q₁) hx
  have hrhs := F.G.computableInPolyTime_encode_zero hd
  exact (hlhs.beq hrhs).isPPTOn.congr fun x => by
    simp only [id_eq, ProbComp.eval_pure, Bool.beq_eq_decide_eq]

private theorem succProbability_sdSubgroupGame_test (F : GroupFamily) (kd : KeyDesc F) (n : ℕ) :
    Game.succProbability
      (sdSubgroupGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n) = 1 := by
  have hpure : sdSubgroupGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n =
      PMF.pure true := by
    simp only [sdSubgroupGame, Game.withSetup_pure, sdSubgroupExperiment, subgroupOrderTest,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, F.G.smul_encode]
    have hzero : ∀ a : ZMod kd.q₁,
        ((kd.q₁ : ZMod (F.G.order kd.pub)) •
          (a.val • ((kd.q₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))) = 0 := fun a => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (F.G.order kd.pub)) a.val, smul_smul, smul_smul,
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_right_comm, kd.mul_eq, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_smul]
    simp only [hzero, decide_true, PMF.bind_const]
  rw [hpure, Game.succProbability, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toNNReal_one]

private theorem succProbability_sdFullGame_test (F : GroupFamily) (kd : KeyDesc F) (n : ℕ) :
    Game.succProbability
      (sdFullGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n) = (kd.q₂ : ℝ≥0)⁻¹ := by
  have hdvd : kd.q₂ ∣ F.G.order kd.pub := ⟨kd.q₁, by rw [← kd.mul_eq, Nat.mul_comm]⟩
  let φ : ZMod (F.G.order kd.pub) →+ ZMod kd.q₂ := (ZMod.castHom hdvd (ZMod kd.q₂)).toAddMonoidHom
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective hdvd
  have hiff : ∀ a : ZMod (F.G.order kd.pub),
      ((kd.q₁ : ZMod (F.G.order kd.pub)) • (a • F.G.generator kd.pub) = 0) ↔ φ a = 0 := by
    intro a
    rw [smul_smul, ← zero_smul (ZMod (F.G.order kd.pub)) (F.G.generator kd.pub),
      (F.G.smul_generator_injective kd.pub).eq_iff]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    conv_lhs =>
      lhs
      rw [← kd.mul_eq]
    rw [Nat.mul_dvd_mul_iff_left kd.prime_q₁.pos]
    change kd.q₂ ∣ a.val ↔ ZMod.castHom hdvd (ZMod kd.q₂) a = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  simp only [sdFullGame, Game.withSetup_pure, sdFullExperiment, subgroupOrderTest,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, F.G.smul_encode,
    (F.G.encode_injective kd.pub).eq_iff]
  have hcond : (fun a : ZMod (F.G.order kd.pub) =>
      PMF.pure (decide ((kd.q₁ : ZMod (F.G.order kd.pub)) • (a • F.G.generator kd.pub) = 0))) =
      fun a => PMF.pure (decide (φ a = 0)) :=
    funext fun a => congrArg PMF.pure (decide_eq_decide.mpr (hiff a))
  have hmap :
      ((PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun a =>
          PMF.pure (decide (φ a = 0))) =
        (PMF.uniformOfFintype (ZMod kd.q₂)).bind fun b => PMF.pure (decide (b = 0)) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj, PMF.bind_map]
    rfl
  rw [hcond, hmap, Game.succProbability, PMF.bind_apply]
  have htsum : (∑' b : ZMod kd.q₂,
      PMF.uniformOfFintype (ZMod kd.q₂) b * PMF.pure (decide (b = 0)) true) =
      (kd.q₂ : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single (0 : ZMod kd.q₂)]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro b hb
      simp [PMF.pure_apply, hb]
  rw [htsum, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Nonvacuity of `SubgroupDecisionHard`**: Subgroup Decision fails for every fixed descriptor
`kd`, since `subgroupOrderTest F kd.q₁` accepts every subgroup challenge and accepts full-group
challenges only with probability `1 / kd.q₂ ≤ 1 / 2`. -/
theorem not_subgroupDecisionHard_const (F : GroupFamily) (kd : KeyDesc F) :
    ¬ SubgroupDecisionHard F (fun _ => PMF.pure kd) := by
  intro hsd
  have hneg := hsd (subgroupOrderTest F kd.q₁) (subgroupOrderTest_isPPT F kd.q₁)
  simp only [Game.advantage, succProbability_sdSubgroupGame_test,
    succProbability_sdFullGame_test] at hneg
  refine not_negligible_const ?_ hneg
  rw [ne_eq, nnDist_eq_zero]
  intro heq
  have hmul := congrArg (fun x : ℝ≥0 => x * kd.q₂) heq
  have hne : (kd.q₂ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr kd.prime_q₂.ne_zero
  rw [one_mul, inv_mul_cancel₀ hne] at hmul
  exact kd.prime_q₂.ne_one (Nat.cast_injective (hmul.trans Nat.cast_one.symm))

/-- Concrete nonvacuity instance on `zmodGroupFamily` at `kd15`. -/
theorem not_subgroupDecisionHard_kd15 :
    ¬ SubgroupDecisionHard zmodGroupFamily (fun _ => PMF.pure kd15) :=
  not_subgroupDecisionHard_const zmodGroupFamily kd15

end CslibFrontierTests.Crypto.BGNSecurity
