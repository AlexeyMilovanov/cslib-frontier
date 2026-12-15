/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Crypto.Primitives.PRF.KWiseIndependent
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of `PRF.label`

Quantitative query-bounded security and certified concrete breaks for the two-call label function
`Cslib.Crypto.PRF.label`:

* **Finite `Key`-polymorphic label security (`PRF.advantage_label_le_of_isQueryBounded`,
  `PRF.advantage_label_eq_zero_of_isKWiseIndependentHash`)**: `PRF.labelQuery` simulates each
  label query with `2` queries to `F`, so every `(2 * q)`-query bound on a `Key`-polymorphic
  family `F : Key → BitString (n + 1) → BitString (n + 1)` transfers to `PRF.label F` against
  `q`-query label adversaries, yielding exact `0` advantage for `(2 * q)`-wise independent `F`.
* **Word-level label bound (`PRF.advantage_label_atLevel_le_of_withinQueries`)**: transfers a
  `Game.WithinQueries` bound `ε (n + 1) (2 * q)` on `prfRealGame id family` to `W n []` (noting
  the unbounded-runtime floor `ε (n + 1) (2 * q) ≥ 1 - 2 ^ (-(n + 1))` when `q ≥ 1`, leaving a
  margin of at most `2 ^ (-(n + 1))`).
* **Certified `1`-query breaks**: two uniform strict oracle-PPT `1`-query attacks
  (`labelZeroTweakDist`, achieving `1 - 2 ^ (-(n + 2))` against the all-zero family, and
  `labelColourBitDist`, achieving `1 / 2` whenever the `1 ‖ 0^n` output is empty or starts with
  `false`) refute `Game.IndistinguishableWithin` over any resource class admitting them.

## Main definitions

* `Cslib.Crypto.labelZeroTweakDist`, `Cslib.Crypto.labelColourBitDist`: explicit `1`-query uniform
  strict oracle-PPT label distinguishers.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_simulate_labelQuery`,
  `Cslib.Crypto.PRF.advantage_label_le_of_isQueryBounded`,
  `Cslib.Crypto.PRF.advantage_label_eq_zero_of_isKWiseIndependentHash`,
  `Cslib.Crypto.PRF.advantage_label_atLevel_le_of_withinQueries`: finite and word-level
  query-bounded label PRF transfers.
* `Cslib.Crypto.advantage_labelZeroTweakDist_zeroFamily`,
  `Cslib.Crypto.not_label_indistinguishableWithin_zeroFamily`,
  `Cslib.Crypto.advantage_labelColourBitDist_eq_half`,
  `Cslib.Crypto.not_label_indistinguishableWithin_colourBit`: `1`-query concrete advantage bounds
  and refutations.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section QueryBound

/-- Answering each label query with `PRF.labelQuery` multiplies the external query budget by at
most `2`. -/
theorem PRF.isQueryBounded_simulate_labelQuery {n q : ℕ} {α : Type}
    (A : ProbOracleComp (fun _ : BitString n => BitString (n + 1) × Bool) α)
    (hA : A.IsQueryBounded q) :
    (ProbOracleComp.simulate PRF.labelQuery A).IsQueryBounded (2 * q) := by
  have h2 : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0) (fun _ : BitString n => 2)) A (2 * q) := by
    simpa [Nat.two_mul] using (hA.add hA).of_le fun x => by cases x <;> simp
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 2) (cost' := fun _ => 1)
    (fun t => ?_) h2
  unfold PRF.labelQuery
  exact ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Any `(2 * q)`-query concrete PRF bound `ε` on a `Key`-polymorphic finite family `F` transfers
to a `q`-query label PRF bound `ε` on `PRF.label F`. Because `Key` is polymorphic, `ε` can be
strictly `< 1` (and even `0`) for arbitrary query budgets `q`. -/
theorem PRF.advantage_label_le_of_isQueryBounded {Key : Type} [Fintype Key] [Nonempty Key]
    {n q : ℕ} {ε : ℝ≥0} (F : Key → BitString (n + 1) → BitString (n + 1))
    (hF : ∀ B : PRF.Adversary (BitString (n + 1)) (BitString (n + 1)),
      B.IsQueryBounded (2 * q) → PRF.advantage F B ≤ ε)
    {A : PRF.Adversary (BitString n) (BitString (n + 1) × Bool)} (hA : A.IsQueryBounded q) :
    PRF.advantage (PRF.label F) A ≤ ε := by
  rw [PRF.advantage_label]
  exact hF _ (PRF.isQueryBounded_simulate_labelQuery A hA)

/-- Every `q`-query distinguisher with `2 * q ≤ k` has `0` advantage against `PRF.label F`
when `F` is a `k`-wise independent hash family. -/
theorem PRF.advantage_label_eq_zero_of_isKWiseIndependentHash {Key : Type} [Fintype Key]
    [Nonempty Key] {n k q : ℕ} {F : Key → BitString (n + 1) → BitString (n + 1)}
    (hF : IsKWiseIndependentHash k F) (hq : 2 * q ≤ k)
    {A : PRF.Adversary (BitString n) (BitString (n + 1) × Bool)} (hA : A.IsQueryBounded q) :
    PRF.advantage (PRF.label F) A = 0 := by
  rw [PRF.advantage_label]
  exact PRF.prfAdvantage_eq_zero_of_isKWiseIndependentHash hF
    (PRF.isQueryBounded_simulate_labelQuery A hA) hq

/-- **Word-level query-bounded label bound.** For any length-preserving `family` (`hlength`), if
`family` has concrete PRF advantage at most `ε (n + 1) (2 * q)` against word distinguishers
making at most `2 * q` queries, then any label distinguisher `W` with `(W n []).IsQueryBounded q`
achieves label advantage at most `ε (n + 1) (2 * q)` against
`PRF.label (PRF.atLevel family (n + 1))`.

Because `prfRealGame id` fixes key width to `n + 1` while `Game.WithinQueries` leaves runtime and
encoded description size unbounded, any `q ≥ 1` (`2 * q ≥ 2`) forces
`ε (n + 1) (2 * q) ≥ 1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹` on every length-preserving `family`, leaving a
non-trivial `< 1` margin of at most `((2 : ℝ≥0) ^ (n + 1))⁻¹`; for `Key`-polymorphic families
achieving `0` advantage at arbitrary `q`, see `PRF.advantage_label_le_of_isQueryBounded` and
`PRF.advantage_label_eq_zero_of_isKWiseIndependentHash`. -/
theorem PRF.advantage_label_atLevel_le_of_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε)
    {W : OracleDistinguisher} {n q : ℕ} (hW : (W n []).IsQueryBounded q) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1))) ((labelCodec n).adapt (W n [])) ≤
      ε (n + 1) (2 * q) := by
  rw [advantage_label_atLevel hlength W n]
  exact hF (n + 1) (2 * q) (labelReduction W)
    (by simpa [Game.WithinQueries] using isQueryBounded_labelReduction W (n + 1) q [] hW)

end QueryBound

section Refutations

/-- Explicit `1`-query label distinguisher testing whether the `(n + 2)`-bit label of the zero
tweak `0^n` is all-zero. Achieves advantage `1 - 2 ^ (-(n + 2))` against the constant-zero
family. -/
@[expose] def labelZeroTweakDist : OracleDistinguisher :=
  fun n _ => do
    let y ← List.take (n + 2) <$> ProbOracleComp.query ((), List.replicate n false)
    return (y == List.replicate (n + 2) false)

/-- `labelZeroTweakDist` makes at most `1` external query. -/
theorem isQueryBounded_labelZeroTweakDist (n : ℕ) (aux : List Bool) :
    (labelZeroTweakDist n aux).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `labelZeroTweakDist` is uniform strict oracle PPT. -/
theorem isOraclePPT_labelZeroTweakDist :
    IsOraclePPT (Operation := Unit) encBool labelZeroTweakDist := by
  refine IsOraclePPTOn.isOraclePPT ?_
  realize_ppt [labelZeroTweakDist]

/-- Explicit `1`-query label distinguisher reading the colour bit (`y[n + 1]`) of the label of the
zero tweak `0^n`. Achieves advantage `1 / 2` against any family whose `1 ‖ 0^n` output is empty or
starts with `false`. -/
@[expose] def labelColourBitDist : OracleDistinguisher :=
  fun n _ => do
    let y ← List.take (n + 2) <$> ProbOracleComp.query ((), List.replicate n false)
    return (y.getD (n + 1) false)

/-- `labelColourBitDist` makes at most `1` external query. -/
theorem isQueryBounded_labelColourBitDist (n : ℕ) (aux : List Bool) :
    (labelColourBitDist n aux).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `labelColourBitDist` is uniform strict oracle PPT. -/
theorem isOraclePPT_labelColourBitDist :
    IsOraclePPT (Operation := Unit) encBool labelColourBitDist := by
  refine IsOraclePPTOn.isOraclePPT ?_
  realize_ppt [labelColourBitDist]

private theorem bitString_ofList_replicate_false (n : ℕ) :
    BitString.ofList n (List.replicate n false) = fun _ => false := by
  funext i
  simp [BitString.ofList]

private theorem encodeReply_eq_replicate_iff (n : ℕ) (y : BitString (n + 1) × Bool) :
    (List.ofFn y.1 ++ [y.2] == List.replicate (n + 2) false) =
      decide (y = (fun _ => false, false)) := by
  have hrep : List.replicate (n + 2) false =
      (labelCodec n).encodeReply (fun _ => false) (fun _ => false, false) := by
    change List.replicate (n + 2) false = List.ofFn (fun _ : Fin (n + 1) => false) ++ [false]
    rw [List.ofFn_const, show n + 2 = (n + 1) + 1 by omega, List.replicate_succ']
  change ((labelCodec n).encodeReply (fun _ => false) y == List.replicate (n + 2) false) = _
  rw [hrep, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ((labelCodec n).encodeReply (fun _ => false)).injective.eq_iff

private theorem eval_ideal_singleZeroTweak {n : ℕ} {W : OracleDistinguisher}
    {g : BitString (n + 1) × Bool → Bool}
    (hrun : ∀ f : BitString n → BitString (n + 1) × Bool,
      ProbComp.eval (((labelCodec n).adapt (W n [])).run (fun t => pure (f t))) =
        PMF.pure (g (f (fun _ => false)))) :
    ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (W n []))) =
      (PMF.uniformOfFintype (BitString (n + 1) × Bool)).map g := by
  rw [PRF.idealExperiment, ProbComp.eval_bind]
  simp_rw [hrun, ProbComp.eval_uniform]
  have hm := PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : BitString n => BitString (n + 1) × Bool) (fun _ : Fin n => false)
  change PMF.map (g ∘ fun f : BitString n → BitString (n + 1) × Bool => f (fun _ => false))
      (PMF.uniformOfFintype (BitString n → BitString (n + 1) × Bool)) =
    (PMF.uniformOfFintype (BitString (n + 1) × Bool)).map g
  rw [← PMF.map_comp, hm]

/-- Against the all-zero family `fun key _ => List.replicate key.length false`,
`labelZeroTweakDist` achieves exact label distinguishing advantage `1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹`
(at least `3 / 4` for every `n`). -/
theorem advantage_labelZeroTweakDist_zeroFamily (n : ℕ) :
    PRF.advantage
        (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
        ((labelCodec n).adapt (labelZeroTweakDist n [])) =
      1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
  have hreal :
      ProbComp.eval (PRF.realExperiment
        (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
        ((labelCodec n).adapt (labelZeroTweakDist n []))) true = 1 := by
    have hrun (key : BitString (n + 1)) :
        ProbComp.eval (((labelCodec n).adapt (labelZeroTweakDist n [])).run
          (fun t => pure (PRF.label
            (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)) key t))) =
          PMF.pure true := by
      rw [OracleCodec.run_adapt, labelZeroTweakDist]
      simp [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle, PRF.label, PRF.atLevel, bitString_ofList_replicate_false,
        labelCodec, OracleCodec.bitString, List.take_of_length_le,
        ← List.replicate_succ', ← List.replicate_succ]
    simp [PRF.realExperiment, ProbComp.eval_bind, hrun]
  have hideal :
      ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (labelZeroTweakDist n []))) true =
        ((2 : ℝ≥0∞) ^ (n + 2))⁻¹ := by
    rw [eval_ideal_singleZeroTweak (g := fun y =>
        (List.ofFn y.1 ++ [y.2]) == List.replicate (n + 2) false) (fun f => by
      rw [OracleCodec.run_adapt, labelZeroTweakDist]
      simp [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle, labelCodec, OracleCodec.bitString,
        bitString_ofList_replicate_false, List.take_of_length_le])]
    simp_rw [encodeReply_eq_replicate_iff]
    rw [PMF.map_decide_eq_apply_true]
    simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      pow_succ]
  have hreal_nn : Game.succProbability (ProbComp.eval (PRF.realExperiment
      (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
      ((labelCodec n).adapt (labelZeroTweakDist n [])))) = 1 := by
    rw [Game.succProbability, hreal]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (PRF.idealExperiment
      ((labelCodec n).adapt (labelZeroTweakDist n [])))) = ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
    rw [Game.succProbability, hideal]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  rw [PRF.advantage, ← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn, NNReal.coe_sub_def,
    abs_of_nonneg (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))),
    max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))]

/-- **Concrete `0^n`-tweak break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing `labelZeroTweakDist` whenever
`ε n r < 1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹`. -/
theorem not_label_indistinguishableWithin_zeroFamily
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r labelZeroTweakDist) (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun W m => ProbComp.eval (PRF.realExperiment
          (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (m + 1)))
          ((labelCodec m).adapt (W m []))))
        (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa [PRF.advantage] using
      hlt.trans_eq (advantage_labelZeroTweakDist_zeroFamily n).symm)

/-- For any family whose `1 ‖ 0^n` output is empty or starts with `false` on every `(n + 1)`-bit
key, `labelColourBitDist` achieves exact label distinguishing advantage `1 / 2`. -/
theorem advantage_labelColourBitDist_eq_half {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hfalse : ∀ key : List Bool, key.length = n + 1 →
      (family key (true :: List.replicate n false)).headD false = false) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (labelColourBitDist n [])) =
      1 / 2 := by
  have hreal :
      ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (labelColourBitDist n []))) true = 0 := by
    have hrun (key : BitString (n + 1)) :
        ProbComp.eval (((labelCodec n).adapt (labelColourBitDist n [])).run
          (fun t => pure (PRF.label (PRF.atLevel family (n + 1)) key t))) =
          PMF.pure false := by
      have hbit :
          (PRF.atLevel family (n + 1) key (Fin.cons true fun _ => false)) 0 = false := by
        have hcons :
            List.ofFn (Fin.cons true fun _ : Fin n => false) = true :: List.replicate n false := by
          simp [List.ofFn_succ, List.ofFn_const]
        have hhead := hfalse (List.ofFn key) List.length_ofFn
        rw [← hcons] at hhead
        change (family (List.ofFn key)
          (List.ofFn (Fin.cons true fun _ : Fin n => false))).getD 0 false = false
        cases hres : family (List.ofFn key)
            (List.ofFn (Fin.cons true fun _ : Fin n => false)) with
        | nil => rfl
        | cons b bs => rw [hres] at hhead; exact hhead
      rw [OracleCodec.run_adapt, labelColourBitDist]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle]
      simp [PRF.label, labelCodec, OracleCodec.bitString, bitString_ofList_replicate_false,
        List.getD_eq_getElem?_getD, hbit]
    simp [PRF.realExperiment, ProbComp.eval_bind, hrun]
  have hideal :
      ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (labelColourBitDist n []))) true =
        1 / 2 := by
    rw [eval_ideal_singleZeroTweak (g := Prod.snd) (fun f => by
      rw [OracleCodec.run_adapt, labelColourBitDist]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle]
      simp [labelCodec, OracleCodec.bitString, bitString_ofList_replicate_false,
        List.getD_eq_getElem?_getD]),
      PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_apply]
    simp [one_div]
  have hreal_nn : Game.succProbability (ProbComp.eval (PRF.realExperiment
      (PRF.label (PRF.atLevel family (n + 1)))
      ((labelCodec n).adapt (labelColourBitDist n [])))) = 0 := by
    rw [Game.succProbability, hreal]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (PRF.idealExperiment
      ((labelCodec n).adapt (labelColourBitDist n [])))) = 1 / 2 := by
    rw [Game.succProbability, hideal]
    simp [ENNReal.toNNReal_ofNat, one_div]
  rw [PRF.advantage, ← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn]
  norm_num

/-- **Concrete colour-bit break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing `labelColourBitDist` whenever the `1 ‖ 0^n` output is empty or
starts with `false` and `ε n r < 1 / 2`. -/
theorem not_label_indistinguishableWithin_colourBit
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {family : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hfalse : ∀ key : List Bool, key.length = n + 1 →
      (family key (true :: List.replicate n false)).headD false = false)
    (hw : Within n r labelColourBitDist) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun W m => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (m + 1)))
          ((labelCodec m).adapt (W m []))))
        (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa [PRF.advantage] using
      hlt.trans_eq (advantage_labelColourBitDist_eq_half hfalse).symm)

end Refutations

end Cslib.Crypto
