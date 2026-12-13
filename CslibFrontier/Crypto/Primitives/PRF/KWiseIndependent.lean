/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Probability.PMF.Expect

/-!
# Adaptive queries to a k-wise independent function

Condition on the values at the points already seen. A repeated query reveals no new
value, and each fresh query consumes one unit of independence. Fixing private coins
then gives zero distinguishing advantage for a randomized adversary.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Finset

private theorem dens_filter_restrict_insert_sum {ι X Y : Type} [Fintype ι]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] (h : ι → X → Y) (T : Finset X) (q : X)
    (hq : q ∉ T) (g : T → Y)
    (f : ι → Bool) :
    Finset.dens (Finset.univ.filter fun i : ι => T.restrict (h i) = g ∧ f i = true) =
      ∑ y : Y, Finset.dens (Finset.univ.filter fun i : ι =>
        (insert q T).restrict (h i) =
          (fun x : ↥(insert q T) => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y) ∧
          f i = true) := by
  classical
  let gExt : Y → ↥(insert q T) → Y := fun y x =>
    if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y
  have hiff : ∀ i y, ((insert q T).restrict (h i) = gExt y) ↔
      (T.restrict (h i) = g ∧ h i q = y) := by
    intro i y
    constructor
    · intro heq
      refine ⟨funext fun ⟨x, hx⟩ => ?_, ?_⟩
      · have hx' := congrFun heq ⟨x, Finset.mem_insert_of_mem hx⟩
        simpa [Finset.restrict, gExt, hx] using hx'
      · have hq' := congrFun heq ⟨q, Finset.mem_insert_self q T⟩
        simpa [Finset.restrict, gExt, hq] using hq'
    · rintro ⟨hT, hqval⟩
      funext ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simpa [Finset.restrict, gExt, hq] using hqval
      · simpa [Finset.restrict, gExt, hxT] using congrFun hT ⟨x, hxT⟩
  have hbi : (Finset.univ.filter fun i : ι => T.restrict (h i) = g ∧ f i = true) =
      Finset.univ.biUnion fun y : Y => Finset.univ.filter fun i : ι =>
        (insert q T).restrict (h i) = gExt y ∧ f i = true := by
    ext i
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, hiff]
    exact ⟨fun ⟨hT, hf⟩ => ⟨h i q, ⟨hT, rfl⟩, hf⟩, fun ⟨_, ⟨hT, _⟩, hf⟩ => ⟨hT, hf⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Y) fun y =>
      Finset.univ.filter fun i : ι => (insert q T).restrict (h i) = gExt y ∧ f i = true := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (hiff i y₁).mp (mem_filter.mp hi₁).2.1
    have h2 := (hiff i y₂).mp (mem_filter.mp hi₂).2.1
    exact hne (h1.2.symm.trans h2.2)
  rw [Finset.dens, hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  rfl

private theorem query_on_restriction {ι D R : Type} [Fintype ι] [DecidableEq R]
    (f : ι → D → R)
    (T : Finset D) (g : T → R) {q : D} (hq : q ∈ T) (y : R) (hy : g ⟨q, hq⟩ = y)
    (cont : R → OracleComp (fun _ : D => R) Bool) :
    dens {i | T.restrict (f i) = g ∧
      OracleComp.evalPure (f i) (OracleComp.query q >>= cont) = true} =
    dens {i | T.restrict (f i) = g ∧ OracleComp.evalPure (f i) (cont y) = true} := by
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, OracleComp.evalPure_bind, OracleComp.evalPure_query]
  refine and_congr_right fun hi => ?_
  rw [show f i q = y from (congrFun hi ⟨q, hq⟩).trans hy]

private theorem oracleComp_evalPure_dens_eq_of_isKWiseIndependentHash
    {Key D R : Type} [Fintype Key] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    [Nonempty R] {k Q : ℕ} {h : Key → D → R} (hh : IsKWiseIndependentHash k h)
    {prog : OracleComp (fun _ : D => R) Bool} (hQ : prog.IsQueryBounded Q)
    (T : Finset D) (hk : #T + Q ≤ k) (g : T → R) :
    Finset.dens (Finset.univ.filter fun key : Key =>
        T.restrict (h key) = g ∧ OracleComp.evalPure (h key) prog = true) =
      Finset.dens (Finset.univ.filter fun f : D → R =>
        T.restrict f = g ∧ OracleComp.evalPure f prog = true) := by
  have := hh.nonempty
  induction hQ generalizing T g with
  | pure a n =>
    by_cases ha : a = true
    · subst ha
      simpa only [OracleComp.evalPure_pure, and_true, id_eq] using
        (hh.dens_filter_restrict_eq (by omega) g).trans
          ((isKWiseIndependentHash_id (X := D) (Y := R) k).dens_filter_restrict_eq
            (by omega) g).symm
    · simp [ha, OracleComp.evalPure_pure]
  | liftBind q cont n _ ih =>
    by_cases hq : q ∈ T
    · erw [query_on_restriction h T g hq _ rfl cont,
        query_on_restriction (fun f : D → R => f) T g hq _ rfl cont]
      exact ih (g ⟨q, hq⟩) T (by omega) g
    · erw [dens_filter_restrict_insert_sum h T q hq g
          (fun i => OracleComp.evalPure (h i) (OracleComp.query q >>= cont)),
        dens_filter_restrict_insert_sum (fun f : D → R => f) T q hq g
          (fun f => OracleComp.evalPure f (OracleComp.query q >>= cont))]
      refine sum_congr rfl fun y _ => ?_
      let g' : ↥(insert q T) → R := fun x => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y
      have hy : g' ⟨q, mem_insert_self q T⟩ = y := by simp [g', hq]
      erw [query_on_restriction h _ g' _ y hy cont,
        query_on_restriction (fun f : D → R => f) _ g' _ y hy cont]
      have hk' : #(insert q T) + n ≤ k := by
        rw [card_insert_of_notMem hq]
        omega
      exact ih y (insert q T) hk' g'

private theorem bind_interpret_pure_apply_true {ι D R : Type} [Fintype ι] [Nonempty ι]
    [DecidableEq R]
    (fn : ι → D → R) (prog : OracleComp (fun _ : D => R) Bool) :
    (((PMF.uniformOfFintype ι).bind fun i => OracleComp.interpret
        (fun q => PMF.pure (fn i q)) prog) true).toReal =
      (Finset.dens (Finset.univ.filter fun i : ι =>
        (∅ : Finset D).restrict (fn i) = (fun x => (notMem_empty _ x.property).elim) ∧
          OracleComp.evalPure (fn i) prog = true) : ℝ) := by
  have hid : ∀ i : ι, OracleComp.interpret (fun q => PMF.pure (fn i q)) prog =
      PMF.pure (OracleComp.evalPure (fn i) prog) := fun i => by
    simpa using OracleComp.interpret_pure_eq_evalPure (m := PMF) (fn i) prog
  simp_rw [hid]
  change ((PMF.uniformOfFintype ι).map (fun i => OracleComp.evalPure (fn i) prog) true).toReal = _
  rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true]
  congr 2

/-- Every adaptive `Q`-query PRF adversary (`Q ≤ k`) has `0` distinguishing advantage between a
`k`-wise independent hash family and a truly random function. -/
theorem prfAdvantage_eq_zero_of_isKWiseIndependentHash
    {Key D R : Type} [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Nonempty R] {k Q : ℕ} {h : Key → D → R}
    (hh : IsKWiseIndependentHash k h) {A : PRF.Adversary D R}
    (hQ : A.IsQueryBounded Q) (hQk : Q ≤ k) :
    PRF.advantage h A = 0 := by
  rw [PRF.advantage, PRF.eval_realExperiment, PRF.eval_idealExperiment,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype Key) h A,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (D → R)) (fun f => f) A]
  have hzero : (Game.advantage
      ((ProbOracleComp.coinLaw A).bind fun ω => (PMF.uniformOfFintype Key).bind fun key =>
        OracleComp.interpret (fun q => PMF.pure (h key q)) (ProbOracleComp.fixCoins A ω))
      ((ProbOracleComp.coinLaw A).bind fun ω => (PMF.uniformOfFintype (D → R)).bind fun f =>
        OracleComp.interpret (fun q => PMF.pure (f q)) (ProbOracleComp.fixCoins A ω)) : ℝ) ≤ 0 := by
    refine Game.advantage_bind_le _ _ _ fun ω => ?_
    have hd := oracleComp_evalPure_dens_eq_of_isKWiseIndependentHash hh
      (ProbOracleComp.isQueryBounded_fixCoins hQ ω) ∅ (by simpa using hQk)
      (fun x => (notMem_empty _ x.property).elim)
    rw [Game.coe_advantage]
    change |((_ : PMF Bool) true).toReal - ((_ : PMF Bool) true).toReal| ≤ 0
    rw [bind_interpret_pure_apply_true h (ProbOracleComp.fixCoins A ω),
      bind_interpret_pure_apply_true (fun f : D → R => f) (ProbOracleComp.fixCoins A ω)]
    convert (show |(0 : ℝ)| ≤ 0 by simp) using 2
    rw [sub_eq_zero]
    exact_mod_cast hd
  exact NNReal.coe_eq_zero.mp (le_antisymm hzero (NNReal.coe_nonneg _))

end Cslib.Crypto.PRF
