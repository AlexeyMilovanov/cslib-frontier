/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Selection
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Fine
import CslibFrontier.Computability.DecisionTree.Circuit
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Mass production for adaptive and commuting table queries

Fix a Boolean table `F` with `L` address bits. A decision tree describes an adaptive computation:
each query label has an address function of the original input, and each leaf label has an output
function of that input. Batching all distinct addresses and evaluating `F` once via mass production
bounds the nonconstant-gate complexity (`ecomplexityFrom_eval_table_le`,
`ecomplexityFrom_eval_table_le_of_rank`).

Unfolding `q` adaptive oracle steps `oracleStep F A U` (query `F` at `A x`, then apply `U b`)
produces a decision tree of depth `q`, yielding finite bounds for a single block and repeated
blocks (`ecomplexityFrom_oracleStep_iterate_le`, `ecomplexityFrom_oracleStep_iterate_mul_le`).
When the two state updates `U false` and `U true` commute globally, the exponentially many answer
histories collapse to a `(q + 1) × (q + 1)` grid
(`ecomplexityFrom_oracleStep_iterate_le_of_commute`).
Combining these compilers with fine Boolean mass production gives asymptotic bounds with leading
table coefficient `1 / (1 - γ)` (`eventually_mul_ecomplexityFrom_eval_table_le`,
`eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le`,
`eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute`).

All statements concern nonconstant gates in nonuniform circuits with a fixed hard-wired table,
free constants, and unrestricted wiring; they do not bound uniform running time, oracle queries,
or circuit depth.

Adaptive unfolding followed by mass production already appears in
[Ren and Santhanam][RenSanthanam2021], proof of Claim 75, p. 35:41. The oracle-iteration,
commuting-grid, and quantitative fine consequences are original compositions of the library's
mass-production theorem.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.oracleStep`: one Boolean table query followed by the
  selected state update.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le`,
  `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le_of_rank`: finite adaptive
  compilation for decision trees and bounded-rank trees.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le`,
  `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_mul_le`: finite
  bounds for adaptive oracle iteration and repeated blocks.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  quadratic-grid compilation for commuting oracle updates.
* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_eval_table_le`,
  `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le`,
  `eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  exponential-range fine mass-production bounds for adaptive and commuting queries.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

/-! ### Decision-tree adaptive compilation -/

section DecisionTree

variable {n L p : ℕ} {ι β : Type*}

/-- Compile a decision tree whose answers come from a fixed Boolean table. All distinct
query labels are evaluated in one batch; repeated labels share the table answer. The address
and leaf costs are ordinary circuit size, so the conclusion also holds when they contain
constant gates. -/
theorem ecomplexityFrom_eval_table_le [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) :
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F t.allQueries.card +
        (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ) := by
  obtain ⟨batch, decode, hbatch, hdecode, heval⟩ :=
    t.exists_tableFactorization addr out haddr hout
  have hprepare := complexity_append_le (I := interpretation)
    (fun x : BitString n => x ∘ id) batch
  rw [complexity_wiring, zero_add] at hprepare
  have h := ecomplexityFrom_table_le F (fun x => Fin.append x (batch x)) decode
  simp only [Function.comp_def, Fin.append_left, Fin.append_right] at h
  simp only [heval] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact_mod_cast Nat.add_le_add (hprepare.trans hbatch) hdecode

/-- A rank-`r`, depth-`d` tree needs at most `(∑ j ≤ r, choose d j) - 1` batched table
evaluations. In particular the rank, rather than the full depth, controls the branching
overhead for decision lists and other trees of small rank. -/
theorem ecomplexityFrom_eval_table_le_of_rank [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B r d : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B)
    (hr : t.rank ≤ r) (hd : t.depth ≤ d) :
    let leaves := ∑ j ∈ Finset.range (r + 1), d.choose j
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F (leaves - 1) +
        ((leaves - 1) * A + p * (B * leaves + 4 * (leaves - 1)) : ℕ) := by
  dsimp only
  have hl := t.leafCount_le_sum_choose_of_rank_le hr hd
  have hcount := t.leafCount_eq_nodeCount_add_one
  have hn : t.nodeCount ≤ (∑ j ∈ Finset.range (r + 1), d.choose j) - 1 := by omega
  have hc := t.card_allQueries_le_nodeCount.trans hn
  refine (ecomplexityFrom_eval_table_le t F addr out haddr hout).trans
    (add_le_add (massComplexity_mono hc) ?_)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right A hc)
    (Nat.mul_le_mul_left p (Nat.add_le_add (Nat.mul_le_mul_left B hl)
      (Nat.mul_le_mul_left 4 hn)))

end DecisionTree

/-! ### Adaptive oracle iteration -/

section OracleIteration

variable {n L : ℕ}

/-- Read the fixed Boolean table `F` at address `A x`, then apply the update `U` selected by
the returned bit to the current state `x`. -/
@[expose] def oracleStep (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (x : BitString n) : BitString n :=
  U (F (A x)) x

private abbrev BoundedState (n budget : ℕ) :=
  {g : BitString n → BitString n // complexity interpretation g ≤ budget}

/-- Unfold the oracle answers, keeping the ordinary state functions as query and leaf labels. -/
private theorem exists_oracleStep_tree (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) {s : ℕ}
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ∃ t : DecisionTree (BoundedState n (q * s)) (BoundedState n (q * s)),
      t.depth ≤ q ∧ ∀ (F : BooleanFunction L) (x : BitString n),
        (t.eval (fun g => F (A (g.val x)))).val x = (oracleStep F A U)^[q] x := by
  have hid : complexity interpretation (id : BitString n → BitString n) = 0 := by
    simpa only [Function.comp_def, Function.id_def] using
      (complexity_wiring (I := interpretation) (id : Fin n → Fin n))
  induction q with
  | zero =>
    refine ⟨.leaf ⟨id, hid.le.trans (Nat.zero_le _)⟩, by simp, ?_⟩
    intro F x
    rfl
  | succ q ih =>
    obtain ⟨t, ht, heval⟩ := ih
    let lift (b : Bool) (g : BoundedState n (q * s)) : BoundedState n ((q + 1) * s) :=
      ⟨g.val ∘ U b, (complexity_comp_le (U b) g.val).trans
        ((Nat.add_le_add (hU b) g.property).trans_eq (by
          rw [Nat.succ_mul, Nat.add_comm]))⟩
    let identity : BoundedState n ((q + 1) * s) :=
      ⟨id, hid.le.trans (Nat.zero_le _)⟩
    let branch (b : Bool) := (t.mapQueries (lift b)).map (lift b)
    refine ⟨.node identity (branch false) (branch true), ?_, ?_⟩
    · simpa only [branch, DecisionTree.depth_node, DecisionTree.depth_map,
        DecisionTree.depth_mapQueries, max_self] using Nat.add_le_add_right ht 1
    · intro F x
      have hbranch (b : Bool) :
          ((branch b).eval (fun g => F (A (g.val x)))).val x =
            (oracleStep F A U)^[q] (U b x) := by
        simp only [branch, DecisionTree.eval_map, DecisionTree.eval_mapQueries]
        change (t.eval (fun g => F (A (g.val (U b x))))).val (U b x) = _
        exact heval F (U b x)
      change (cond (F (A x))
        ((branch true).eval (fun g => F (A (g.val x))))
        ((branch false).eval (fun g => F (A (g.val x))))).val x =
          (oracleStep F A U)^[q] (U (F (A x)) x)
      cases hanswer : F (A x)
      · simpa only [hanswer, Bool.cond_false] using hbranch false
      · simpa only [hanswer, Bool.cond_true] using hbranch true

/-- Compile `q` adaptive Boolean queries to a fixed table. If address computation costs at most
`a` gates and each answer-dependent state update costs at most `s` gates, all hypothetical
addresses and final states fit the displayed overhead. No decision tree or transcript compiler
is assumed: the proof constructs it from `A` and `U`. -/
theorem ecomplexityFrom_oracleStep_iterate_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ) := by
  classical
  obtain ⟨t, ht, heval⟩ := exists_oracleStep_tree A U hU q
  have haddr : ∀ g ∈ t.allQueries,
      complexity interpretation (A ∘ g.val) ≤ a + q * s := by
    intro g _
    exact (complexity_comp_le g.val A).trans
      ((Nat.add_le_add g.property hA).trans_eq (Nat.add_comm _ _))
  have hout : ∀ (g : BoundedState n (q * s)) (j : Fin n),
      complexity interpretation (single (fun x => g.val x j)) ≤ q * s := by
    intro g j
    have h := complexity_comp_le (I := interpretation) g.val
      (fun y : BitString n => y ∘ (fun _ : Fin 1 => j))
    rw [complexity_wiring, Nat.add_zero] at h
    exact h.trans g.property
  have h := ecomplexityFrom_eval_table_le t F (fun g => A ∘ g.val) (fun g => g.val)
    haddr hout
  have heq : (fun x => (t.eval (fun g => F ((A ∘ g.val) x))).val x) =
      (oracleStep F A U)^[q] := funext (heval F)
  rw [heq] at h
  have hleaves : t.leafCount ≤ 2 ^ q :=
    t.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) ht)
  have hnodes : t.nodeCount ≤ 2 ^ q := by
    have := t.leafCount_eq_nodeCount_add_one
    omega
  have hqueries : t.allQueries.card ≤ 2 ^ q :=
    t.card_allQueries_le_nodeCount.trans hnodes
  refine h.trans (add_le_add (massComplexity_mono hqueries) ?_)
  have hoverhead :
      t.allQueries.card * (a + q * s) + n * (q * s * t.leafCount + 4 * t.nodeCount) ≤
        2 ^ q * (a + q * s + n * (q * s + 4)) := by
    calc
      _ ≤ 2 ^ q * (a + q * s) + n * (q * s * 2 ^ q + 4 * 2 ^ q) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hqueries)
          (Nat.mul_le_mul_left n (Nat.add_le_add
            (Nat.mul_le_mul_left (q * s) hleaves) (Nat.mul_le_mul_left 4 hnodes)))
      _ = _ := by ring
  exact_mod_cast hoverhead

/-- Repeat a block of `q` compiled oracle steps `r` times. This multiplies the block's
nonconstant-gate budget by `r`, and computes exactly `q * r` state transitions. -/
theorem ecomplexityFrom_oracleStep_iterate_mul_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q r : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
      (r : ℕ∞) *
        (massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ)) := by
  obtain ⟨c, hc, hcost⟩ := exists_computesFrom_cost_eq_ecomplexityFrom
    (I := interpretation) (cost := nonconstantCost) (sources := id)
    (Interpretation.IsComplete.exists_computes (oracleStep F A U)^[q])
  have hc' : c.Computes interpretation (oracleStep F A U)^[q] := hc
  rw [Function.iterate_mul]
  calc
    _ ≤ ((c.iterate r).program.cost nonconstantCost : ℕ∞) :=
      ecomplexityFrom_le_of_computesFrom _ (hc'.iterate r)
    _ = (r : ℕ∞) *
        ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id := by
      rw [Circuit.cost_program_iterate, Nat.cast_mul, hcost]
    _ ≤ _ := mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_le F A U hA hU q) _

end OracleIteration

/-! ### Commuting oracle iterations -/

section Commuting

private def oracleGrid {n : ℕ} (U : Bool → BitString n → BitString n) (q : ℕ)
    (x : BitString n) (k : Fin ((q + 1) * (q + 1))) : BitString n :=
  (U false)^[(finProdFinEquiv.symm k).1.val]
    ((U true)^[(finProdFinEquiv.symm k).2.val] x)

private def oracleGridPrepare {n L : ℕ} (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (q : ℕ) (x : BitString n) :
    BitString (((q + 1) * (q + 1)) * n + ((q + 1) * (q + 1)) * L) :=
  Fin.append (BitString.blocksEquiv.symm (oracleGrid U q x))
    (BitString.blocksEquiv.symm (fun k => A (oracleGrid U q x k)))

private theorem complexity_oracleGridPrepare_le {n L a s : ℕ}
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    complexity interpretation (oracleGridPrepare A U q) ≤
      q * (q + 2) * s + ((q + 1) * (q + 1)) * a := by
  obtain ⟨c₀, hc₀, hs₀⟩ := complexity_le_iff.mp (hU false)
  obtain ⟨c₁, hc₁, hs₁⟩ := complexity_le_iff.mp (hU true)
  obtain ⟨ca, hca, hsa⟩ := complexity_le_iff.mp hA
  have he₀ : c₀.eval interpretation = U false := funext hc₀
  have he₁ : c₁.eval interpretation = U true := funext hc₁
  have hea : ca.eval interpretation = A := funext hca
  let gridWires : Set (BooleanFunction n) :=
    ⋃ i : Fin (q + 1), ⋃ j : Fin (q + 1),
      Set.range fun bit x => (U false)^[i.val] ((U true)^[j.val] x) bit
  have hgridBase : Synthesis interpretation (inputs n) gridWires
      (q * c₁.size + (q + 1) * (q * c₀.size)) := by
    simpa only [gridWires, he₀, he₁, id_eq] using
      Synthesis.orbitGrid (I := interpretation) (s := inputs n) c₀ c₁ id
        (fun bit => ⟨bit, rfl⟩) q q
  have hgridCost : q * c₁.size + (q + 1) * (q * c₀.size) ≤ q * (q + 2) * s := by
    calc
      _ ≤ q * s + (q + 1) * (q * s) := Nat.add_le_add
        (Nat.mul_le_mul_left q hs₁)
        (Nat.mul_le_mul_left (q + 1) (Nat.mul_le_mul_left q hs₀))
      _ = _ := by ring
  have hgrid : Synthesis interpretation (inputs n) gridWires (q * (q + 2) * s) :=
    hgridBase.mono Set.Subset.rfl Set.Subset.rfl hgridCost
  have hgridMem (k : Fin ((q + 1) * (q + 1))) (bit : Fin n) :
      (fun x => oracleGrid U q x k bit) ∈ gridWires := by
    refine Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).1, ?_⟩
    exact Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).2, bit, rfl⟩
  let addressWires := fun k : Fin ((q + 1) * (q + 1)) =>
    Set.range fun bit x => A (oracleGrid U q x k) bit
  have haddress : Synthesis interpretation (inputs n ∪ gridWires)
      (⋃ k, addressWires k) (((q + 1) * (q + 1)) * a) := by
    have hrow (k : Fin ((q + 1) * (q + 1))) :
        Synthesis interpretation (inputs n ∪ gridWires) (addressWires k) a := by
      have h : Synthesis interpretation (inputs n ∪ gridWires) (addressWires k) ca.size := by
        simpa only [hea] using
          Synthesis.circuit (I := interpretation) (s := inputs n ∪ gridWires) ca
            (fun bit x => oracleGrid U q x k bit) (fun bit => Or.inr (hgridMem k bit))
      exact h.mono Set.Subset.rfl Set.Subset.rfl hsa
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      Synthesis.iUnion addressWires (fun _ => a) hrow
  have houtputs :
      Set.range (fun bit x => oracleGridPrepare A U q x bit) ⊆
        gridWires ∪ ⋃ k, addressWires k := by
    rintro _ ⟨bit, rfl⟩
    refine Fin.addCases (fun p => ?_) (fun p => ?_) bit
    · simp only [oracleGridPrepare, Fin.append_left, BitString.blocksEquiv_symm_apply]
      exact Or.inl (hgridMem (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    · simp only [oracleGridPrepare, Fin.append_right, BitString.blocksEquiv_symm_apply]
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, rfl⟩)
  exact complexity_le_iff.mpr
    ((hgrid.comp haddress).mono Set.Subset.rfl houtputs le_rfl).exists_circuit_outputs

private def gridWalkCount (Y : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      let j := gridWalkCount Y t
      if Y (t - j) j then j + 1 else j

private theorem gridWalkCount_le (Y : ℕ → ℕ → Bool) (t : ℕ) :
    gridWalkCount Y t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    dsimp only [gridWalkCount]
    split <;> omega

private def gridFlags (Y : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => decide (j = 0)
  | t + 1, j =>
      (gridFlags Y t j && !(Y (t - j) j)) ||
        if j = 0 then false
        else gridFlags Y t (j - 1) && Y (t - (j - 1)) (j - 1)

private theorem gridFlags_eq (Y : ℕ → ℕ → Bool) (t j : ℕ) :
    gridFlags Y t j = decide (j = gridWalkCount Y t) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [gridFlags, ih, gridWalkCount]
    by_cases ha : Y (t - gridWalkCount Y t) (gridWalkCount Y t) = false
    · by_cases hj : j = gridWalkCount Y t
      · subst j
        by_cases hz : gridWalkCount Y t = 0
        · simp_all
        · have hp : gridWalkCount Y t - 1 ≠ gridWalkCount Y t := by omega
          simp_all
      · by_cases hz : j = 0
        · simp_all
        · by_cases hp : j - 1 = gridWalkCount Y t
          · simp_all
          · simp_all
    · have hb : Y (t - gridWalkCount Y t) (gridWalkCount Y t) = true :=
        Bool.eq_true_of_not_eq_false ha
      by_cases hj : j = gridWalkCount Y t
      · subst j
        have hn : gridWalkCount Y t ≠ gridWalkCount Y t + 1 := by omega
        by_cases hz : gridWalkCount Y t = 0
        · simp_all
        · have hp : gridWalkCount Y t - 1 ≠ gridWalkCount Y t := by omega
          simp_all
      · by_cases hz : j = 0
        · simp_all
        · by_cases hp : j - 1 = gridWalkCount Y t
          · have hs : j = gridWalkCount Y t + 1 := by omega
            simp_all
          · have hs : j ≠ gridWalkCount Y t + 1 := by omega
            simp_all

private def gridAnswer (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (i j : ℕ) : Bool :=
  if hi : i < q + 1 then
    if hj : j < q + 1 then
      y (Fin.natAdd ((q + 1) * (q + 1) * n)
        (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)))
    else false
  else false

private def gridRecord (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (j : Fin (q + 1)) : BitString n :=
  fun bit => y (Fin.castAdd ((q + 1) * (q + 1))
    (finProdFinEquiv
      (finProdFinEquiv
        (⟨q - j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, j), bit)))

private def gridRoute (q n : ℕ) :
    BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)) → BitString n :=
  fun y => Iteration.chooseRecord
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1)

private theorem gridRoute_spec (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1))) :
    gridRoute q n y = gridRecord q n y
      ⟨gridWalkCount (gridAnswer q n y) q,
        Nat.lt_succ_of_le (gridWalkCount_le _ _)⟩ := by
  let k : Fin (q + 1) :=
    ⟨gridWalkCount (gridAnswer q n y) q, Nat.lt_succ_of_le (gridWalkCount_le _ _)⟩
  obtain ⟨j, _, hj, he⟩ := Iteration.chooseRecord_spec
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1)
    ⟨k, k.isLt, by simp [gridFlags_eq, k]⟩
  have hjk : j = k := Fin.ext (of_decide_eq_true (by simpa only [gridFlags_eq] using hj))
  simpa only [gridRoute, hjk, k] using he

private theorem synthesis_gridFlags {m : ℕ} (q : ℕ)
    (Y : BitString m → ℕ → ℕ → Bool) (s : Set (BooleanFunction m))
    (hY : ∀ i ≤ q, ∀ j ≤ q, (fun x => Y x i j) ∈ s)
    (hconst : ∀ b : Bool, (fun _ : BitString m => b) ∈ s) :
    Synthesis interpretation s
      (Set.range fun j : Fin (q + 1) => fun x => gridFlags (Y x) q j.val)
      (4 * q * (q + 1)) := by
  let stages := fun t => Set.range fun j : Fin (q + 1) =>
    fun x => gridFlags (Y x) t j.val
  have hzero : stages 0 ⊆ s := by
    rintro _ ⟨j, rfl⟩
    exact hconst (decide (j.val = 0))
  have hstep (t : ℕ) (ht : t < q) :
      Synthesis interpretation (s ∪ Synthesis.stages stages t) (stages (t + 1))
        ((q + 1) * 4) := by
    let src := s ∪ Synthesis.stages stages t
    have hav (j : Fin (q + 1)) : (fun x => gridFlags (Y x) t j.val) ∈ src :=
      Or.inr (Synthesis.subset_stages stages le_rfl ⟨j, rfl⟩)
    have hanswer (i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) :
        (fun x => Y x i j) ∈ src := Or.inl (hY i hi j hj)
    have hbit (j : Fin (q + 1)) :
        Synthesis interpretation src {fun x => gridFlags (Y x) (t + 1) j.val} 4 := by
      have hleft : Synthesis interpretation src
          {fun x => gridFlags (Y x) t j.val && !(Y x (t - j.val) j.val)} 2 := by
        simpa only [Nat.zero_add] using
          (Synthesis.of_mem (hav j)).and
            (Synthesis.of_mem (hanswer (t - j.val) j.val (by omega) (by omega))).not
      have hright : Synthesis interpretation src
          {fun x => if j.val = 0 then false
            else gridFlags (Y x) t (j.val - 1) && Y x (t - (j.val - 1)) (j.val - 1)} 1 := by
        by_cases hj : j.val = 0
        · simpa only [hj, ite_true] using
            (Synthesis.of_mem (show (fun _ : BitString m => false) ∈ src from
              Or.inl (hconst false))).mono Set.Subset.rfl Set.Subset.rfl (by decide : 0 ≤ 1)
        · let prev : Fin (q + 1) := ⟨j.val - 1, by omega⟩
          simpa only [hj, ite_false, prev, Nat.zero_add] using
            (Synthesis.of_mem (hav prev)).and
              (Synthesis.of_mem (hanswer (t - (j.val - 1)) (j.val - 1)
                (by omega) (by omega)))
      simpa only [gridFlags] using hleft.or hright
    simpa only [stages, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul] using
      Synthesis.family (I := interpretation) (s := src)
        (fun j : Fin (q + 1) => fun x => gridFlags (Y x) (t + 1) j.val)
        (fun _ => 4) hbit
  have h := (Synthesis.steps stages ((q + 1) * 4) q hzero hstep).mono
    Set.Subset.rfl (Synthesis.subset_stages stages le_rfl) le_rfl
  convert h using 1
  ring

private theorem complexity_gridRoute_le (q n : ℕ) :
    complexity interpretation (gridRoute q n) ≤
      2 + 4 * q * (q + 1) + 4 * n * (q + 1) := by
  let N := (q + 1) * (q + 1) * n + (q + 1) * (q + 1)
  let constants : Set (BooleanFunction N) := {fun _ => false, fun _ => true}
  let src := inputs N ∪ constants
  have hconst : Synthesis interpretation (inputs N) constants 2 := by
    simpa [constants] using
      (Synthesis.const (s := inputs N) true).union (Synthesis.const false)
  have hc (b : Bool) : (fun _ : BitString N => b) ∈ src := by
    cases b <;> simp [src, constants]
  have hY (i : ℕ) (hi : i ≤ q) (j : ℕ) (hj : j ≤ q) :
      (fun x => gridAnswer q n x i j) ∈ src := by
    simp only [gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
      dite_eq_left (Nat.lt_succ_of_le hj)]
    exact Or.inl ⟨_, rfl⟩
  have hflags := synthesis_gridFlags q (gridAnswer q n) src hY hc
  let flags := fun x j => gridFlags (gridAnswer q n x) q (j : Fin (q + 1)).val
  let ready := src ∪ Set.range fun j : Fin (q + 1) => fun x => flags x j
  have hselect := Iteration.synthesis_chooseRecord ready flags (gridRecord q n)
    (fun _ _ => false)
    (fun j => Or.inr ⟨j, rfl⟩)
    (fun j bit => Or.inl (Or.inl ⟨_, rfl⟩))
    (fun _ => Or.inl (hc false))
  obtain ⟨c, hcomp, hsize⟩ := (hconst.trans (hflags.trans hselect)).exists_circuit_outputs
  have hcomp' : c.Computes interpretation (gridRoute q n) := hcomp
  refine (complexity_le_of_computes c hcomp').trans (hsize.trans_eq ?_)
  ring

private theorem gridWalk_oracleStep {n L : ℕ} (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true)) (q : ℕ) (x : BitString n)
    (Y : ℕ → ℕ → Bool)
    (hY : ∀ i ≤ q, ∀ j ≤ q, Y i j = F (A ((U false)^[i] ((U true)^[j] x)))) :
    (U false)^[q - gridWalkCount Y q] ((U true)^[gridWalkCount Y q] x) =
      (oracleStep F A U)^[q] x := by
  have h (t : ℕ) : t ≤ q →
      (U false)^[t - gridWalkCount Y t] ((U true)^[gridWalkCount Y t] x) =
        (oracleStep F A U)^[t] x := by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hc := gridWalkCount_le Y t
      have ih' := ih (by omega)
      have ha : Y (t - gridWalkCount Y t) (gridWalkCount Y t) =
          F (A ((oracleStep F A U)^[t] x)) := by
        rw [hY (t - gridWalkCount Y t) (by omega) (gridWalkCount Y t) (by omega), ih']
      cases hb : Y (t - gridWalkCount Y t) (gridWalkCount Y t) with
      | false =>
        have hfalse : F (A ((oracleStep F A U)^[t] x)) = false := ha.symm.trans hb
        simp only [gridWalkCount, hb, Bool.false_eq_true, ite_false]
        calc
          _ = U false ((U false)^[t - gridWalkCount Y t]
              ((U true)^[gridWalkCount Y t] x)) := by
            rw [show t + 1 - gridWalkCount Y t = (t - gridWalkCount Y t) + 1 by omega,
              Function.iterate_succ_apply']
          _ = U false ((oracleStep F A U)^[t] x) := congrArg (U false) ih'
          _ = (oracleStep F A U)^[t + 1] x := by
            rw [Function.iterate_succ_apply', oracleStep, hfalse]
      | true =>
        have htrue : F (A ((oracleStep F A U)^[t] x)) = true := ha.symm.trans hb
        simp only [gridWalkCount, hb, ite_true, Nat.add_sub_add_right]
        calc
          _ = (U false)^[t - gridWalkCount Y t]
              (U true ((U true)^[gridWalkCount Y t] x)) := by
            rw [Function.iterate_succ_apply']
          _ = U true ((U false)^[t - gridWalkCount Y t]
              ((U true)^[gridWalkCount Y t] x)) :=
            (hcomm.iterate_left (t - gridWalkCount Y t)) _
          _ = U true ((oracleStep F A U)^[t] x) := congrArg (U true) ih'
          _ = (oracleStep F A U)^[t + 1] x := by
            rw [Function.iterate_succ_apply', oracleStep, htrue]
  exact h q le_rfl

private theorem gridRoute_oracleStep {n L : ℕ} (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true)) (q : ℕ) (x : BitString n)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (hstates : ∀ (i j : Fin (q + 1)) (bit : Fin n),
      y (Fin.castAdd ((q + 1) * (q + 1))
        (finProdFinEquiv (finProdFinEquiv (i, j), bit))) =
          ((U false)^[i.val] ((U true)^[j.val] x)) bit)
    (hanswers : ∀ i j : Fin (q + 1),
      y (Fin.natAdd ((q + 1) * (q + 1) * n) (finProdFinEquiv (i, j))) =
        F (A ((U false)^[i.val] ((U true)^[j.val] x)))) :
    gridRoute q n y = (oracleStep F A U)^[q] x := by
  rw [gridRoute_spec]
  calc
    _ = (U false)^[q - gridWalkCount (gridAnswer q n y) q]
        ((U true)^[gridWalkCount (gridAnswer q n y) q] x) := by
      funext bit
      exact hstates _ _ bit
    _ = _ := gridWalk_oracleStep F A U hcomm q x (gridAnswer q n y) fun i hi j hj => by
      simp only [gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
        dite_eq_left (Nat.lt_succ_of_le hj)]
      exact hanswers _ _


/-- Compile `q` actual adaptive queries using a quadratic batch when the two state updates
commute on every state. The proof shares all ordinary state prefixes, evaluates one batch of
fixed-table queries, and routes to the actual final state. The address and update budgets count
all gates; the conclusion charges only nonconstant gates. -/
theorem ecomplexityFrom_oracleStep_iterate_le_of_commute {n L a s : ℕ}
    (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true))
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F ((q + 1) * (q + 1)) +
        (q * (q + 2) * s + (q + 1) * (q + 1) * a +
          (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ) := by
  have heval (x : BitString n) :
      gridRoute q n (Fin.append
        (oracleGridPrepare A U q x ∘ Fin.castAdd ((q + 1) * (q + 1) * L))
        (directProduct F ((q + 1) * (q + 1))
          (oracleGridPrepare A U q x ∘ Fin.natAdd ((q + 1) * (q + 1) * n)))) =
        (oracleStep F A U)^[q] x := by
    apply gridRoute_oracleStep F A U hcomm q x
    · intro i j bit
      simp only [oracleGridPrepare, Function.comp_def, Fin.append_left,
        BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, oracleGrid]
    · intro i j
      simp only [Fin.append_right, directProduct]
      congr 1
      funext bit
      simp only [BitString.block_apply, Function.comp_def, oracleGridPrepare,
        Fin.append_right, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, oracleGrid]
  have h := ecomplexityFrom_table_le F (oracleGridPrepare A U q) (gridRoute q n)
  simp only [heval] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact_mod_cast Nat.add_le_add (complexity_oracleGridPrepare_le A U hA hU q)
    (complexity_gridRoute_le q n)

end Commuting

/-! ### Fine mass-production consequences -/

section Fine

open Filter

/-- The exponential-range mass-production bound with every term of the adaptive tree's
ordinary overhead retained. The cutoff is uniform in the tree, the table, both external
dimensions, and the ordinary circuit budgets. -/
theorem eventually_mul_ecomplexityFrom_eval_table_le {ι β : Type*} [DecidableEq ι]
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n p : ℕ) (t : DecisionTree ι β) (F : BooleanFunction L)
      (addr : ι → BitString n → BitString L) (out : β → BitString n → BitString p)
      (A B : ℕ),
      (∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A) →
      (∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) →
      t.allQueries.card ≤ 2 ^ (num * L / den + 1) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost
            (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount)) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n p t F addr out A B haddr hout hk
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        (massComplexity F t.allQueries.card +
          (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ)) :=
      mul_le_mul_right (ecomplexityFrom_eval_table_le t F addr out haddr hout) _
    _ ≤ _ := by
      simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
        add_le_add (hL F t.allQueries.card hk)
          (le_refl (((P * (den - num) * L : ℕ) : ℕ∞) *
            (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ)))

/-- Compile `r` blocks of `q` adaptive state transitions. The table contribution has
leading coefficient `den / (den - num)` per block; all ordinary computation appears
explicitly in the second summand. The cutoff is independent of the number of blocks. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q r a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q ≤ num * L / den →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
        (r * ((P + 1) * den * 2 ^ L +
          P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4)))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n q r a s F A U hA hU hq
  have hk : 2 ^ q ≤ 2 ^ (num * L / den + 1) :=
    Nat.pow_le_pow_right (by decide) (hq.trans (Nat.le_add_right _ _))
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        ((r : ℕ∞) * (massComplexity F (2 ^ q) +
          (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ))) :=
      mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_mul_le F A U hA hU q r) _
    _ = (r : ℕ∞) *
        (((P * (den - num) * L : ℕ) : ℕ∞) * massComplexity F (2 ^ q) +
          (P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4))) : ℕ)) := by
      simp only [mul_add, Nat.cast_mul, Nat.cast_add]
      ac_rfl
    _ ≤ _ := by
      have h := add_le_add (hL F (2 ^ q) hk)
        (le_refl (((P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4))) : ℕ) : ℕ∞)))
      simpa only [Nat.cast_mul, Nat.cast_add] using mul_le_mul_right h (r : ℕ∞)


/-- Compile exponentially many actual oracle steps when the two updates commute globally.
The leading table coefficient is `den / (den - num)` and the entire ordinary overhead is
retained. The parameter `P` makes the coefficient arbitrarily close to that value. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      Function.Commute (U false) (U true) →
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q < 2 ^ (num * L / (2 * den)) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (q * (q + 2) * s + (q + 1) * (q + 1) * a +
            (2 + 4 * q * (q + 1) + 4 * n * (q + 1))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n q a s F A U hcomm hA hU hq
  have hden : 0 < den := by omega
  have hexp : 2 * (num * L / (2 * den)) ≤ num * L / den := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    have h := Nat.div_mul_le_self (num * L) (2 * den)
    nlinarith
  have hk : (q + 1) * (q + 1) ≤ 2 ^ (num * L / den + 1) := by
    calc
      _ ≤ 2 ^ (num * L / (2 * den)) * 2 ^ (num * L / (2 * den)) :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hq) (Nat.succ_le_of_lt hq)
      _ = 2 ^ (2 * (num * L / (2 * den))) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        (massComplexity F ((q + 1) * (q + 1)) +
          (q * (q + 2) * s + (q + 1) * (q + 1) * a +
            (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ)) :=
      mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_le_of_commute
        F A U hcomm hA hU q) _
    _ ≤ _ := by
      simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
        add_le_add (hL F ((q + 1) * (q + 1)) hk)
          (le_refl (((P * (den - num) * L : ℕ) : ℕ∞) *
            (q * (q + 2) * s + (q + 1) * (q + 1) * a +
              (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ)))

end Fine

end Cslib.Circuits.Boolean.MassProduction
