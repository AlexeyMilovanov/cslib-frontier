/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck.PathSampler
public import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck.BasisProof
import CslibFrontier.Probability.PMF.Support

/-!
# Randomized checking of additive Reed–Solomon proof trees

The verifier selects a row or column with equal probability at each recursive
step and then chooses its label uniformly. It checks the word at the selected
leaf, following Definition 6.7 of [BenSassonSudan2008]. Honest proof trees
give perfect completeness. For arbitrary trees, rejection probability bounds
the input's distance to the code with a factor exponential in the recursion depth.
The field-valued traversal that carries the ordered basis along each branch uses
the same terminal test and admits the same distance bound for arbitrary field
values at its proof-cell addresses. These addresses form a finite family of off-graph
tables indexed by valid branch paths, with size at most `8 * 2 ^ k * 13 ^ Nat.clog 2 (k - 5)`
at rank `k`. A structured proof supplies just these cells. The structured
check has perfect completeness and the same distance bound, and every extension
of its proof replies gives the same verdict distribution. The decision law also
supplies soundness for encoded execution. The verifier and its resource bounds
are tracked in #10719.
-/

public section

namespace Cslib.PCP

open Code Module

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

namespace AdditiveReedSolomonProofTree

open scoped ENNReal

/-- The randomized check's Boolean outcome for a given word and proof. -/
@[expose] noncomputable def randomCheck {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) : PMF Bool :=
  open Classical in (AdditiveReedSolomonPath.sample bases L).map
    (fun path => decide (tree.AcceptsPath path word))

/-- At a leaf the randomized test deterministically checks Reed–Solomon membership. -/
theorem randomCheck_leaf {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (hsmall : finrank (ZMod 2) L ≤ 6) (word : L → F) :
    (leaf (bases := bases) hsmall).randomCheck word =
      PMF.pure (open Classical in decide (word ∈ reedSolomon Subtype.val (Nat.card L / 8))) := by
  classical
  unfold randomCheck AdditiveReedSolomonPath.sample
  rw [AdditiveReedSolomonPath.sampler, dite_eq_left hsmall, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- At an internal node the check chooses a row or column fairly, then a label uniformly,
and checks the corresponding slice of the combined table. -/
theorem randomCheck_node {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (hlarge : 7 ≤ finrank (ZMod 2) L) (word : L → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ∀ (values : split.proofAddresses L → F)
      (rows : (label : split.rowLabels) → AdditiveReedSolomonProofTree bases (split.rowSpace label))
      (columns : split.columnLabels → AdditiveReedSolomonProofTree bases split.columnSpace),
      (node hlarge values rows columns).randomCheck word =
        (Probability.PMF.uniformOfFintype Bool).bind fun row =>
          if row then
            (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
              (rows label).randomCheck (fun x => split.combinedTable word values x
                (split.vertical.eval label))
          else
            (Probability.PMF.uniformOfFintype split.columnLabels).bind fun x =>
              (columns x).randomCheck (fun y => split.combinedTable word values x y) := by
  classical
  intro split values rows columns
  unfold randomCheck
  rw [AdditiveReedSolomonPath.sample_of_large bases L hlarge, PMF.map_bind]
  congr 1
  funext row
  cases row <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, PMF.map_bind, PMF.map_comp] <;>
    rfl

end AdditiveReedSolomonProofTree

namespace ReedSolomonSplit

open scoped ENNReal

private theorem sum_slice_errors_le_uniform_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (errors : ι → ℕ) (probability : ι → ℝ≥0∞) (size : ℕ) (scale : ℝ≥0∞)
    (h : ∀ i, (errors i : ℝ≥0∞) ≤ (size : ℝ≥0∞) * scale * probability i) :
    (∑ i, (errors i : ℝ≥0∞)) ≤ (Fintype.card ι * size : ℕ) * scale *
      (∑ i, (Fintype.card ι : ℝ≥0∞)⁻¹ * probability i) := by
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
  calc
    _ = ((size : ℝ≥0∞) * scale *
        ((Fintype.card ι : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹)) * (∑ i, probability i) := by
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
    _ = _ := by ac_rfl

/-- Per-slice distance bounds imply a graph distance bound at 880 times the supplied scale
times the mean of the two branches. The basis is the one at the current node. -/
theorem exists_reedSolomon_graph_of_slice_bounds
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    (f : F → F → F) (scale : ℝ≥0∞) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ∀ (rowProb : split.rowLabels → ℝ≥0∞) (colProb : split.columnLabels → ℝ≥0∞),
      (∀ label : split.rowLabels,
        ∃ r ∈ reedSolomon Subtype.val (Nat.card (split.rowSpace label) / 8),
          (Nat.card {x : split.rowSpace label | f x (split.vertical.eval label) ≠ r x} : ℝ≥0∞) ≤
            (Nat.card (split.rowSpace label) : ℝ≥0∞) * scale * rowProb label) →
      (∀ x : split.columnLabels, ∃ c ∈ reedSolomon Subtype.val (Nat.card split.columnSpace / 8),
        (Nat.card {y : split.columnSpace | f x y ≠ c y} : ℝ≥0∞) ≤
          (Nat.card split.columnSpace : ℝ≥0∞) * scale * colProb x) →
      ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
        (Nat.card {z : L | f z (split.vertical.eval z) ≠ w z} : ℝ≥0∞) ≤
          (Nat.card L : ℝ≥0∞) * (880 * scale) *
            ((2 : ℝ≥0∞)⁻¹ * (∑ x, (Fintype.card split.columnLabels : ℝ≥0∞)⁻¹ * colProb x) +
              (2 : ℝ≥0∞)⁻¹ * (∑ l, (Fintype.card split.rowLabels : ℝ≥0∞)⁻¹ * rowProb l)) := by
  classical
  intro split rowProb colProb hrow hcol
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  let := Fintype.ofFinite split.columnLabels
  obtain ⟨hinj, htable, hcolLabels, hrowSize, hcolSize⟩ :=
    reedSolomonSplitOfBasis_injOn_and_card b hk
  change ∀ l : F, Nat.card (split.rowSpace l) = 2 ^ (k / 2 + 3) at hrowSize
  have hcard : Nat.card L = 2 ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      finrank_eq_card_basis b, Fintype.card_fin]
  have hrowTotal : Fintype.card split.rowLabels * 2 ^ (k / 2 + 3) = 8 * Nat.card L := by
    change Nat.card split.tableAddresses = 8 * Nat.card L at htable
    rw [← Nat.card_congr (split.sigmaRowsEquivTableAddresses hinj), Nat.card_sigma] at htable
    simpa only [hrowSize, Finset.sum_const, smul_eq_mul, Finset.card_univ] using htable
  have hcolTotal : Fintype.card split.columnLabels * 2 ^ (k - k / 2) = 4 * Nat.card L := by
    change Nat.card split.columnLabels = _ at hcolLabels
    rw [← Nat.card_eq_fintype_card, hcolLabels, hcard, mul_assoc, ← pow_add,
      show k / 2 + (k - k / 2) = k by omega]
  choose r hr her using hrow
  choose c hc hec using hcol
  choose p hp hep using fun l => mem_reedSolomon.mp (hr l)
  choose q hq heq using fun x => mem_reedSolomon.mp (hc x)
  obtain ⟨w, hw, hgraph⟩ :=
    exists_reedSolomon_graph_of_row_column_fits b hk f p q hp hq
  have hrows' := sum_slice_errors_le_uniform_mean
    (fun l : split.rowLabels =>
      Nat.card {x : split.rowSpace l | f x (split.vertical.eval l) ≠ r l x})
    rowProb (2 ^ (k / 2 + 3)) scale (fun l => hrowSize l ▸ her l)
  have hcols' := sum_slice_errors_le_uniform_mean
    (fun x : split.columnLabels => Nat.card {y : split.columnSpace | f x y ≠ c x y})
    colProb (2 ^ (k - k / 2)) scale (fun x => hcolSize ▸ hec x)
  rw [hrowTotal] at hrows'
  rw [hcolTotal] at hcols'
  have hpr (l : split.rowLabels) (x : split.rowSpace l) :
      (p l).eval (x : F) = r l x := congrFun (hep l) x
  have hqc (x : split.columnLabels) (y : split.columnSpace) :
      (q x).eval (y : F) = c x y := congrFun (heq x) y
  have hgraph' := Nat.cast_le (α := ℝ≥0∞).mpr hgraph
  dsimp only [split] at hgraph' hpr hqc hrows' hcols'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, hpr, hqc] at hgraph'
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hrows' hcols'
  refine ⟨w, hw, hgraph'.trans ?_⟩
  let meanR := ∑ l, (Fintype.card split.rowLabels : ℝ≥0∞)⁻¹ * rowProb l
  let meanC := ∑ x, (Fintype.card split.columnLabels : ℝ≥0∞)⁻¹ * colProb x
  have hhalf : (880 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 440 := by
    rw [show (880 : ℝ≥0∞) = 440 * 2 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  calc
    _ ≤ 55 * (8 * (Nat.card L : ℝ≥0∞) * scale * meanR) +
        55 * (8 * (Nat.card L : ℝ≥0∞) * scale * meanC) := by
      refine add_le_add (mul_le_mul_right hrows' _) ?_
      refine (mul_le_mul' (by norm_num : (51 : ℝ≥0∞) ≤ 55) hcols').trans ?_
      gcongr
      norm_num
    _ = ((880 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * ((Nat.card L : ℝ≥0∞) * scale) * (meanC + meanR) := by
      rw [hhalf]
      ring
    _ = _ := by
      rw [← mul_add]
      dsimp only [meanR, meanC]
      ac_rfl

/-- Combine child rejection bounds at a nonterminal node. The node chooses the branch
fairly and then a uniform label. Each child's dimension spends one level of the parent's
logarithmic depth budget. -/
private theorem exists_reedSolomon_graph_of_slice_rejection
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k)
    (f : F → F → F) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) (by omega)
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ∀ (rowCheck : split.rowLabels → PMF Bool) (columnCheck : split.columnLabels → PMF Bool),
      (∀ label : split.rowLabels,
        ∃ r ∈ reedSolomon Subtype.val (Nat.card (split.rowSpace label) / 8),
          (Nat.card {x : split.rowSpace label | f x (split.vertical.eval label) ≠ r x} : ℝ≥0∞) ≤
            (Nat.card (split.rowSpace label) : ℝ≥0∞) *
              (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) (split.rowSpace label) - 5) *
              rowCheck label false) →
      (∀ x : split.columnLabels, ∃ c ∈ reedSolomon Subtype.val (Nat.card split.columnSpace / 8),
        (Nat.card {y : split.columnSpace | f x y ≠ c y} : ℝ≥0∞) ≤
          (Nat.card split.columnSpace : ℝ≥0∞) *
            (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) split.columnSpace - 5) *
            columnCheck x false) →
      ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
        (Nat.card {z : L | f z (split.vertical.eval z) ≠ w z} : ℝ≥0∞) ≤
          (Nat.card L : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) *
            ((Probability.PMF.uniformOfFintype Bool).bind fun row =>
              if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind rowCheck
              else (Probability.PMF.uniformOfFintype split.columnLabels).bind columnCheck)
              false := by
  classical
  intro split rowCheck columnCheck hrow hcolumn
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  let := Fintype.ofFinite split.columnLabels
  let depth := Nat.clog 2 (k - 5) - 1
  let scale : ℝ≥0∞ := 880 ^ depth
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨_, _, _, _, hr, hc⟩ := reedSolomon_row_column_domains_of_basis _ hv (by omega)
  have hscale {S : Submodule (ZMod 2) F} (hS : finrank (ZMod 2) S ≤ k / 2 + 3) :
      (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) S - 5) ≤ scale :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.le_sub_one_of_lt (AdditiveReedSolomonPath.child_clog_lt hk hS))
  obtain ⟨w, hw, hcount⟩ := exists_reedSolomon_graph_of_slice_bounds b (by omega) f scale
    (fun l => rowCheck l false) (fun x => columnCheck x false)
    (fun l => by
      obtain ⟨r, hre, hdist⟩ := hrow l
      exact ⟨r, hre, hdist.trans (mul_le_mul_left (mul_le_mul_right (hscale (hr l).le) _) _)⟩)
    (fun x => by
      obtain ⟨c, hce, hdist⟩ := hcolumn x
      exact ⟨c, hce, hdist.trans (mul_le_mul_left (mul_le_mul_right
        (hscale (S := split.columnSpace) (hc.symm ▸ (by omega : k - k / 2 ≤ k / 2 + 3))) _) _)⟩)
  refine ⟨w, hw, ?_⟩
  have hdepth : depth + 1 = Nat.clog 2 (k - 5) :=
    Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) (show 1 < k - 5 by omega))
  rw [← hdepth, pow_succ, mul_comm ((880 : ℝ≥0∞) ^ depth)]
  rw [PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, PMF.bind_apply, tsum_fintype,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  exact hcount

end ReedSolomonSplit

open scoped ENNReal

omit [FiniteDimensional (ZMod 2) F] in
open Classical in
/-- The deterministic code membership test has enough rejection probability to bound
the distance to a codeword at a terminal node. -/
private theorem exists_reedSolomon_count_le_decide_rejection {L : Submodule (ZMod 2) F}
    [Finite L] (word : L → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) ≤
        (Nat.card L : ℝ≥0∞) * PMF.pure (decide (word ∈
          reedSolomon Subtype.val (Nat.card L / 8))) false := by
  by_cases hw : word ∈ reedSolomon Subtype.val (Nat.card L / 8)
  · let : IsEmpty {z : L | word z ≠ word z} := ⟨fun z => z.property rfl⟩
    exact ⟨word, hw, by simp⟩
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [decide_eq_false hw, PMF.pure_apply_self, mul_one]
    exact Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

omit [FiniteDimensional (ZMod 2) F] in
/-- Bound the disagreement count from the field-valued traversal's rejection probability. -/
private theorem exists_reedSolomon_count_le_basisRejection [Finite F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L)
    (word : L → F) (proof : List (F ⊕ F) → F → F → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) ≤
        (Nat.card L : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) *
          reedSolomonBasisRandomCheck basis word proof false := by
  classical
  induction k using Nat.strong_induction_on generalizing L proof with
  | ind k ih =>
    by_cases hk : 7 ≤ k
    · let v := Subtype.val ∘ basis
      let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
      let hsplit : 5 ≤ k := by omega
      let split := reedSolomonSplitOfBasis v hsplit
      let f := split.combinedTable word (fun a => proof [] a.val.1 a.val.2)
      obtain ⟨w, hw, hcount⟩ := ReedSolomonSplit.exists_reedSolomon_graph_of_slice_rejection
        basis hk f
        (fun label => reedSolomonBasisRandomCheck (reedSolomonRowBasis v hv hsplit label.val)
          (fun z => f z (split.vertical.eval label)) (fun path => proof (.inl label.val :: path)))
        (fun label => reedSolomonBasisRandomCheck (reedSolomonColumnBasis v hv hsplit)
          (fun z => f label z) (fun path => proof (.inr label.val :: path)))
        (fun label => by
          rw [finrank_eq_card_basis (reedSolomonRowBasis v hv hsplit label.val), Fintype.card_fin]
          exact ih (k / 2 + 3) (by omega) (reedSolomonRowBasis v hv hsplit label.val) _ _)
        (fun label => by
          rw [finrank_eq_card_basis (reedSolomonColumnBasis v hv hsplit), Fintype.card_fin]
          exact ih (k - k / 2) (by omega) (reedSolomonColumnBasis v hv hsplit) _ _)
      change (Nat.card {z : L | f z (split.vertical.eval z) ≠ w z} : ℝ≥0∞) ≤ _ at hcount
      simp only [f, ReedSolomonSplit.combinedTable_on_graph] at hcount
      rw [reedSolomonBasisRandomCheck_of_large basis hk]
      exact ⟨w, hw, hcount⟩
    · rw [reedSolomonBasisRandomCheck_of_small basis (by omega),
        Nat.clog_of_right_le_one (show k - 5 ≤ 1 by omega), pow_zero, mul_one]
      exact exists_reedSolomon_count_le_decide_rejection word

omit [FiniteDimensional (ZMod 2) F] in
/-- For an arbitrary field-valued proof indexed by branch choices and cell coordinates,
the relative distance to a Reed–Solomon codeword is at most the rejection probability
times `880 ^ Nat.clog 2 (k - 5)` at rank `k`. This is a soundness step for the
basis-carrying check, using the distance transfer from [BenSassonSudan2008], Lemma 6.11
(pp. 591–594). The cutoff is the strict degree bound `Nat.card L / 8`, with the
zero word as the only codeword when `k < 3`. -/
private theorem exists_reedSolomon_close_of_basisRandomCheck [Finite F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L)
    (word : L → F) (proof : List (F ⊕ F) → F → F → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * reedSolomonBasisRandomCheck basis word proof false := by
  obtain ⟨w, hw, hcount⟩ := exists_reedSolomon_count_le_basisRejection basis word proof
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by simp)]
  convert hcount using 1
  ac_rfl

omit [FiniteDimensional (ZMod 2) F] in
/-- For any structured proof, the relative symbol distance to a codeword is at most
`880 ^ Nat.clog 2 (k - 5)` times the rejection probability at rank `k`. The code
uses the strict degree cutoff `Nat.card L / 8`, which leaves only the zero word
below rank three. -/
theorem ReedSolomonBasisProof.exists_reedSolomon_close_of_randomCheck [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} {basis : Basis (Fin k) (ZMod 2) L}
    (proof : ReedSolomonBasisProof basis) (word : L → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * proof.randomCheck word false := by
  classical
  let reply : List (F ⊕ F) → F → F → F := fun path x y =>
    if h : (x, y) ∈ reedSolomonBasisProofCells basis path then proof path ⟨(x, y), h⟩ else 0
  rw [proof.randomCheck_eq_of_agree word reply fun _ cell => by
    simp only [reply, dite_eq_left cell.property]]
  exact exists_reedSolomon_close_of_basisRandomCheck basis word reply

namespace AdditiveReedSolomonProofTree

open scoped ENNReal

private theorem exists_reedSolomon_count_le_rejection {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) ≤
        (Nat.card L : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) L - 5) *
          tree.randomCheck word false := by
  classical
  let : Finite F := Module.finite_of_finite (ZMod 2)
  induction tree with
  | @leaf L hsmall =>
    rw [randomCheck_leaf,
      Nat.clog_of_right_le_one (show finrank (ZMod 2) L - 5 ≤ 1 by omega), pow_zero, mul_one]
    exact exists_reedSolomon_count_le_decide_rejection word
  | @node L hlarge values rows columns ihRows ihColumns =>
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let f := split.combinedTable word values
    rw [randomCheck_node hlarge word values rows columns]
    obtain ⟨w, hw, hcount⟩ := ReedSolomonSplit.exists_reedSolomon_graph_of_slice_rejection
      (bases L) hlarge f
      (fun l => (rows l).randomCheck (fun z => f z (split.vertical.eval l)))
      (fun x => (columns x).randomCheck (fun z => f x z))
      (fun l => ihRows l (fun z => f z (split.vertical.eval l)))
      (fun x => ihColumns x (fun z => f x z))
    change (Nat.card {z : L | f z (split.vertical.eval z) ≠ w z} : ℝ≥0∞) ≤ _ at hcount
    simp only [f, ReedSolomonSplit.combinedTable_on_graph] at hcount
    exact ⟨w, hw, hcount⟩

/-- For a typed proof tree, the input's relative distance to a Reed–Solomon codeword is at most
the rejection probability times `880 ^ Nat.clog 2 (k - 5)`, where `k` is the input dimension.
This is the distribution-level step toward soundness of the encoded verifier, adapted from
[BenSassonSudan2008], Lemma 6.11. Since `Nat.card L = 2 ^ k`, the strict cutoff `Nat.card L / 8`
gives the paper's inclusive degree `2 ^ (k - 3) - 1` for `k ≥ 3`. For `k < 3`, natural-number
division gives cutoff zero, so the code contains only the zero word. -/
theorem exists_reedSolomon_close_of_randomCheck {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    ∃ w ∈ reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ w z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) L - 5) * tree.randomCheck word false := by
  let : Finite F := Module.finite_of_finite (ZMod 2)
  obtain ⟨w, hw, hcount⟩ := exists_reedSolomon_count_le_rejection tree word
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by simp)]
  convert hcount using 1
  ac_rfl

/-- The randomized check always accepts exactly when every valid path accepts. -/
theorem randomCheck_eq_pure_true_iff {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    tree.randomCheck word = PMF.pure true ↔ tree.AllLeavesAccept word := by
  classical
  rw [randomCheck, Probability.PMF.map_eq_pure_iff]
  exact ⟨fun h path => of_decide_eq_true (h path path.mem_support_sample),
    fun h path _ => decide_eq_true (h path)⟩

/-- Perfect completeness of the distribution-level check. Every Reed–Solomon codeword
admits a tree for which the randomized check always returns true. -/
theorem exists_randomCheck_eq_pure_true_of_mem_reedSolomon
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, tree.randomCheck word = PMF.pure true := by
  obtain ⟨tree, hall⟩ := exists_allLeavesAccept_of_mem_reedSolomon bases L hword
  exact ⟨tree, (tree.randomCheck_eq_pure_true_iff word).2 hall⟩

end AdditiveReedSolomonProofTree

end Cslib.PCP
