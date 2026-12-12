/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.Set.Finite.List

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

/-- Fair-bit budget for the additive Reed–Solomon verifier at root rank `k`.
The same width suffices for encoded replay on a uniform tape. -/
@[expose] def reedSolomonTapeBudget (k : ℕ) : ℕ := k + 4 * Nat.clog 2 (k - 5)

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

namespace AdditiveReedSolomonPath

/-- Draw one fair coefficient per basis vector and add the selected vectors. -/
@[expose] noncomputable def uniformBasisBits {S : Submodule (ZMod 2) F} {n : ℕ}
    (basis : Basis (Fin n) (ZMod 2) S) : ProbComp S :=
  PFunctor.FreeM.map (BinaryField.fieldOfBits basis) (BitString.sampleList n)

/-- Sampling fair bits and decoding them is exactly uniform on the label space. -/
theorem eval_uniformBasisBits {S : Submodule (ZMod 2) F} [Fintype S] {n : ℕ}
    (basis : Basis (Fin n) (ZMod 2) S) :
    ProbComp.eval (uniformBasisBits basis) = Probability.PMF.uniformOfFintype S := by
  unfold uniformBasisBits
  rw [ProbComp.eval_freeMMap, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  let decode := (BitString.toZModSpace (Fin n)).toEquiv.trans basis.equivFun.symm.toEquiv
  have hdecode : (decode : BitString n → S) = BinaryField.fieldOfBits basis ∘ List.ofFn := by
    funext bits
    rw [Function.comp_apply, BinaryField.fieldOfBits, BinaryField.ofBits]
    simp only [List.getD_ofFn]
    exact basis.equivFun_symm_apply (BitString.toZModSpace (Fin n) bits)
  rw [← hdecode]
  exact Probability.PMF.uniformOfFintype_map_equiv decode

/-- Basis of the selected coordinates of an independent family, ordered by parent index. -/
@[expose] noncomputable def basisSpanIndices {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (indices : Finset (Fin k)) :
    Basis (Fin indices.card) (ZMod 2) (Submodule.span (ZMod 2) (v '' (indices : Set (Fin k)))) :=
  let restricted := Basis.span (hv.comp _ Subtype.val_injective)
  let ordered := restricted.reindex (indices.orderIsoOfFin rfl).toEquiv.symm
  ordered.map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span (ZMod 2))
    (Set.image_eq_range v (indices : Set (Fin k))).symm))

/-- The basis vector at a label coordinate is the corresponding selected parent vector. -/
theorem coe_basisSpanIndices_apply {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (indices : Finset (Fin k)) (i : Fin indices.card) :
    (basisSpanIndices hv indices i : F) = v (indices.orderEmbOfFin rfl i) := by
  simp [basisSpanIndices, Basis.reindex_apply]

/-- At each internal node, sample a fair row-or-column choice, then a uniformly random
label of that kind from the corresponding segment of the current ordered basis. -/
@[expose] noncomputable def sampler [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : ProbComp (AdditiveReedSolomonPath bases L) :=
  open Classical in
  if hsmall : finrank (ZMod 2) L ≤ 6 then pure (.leaf hsmall) else
    have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    let v : Fin k → F := Subtype.val ∘ bases L
    have hv : LinearIndependent (ZMod 2) v :=
      (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let rowBasis := basisSpanIndices hv (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let columnBasis := basisSpanIndices hv (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    PFunctor.FreeM.bind (ProbComp.uniform Bool) fun row =>
      if row then
        PFunctor.FreeM.bind (uniformBasisBits (S := split.rowLabels) rowBasis) fun label =>
          AdditiveReedSolomonPath.row hlarge label <$> sampler bases (split.rowSpace label)
      else
        PFunctor.FreeM.bind (uniformBasisBits (S := split.columnLabels) columnBasis) fun x =>
          AdditiveReedSolomonPath.column hlarge x <$> sampler bases split.columnSpace
termination_by finrank (ZMod 2) L
decreasing_by
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).1 label
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).2

private theorem uniform_basis_cost {G : Type} [Field G] [Algebra (ZMod 2) G]
    (cost : ℕ → ℕ) {S : Submodule (ZMod 2) G} {n : ℕ} (basis : Basis (Fin n) (ZMod 2) S) :
    OracleComp.IsCostBounded cost (uniformBasisBits basis) (finrank (ZMod 2) S * cost 1) := by
  rw [uniformBasisBits, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff,
    finrank_eq_card_basis basis, Fintype.card_fin]
  exact BitString.isCostBounded_sampleList cost _

/-- The logarithmic depth bound drops by at least one at a child of a recursive split. -/
theorem child_clog_lt {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
    Nat.clog 2 (d - 5) + 1 ≤ Nat.clog 2 (k - 5) := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ k - 5 by omega)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) _

/-- After the branch bit, the remaining budget pays for `m` label bits and a child of
dimension `d`. The drop in the depth bound pays for at most four extra bits at this split. -/
theorem label_add_child_budget_le {k d m : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3)
    (hlocal : 1 + m + d ≤ k + 4) :
    m + reedSolomonTapeBudget d ≤ reedSolomonTapeBudget k - 1 := by
  have hdepth := child_clog_lt hk hd
  unfold reedSolomonTapeBudget
  omega

/-- Charge each sampling request by its index. Every request has index `1` and draws a fair bit. -/
theorem isCostBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    (cost : ℕ → ℕ)
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.IsCostBounded cost (sampler bases L)
      (reedSolomonTapeBudget (finrank (ZMod 2) L) * cost 1) := by
  classical
  fun_induction sampler bases L with
  | case1 L hsmall => exact .pure _ _
  | case2 L hsmall hk split k v hv rowBasis columnBasis ihRow ihCol =>
    obtain ⟨hrowLabels, hcolLabels⟩ := finrank_reedSolomonSplitOfBasis_labels v hv (by omega)
    obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
      reedSolomon_row_column_domains_of_submodule bases L hk
    have hb : OracleComp.IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hbudget : reedSolomonTapeBudget k = 1 + (reedSolomonTapeBudget k - 1) := by
      unfold reedSolomonTapeBudget
      omega
    rw [hbudget, Nat.add_mul, Nat.one_mul]
    refine hb.bind fun row => ?_
    cases row
    · simp only [Bool.false_eq_true, ite_false]
      refine ((uniform_basis_cost cost _).bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr ihCol).mono ?_
      rw [show finrank (ZMod 2) split.columnLabels = _ from hcolLabels,
        show finrank (ZMod 2) split.columnSpace = k - k / 2 from hcolumns, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (label_add_child_budget_le hk (by omega) (by omega))
    · simp only [ite_true]
      have hrec (label : split.rowLabels) :
          OracleComp.IsCostBounded cost
            (AdditiveReedSolomonPath.row hk label <$> sampler bases (split.rowSpace label))
            (reedSolomonTapeBudget (k / 2 + 3) * cost 1) := by
        apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
        have h := ihRow label
        rwa [show finrank (ZMod 2) (split.rowSpace label) = k / 2 + 3 from hrows label] at h
      refine ((uniform_basis_cost cost _).bind hrec).mono ?_
      rw [show finrank (ZMod 2) split.rowLabels = _ from hrowLabels, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (label_add_child_budget_le hk le_rfl (by omega))

/-- The sampler makes only binary requests, each of which draws one fair bit. -/
theorem queriesSatisfy_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.QueriesSatisfy (· = 1) (sampler bases L) := by
  classical
  simpa only [OracleComp.QueriesSatisfy, ite_true, Nat.mul_zero] using
    isCostBounded_sampler (fun q => @ite ℕ (q = 1) (Classical.propDecidable _) 0 1) bases L

/-- Along any path the sampler draws at most `k + 4 * clog₂(k - 5)` fair bits,
where `k` is the input dimension. -/
theorem isQueryBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    (sampler bases L).IsQueryBounded (reedSolomonTapeBudget (finrank (ZMod 2) L)) := by
  simpa only [Nat.mul_one] using isCostBounded_sampler (fun _ => 1) bases L

/-- The law of the recursive fair-branch and uniform-label sampler. -/
@[expose] noncomputable def sample [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : PMF (AdditiveReedSolomonPath bases L) :=
  ProbComp.eval (sampler bases L)

/-- At an internal node the fair-bit implementation agrees with the recursive
finite-uniform law of Definition 6.7. -/
theorem sample_of_large [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F)
    (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    sample bases L = (Probability.PMF.uniformOfFintype Bool).bind fun row =>
      if row then
        (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
          (sample bases (split.rowSpace label)).map (.row hlarge label)
      else
        (Probability.PMF.uniformOfFintype split.columnLabels).bind fun x =>
          (sample bases split.columnSpace).map (.column hlarge x) := by
  classical
  intro split
  let : Finite F := Module.finite_of_finite (ZMod 2)
  unfold sample
  conv_lhs => rw [sampler]
  rw [dite_eq_right (by omega : ¬finrank (ZMod 2) L ≤ 6)]
  simp only [ProbComp.eval_freeMBind, ProbComp.eval_uniform]
  congr 1
  funext row
  cases row
  · simp only [Bool.false_eq_true, ite_false, ProbComp.eval_freeMBind, ProbComp.eval_map]
    congr 1
    exact @eval_uniformBasisBits F _ _ split.columnLabels (Fintype.ofFinite _) _ _
  · simp only [ite_true, ProbComp.eval_freeMBind, ProbComp.eval_map]
    congr 1
    exact @eval_uniformBasisBits F _ _ split.rowLabels (Fintype.ofFinite _) _ _

/-- Every valid path has positive probability under the recursive sampler. -/
theorem mem_support_sample [FiniteDimensional (ZMod 2) F] {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (path : AdditiveReedSolomonPath bases L) :
    path ∈ (sample bases L).support := by
  let : Finite F := Module.finite_of_finite (ZMod 2)
  induction path with
  | leaf hsmall =>
    unfold sample
    rw [sampler, dite_eq_left hsmall, ProbComp.eval_pure]
    exact PMF.mem_support_pure_iff _ _ |>.mpr rfl
  | row hlarge label path ih =>
    rw [sample_of_large bases _ hlarge, PMF.mem_support_bind_iff]
    refine ⟨true, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [ite_true, PMF.mem_support_bind_iff]
    exact ⟨label, @Probability.PMF.mem_support_uniformOfFintype _ (Fintype.ofFinite _) _ label,
      (PMF.mem_support_map_iff _ _ _).2 ⟨path, ih, rfl⟩⟩
  | column hlarge x path ih =>
    rw [sample_of_large bases _ hlarge, PMF.mem_support_bind_iff]
    refine ⟨false, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [Bool.false_eq_true, ite_false, PMF.mem_support_bind_iff]
    exact ⟨x, @Probability.PMF.mem_support_uniformOfFintype _ (Fintype.ofFinite _) _ x,
      (PMF.mem_support_map_iff _ _ _).2 ⟨path, ih, rfl⟩⟩

end AdditiveReedSolomonPath

/-- The field-valued check with an ordered basis carried along each sampled descent.
The proof function takes a root-to-cell sequence of row labels (`Sum.inl`) and column
labels (`Sum.inr`), followed by the two coordinates of an off-graph cell. -/
noncomputable def reedSolomonBasisRandomCheck [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L)
    (word : L → F) (proof : List (F ⊕ F) → F → F → F) : PMF Bool :=
  open Classical in
  if hk : 7 ≤ k then
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis v hsplit
    let combined := split.combinedTable word (fun a => proof [] a.val.1 a.val.2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    (Probability.PMF.uniformOfFintype Bool).bind fun row =>
      if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
        reedSolomonBasisRandomCheck (reedSolomonRowBasis v hv hsplit label.val)
          (fun z => combined z (split.vertical.eval label))
          (fun path => proof (.inl label.val :: path))
      else (Probability.PMF.uniformOfFintype split.columnLabels).bind fun label =>
        reedSolomonBasisRandomCheck (reedSolomonColumnBasis v hv hsplit)
          (fun z => combined label z) (fun path => proof (.inr label.val :: path))
  else PMF.pure (decide (word ∈ reedSolomon Subtype.val (Nat.card L / 8)))
termination_by k
decreasing_by all_goals omega

open Classical in
/-- At a terminal basis the field-valued check decides Reed–Solomon membership. -/
theorem reedSolomonBasisRandomCheck_of_small [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) (hk : k ≤ 6)
    (word : L → F) (proof : List (F ⊕ F) → F → F → F) :
    reedSolomonBasisRandomCheck basis word proof =
      PMF.pure (decide (word ∈ reedSolomon Subtype.val (Nat.card L / 8))) := by
  rw [reedSolomonBasisRandomCheck, dite_eq_right (by omega : ¬ 7 ≤ k)]

/-- Above the terminal rank the field-valued check draws a fair branch and then a
uniform label. The recursive call uses that child's ordered basis and proof prefix. -/
theorem reedSolomonBasisRandomCheck_of_large [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k)
    (word : L → F) (proof : List (F ⊕ F) → F → F → F) :
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis v hsplit
    let combined := split.combinedTable word (fun a => proof [] a.val.1 a.val.2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    reedSolomonBasisRandomCheck basis word proof =
      (Probability.PMF.uniformOfFintype Bool).bind fun row =>
        if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
          reedSolomonBasisRandomCheck (reedSolomonRowBasis v hv hsplit label.val)
            (fun z => combined z (split.vertical.eval label))
            (fun path => proof (.inl label.val :: path))
        else (Probability.PMF.uniformOfFintype split.columnLabels).bind fun label =>
          reedSolomonBasisRandomCheck (reedSolomonColumnBasis v hv hsplit)
            (fun z => combined label z) (fun path => proof (.inr label.val :: path)) := by
  rw [reedSolomonBasisRandomCheck, dite_eq_left hk]

/-- Off-graph coordinates in the proof table at a path from the supplied ordered basis.
A path follows row labels (`Sum.inl`) or column labels (`Sum.inr`) in the current split.
Invalid labels and terminal nodes have empty domains. -/
noncomputable def reedSolomonBasisProofCells {k : ℕ} {L : Submodule (ZMod 2) F}
    (basis : Basis (Fin k) (ZMod 2) L) (path : List (F ⊕ F)) : Set (F × F) :=
  open Classical in
  if hk : 7 ≤ k then
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis v hsplit
    match path with
    | [] => split.proofAddresses L
    | .inl label :: rest =>
      if label ∈ split.rowLabels then
        reedSolomonBasisProofCells (reedSolomonRowBasis v hv hsplit label) rest
      else ∅
    | .inr label :: rest =>
      if label ∈ split.columnLabels then
        reedSolomonBasisProofCells (reedSolomonColumnBasis v hv hsplit) rest
      else ∅
  else ∅
termination_by path.length

/-- A terminal basis has no proof cells. -/
theorem reedSolomonBasisProofCells_of_small {k : ℕ} {L : Submodule (ZMod 2) F}
    (basis : Basis (Fin k) (ZMod 2) L) (hk : k ≤ 6) (path : List (F ⊕ F)) :
    reedSolomonBasisProofCells basis path = ∅ := by
  rw [reedSolomonBasisProofCells, dite_eq_right (by omega : ¬ 7 ≤ k)]

open Classical in
/-- At a split, the empty path selects the current table. A valid first label
selects the child's table domains, using that child's ordered basis. -/
theorem reedSolomonBasisProofCells_of_large {k : ℕ} {L : Submodule (ZMod 2) F}
    (basis : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k) (path : List (F ⊕ F)) :
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis v hsplit
    reedSolomonBasisProofCells basis path =
      match path with
      | [] => split.proofAddresses L
      | .inl label :: rest =>
        if label ∈ split.rowLabels then
          reedSolomonBasisProofCells (reedSolomonRowBasis v hv hsplit label) rest
        else ∅
      | .inr label :: rest =>
        if label ∈ split.columnLabels then
          reedSolomonBasisProofCells (reedSolomonColumnBasis v hv hsplit) rest
        else ∅ := by
  rw [reedSolomonBasisProofCells, dite_eq_left hk]
  cases path <;> rfl

private theorem length_le_of_mem_reedSolomonBasisProofCells {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) {path : List (F ⊕ F)}
    {cell : F × F} (hcell : cell ∈ reedSolomonBasisProofCells basis path) :
    path.length ≤ k := by
  fun_induction reedSolomonBasisProofCells basis path with
  | case1 => simp
  | case2 _ _ _ _ _ _ _ _ _ _ _ ih =>
    have := ih hcell; simp only [List.length_cons]; omega
  | case3 => exact hcell.elim
  | case4 _ _ _ _ _ _ _ _ _ _ _ ih =>
    have := ih hcell; simp only [List.length_cons]; omega
  | case5 => exact hcell.elim
  | case6 => exact hcell.elim

/-- There are finitely many proof cells across all valid paths in a finite field. -/
theorem finite_reedSolomonBasisProofCells [Finite F] {k : ℕ} {L : Submodule (ZMod 2) F}
    (basis : Basis (Fin k) (ZMod 2) L) :
    Finite (Σ path, reedSolomonBasisProofCells basis path) := by
  let := (List.finite_length_le (F ⊕ F) k).to_subtype
  let encode (a : Σ path, reedSolomonBasisProofCells basis path) :
      {path : List (F ⊕ F) // path.length ≤ k} × (F × F) :=
    (⟨a.1, length_le_of_mem_reedSolomonBasisProofCells basis a.2.property⟩, a.2.val)
  refine Finite.of_injective encode ?_
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  have hp : p = q := congrArg (fun x => x.1.val) h
  subst q
  have ha : a = b := Subtype.ext (congrArg Prod.snd h)
  rw [ha]

private theorem natCard_reedSolomonBasisProofCells_le_split [Finite F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k) :
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let hsplit : 5 ≤ k := by omega
    let split := reedSolomonSplitOfBasis v hsplit
    letI := Fintype.ofFinite split.rowLabels
    let rowCells (label : split.rowLabels) :=
      Σ path, reedSolomonBasisProofCells (reedSolomonRowBasis v hv hsplit label.val) path
    let columnCells := Σ path, reedSolomonBasisProofCells (reedSolomonColumnBasis v hv hsplit) path
    Nat.card (Σ path, reedSolomonBasisProofCells basis path) ≤
      8 * 2 ^ k + ((∑ label, Nat.card (rowCells label)) +
        Nat.card split.columnLabels * Nat.card columnCells) := by
  classical
  intro v hv hsplit split rowCells columnCells
  let _ := Fintype.ofFinite split.rowLabels
  have hroot : reedSolomonBasisProofCells basis [] = split.proofAddresses L :=
    reedSolomonBasisProofCells_of_large basis hk []
  have hrow (label : F) (path : List (F ⊕ F)) :
      reedSolomonBasisProofCells basis (.inl label :: path) =
        if label ∈ split.rowLabels then
          reedSolomonBasisProofCells (reedSolomonRowBasis v hv hsplit label) path else ∅ :=
    reedSolomonBasisProofCells_of_large basis hk _
  have hcolumn (label : F) (path : List (F ⊕ F)) :
      reedSolomonBasisProofCells basis (.inr label :: path) =
        if label ∈ split.columnLabels then
          reedSolomonBasisProofCells (reedSolomonColumnBasis v hv hsplit) path else ∅ :=
    reedSolomonBasisProofCells_of_large basis hk _
  let Domain := split.proofAddresses L ⊕
    ((Σ label, rowCells label) ⊕ (split.columnLabels × columnCells))
  let pack : Domain → (Σ path, reedSolomonBasisProofCells basis path)
    | .inl a => ⟨[], ⟨a.val, hroot.symm ▸ a.property⟩⟩
    | .inr (.inl ⟨l, path, a⟩) => ⟨.inl l.val :: path, ⟨a.val, by
        rw [hrow, ite_eq_left l.property]
        exact a.property⟩⟩
    | .inr (.inr (l, ⟨path, a⟩)) => ⟨.inr l.val :: path, ⟨a.val, by
        rw [hcolumn, ite_eq_left l.property]
        exact a.property⟩⟩
  have hpack : Function.Surjective pack := by
    rintro ⟨path, cell, hcell⟩
    cases path with
    | nil => exact ⟨.inl ⟨cell, hroot ▸ hcell⟩, rfl⟩
    | cons branch path =>
      cases branch with
      | inl label =>
        rw [hrow] at hcell
        split_ifs at hcell with hl
        · exact ⟨.inr (.inl ⟨⟨label, hl⟩, path, ⟨cell, hcell⟩⟩), rfl⟩
        · exact hcell.elim
      | inr label =>
        rw [hcolumn] at hcell
        split_ifs at hcell with hl
        · exact ⟨.inr (.inr (⟨label, hl⟩, ⟨path, ⟨cell, hcell⟩⟩)), rfl⟩
        · exact hcell.elim
  let _ (l : split.rowLabels) : Finite (rowCells l) := finite_reedSolomonBasisProofCells _
  let _ : Finite columnCells := finite_reedSolomonBasisProofCells _
  let _ : Finite Domain := inferInstanceAs
    (Finite (split.proofAddresses L ⊕ ((Σ l, rowCells l) ⊕ (split.columnLabels × columnCells))))
  have hrootCount : Nat.card (split.proofAddresses L) ≤ 8 * 2 ^ k := by
    rw [← natCard_reedSolomonSplitOfBasis_tableAddresses v hv hsplit]
    apply Nat.card_le_card_of_injective (fun a : split.proofAddresses L =>
      (⟨a.val, a.property.1⟩ : split.tableAddresses))
    intro a b h
    exact Subtype.ext (congrArg (fun a : split.tableAddresses => a.val) h)
  refine (Nat.card_le_card_of_surjective pack hpack).trans ?_
  simpa only [Domain, Nat.card_sum, Nat.card_sigma, Nat.card_prod] using
    Nat.add_le_add_right hrootCount (Nat.card ((Σ l, rowCells l) ⊕
      (split.columnLabels × columnCells)))

/-- The structured proof address family has at most
`8 * 2 ^ k * 13 ^ Nat.clog 2 (k - 5)` field-symbol slots at rank `k`.
This counts every legal proof cell across all branch paths. -/
theorem natCard_reedSolomonBasisProofCells_le [Finite F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) :
    Nat.card (Σ path, reedSolomonBasisProofCells basis path) ≤
      8 * 2 ^ k * 13 ^ Nat.clog 2 (k - 5) := by
  classical
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases hk : 7 ≤ k
    · let v := Subtype.val ∘ basis
      let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
      let hsplit : 5 ≤ k := by omega
      let split := reedSolomonSplitOfBasis v hsplit
      let rowBasis (l : split.rowLabels) := reedSolomonRowBasis v hv hsplit l.val
      let columnBasis := reedSolomonColumnBasis v hv hsplit
      let _ := Fintype.ofFinite split.rowLabels
      let depth := Nat.clog 2 (k - 5) - 1
      let scale := 13 ^ depth
      have hchild {d : ℕ} {S : Submodule (ZMod 2) F}
          (b : Basis (Fin d) (ZMod 2) S) (hd : d ≤ k / 2 + 3) :
          Nat.card (Σ path, reedSolomonBasisProofCells b path) ≤ 8 * 2 ^ d * scale := by
        have hdepth := AdditiveReedSolomonPath.child_clog_lt hk hd
        exact (ih d (by omega) b).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨hrow, hcolumn⟩ := finrank_reedSolomonSplitOfBasis_labels v hv hsplit
      have hcard (S : Submodule (ZMod 2) F) :
          Nat.card S = 2 ^ finrank (ZMod 2) S := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      have hweight (m d extra : ℕ) (h : m + d = k + extra) :
          2 ^ m * (8 * 2 ^ d * scale) = (8 * 2 ^ extra) * 2 ^ k * scale := by
        calc
          _ = 8 * 2 ^ (m + d) * scale := by rw [pow_add]; ring
          _ = _ := by rw [h, pow_add]; ring
      have hrowCount :
          (∑ l : split.rowLabels, Nat.card (Σ path, reedSolomonBasisProofCells (rowBasis l) path)) ≤
            64 * 2 ^ k * scale := calc
        _ ≤ ∑ _ : split.rowLabels, 8 * 2 ^ (k / 2 + 3) * scale :=
          Finset.sum_le_sum fun l _ => hchild (rowBasis l) le_rfl
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, hrow,
            nsmul_eq_mul, Nat.cast_id]
          exact hweight (k - k / 2) (k / 2 + 3) 3 (by omega)
      have hcolCount : Nat.card split.columnLabels *
          Nat.card (Σ path, reedSolomonBasisProofCells columnBasis path) ≤
            32 * 2 ^ k * scale := calc
        _ ≤ Nat.card split.columnLabels * (8 * 2 ^ (k - k / 2) * scale) :=
          Nat.mul_le_mul_left _ (hchild columnBasis (by omega))
        _ = _ := by
          rw [hcard, hcolumn]
          exact hweight (k / 2 + 2) (k - k / 2) 2 (by omega)
      have hcount := natCard_reedSolomonBasisProofCells_le_split basis hk
      exact hcount.trans ((Nat.add_le_add_left (Nat.add_le_add hrowCount hcolCount) _).trans (by
        have hdepth := Nat.clog_pos (by decide : 1 < 2) (show 1 < k - 5 by omega)
        have hs : 1 ≤ scale := Nat.one_le_pow _ _ (by decide)
        calc
          _ ≤ 8 * 2 ^ k * scale + (64 * 2 ^ k * scale + 32 * 2 ^ k * scale) :=
            Nat.add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left _ hs) _
          _ = _ := by
            rw [show Nat.clog 2 (k - 5) = depth + 1 by omega, pow_succ]
            change _ = 8 * 2 ^ k * (scale * 13)
            ring))
    · have : IsEmpty (Σ path, reedSolomonBasisProofCells basis path) := by
        refine ⟨?_⟩
        rintro ⟨path, cell, hcell⟩
        rw [reedSolomonBasisProofCells_of_small basis (by omega)] at hcell
        exact hcell.elim
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

/-- Agreement on the proof-cell domains suffices for equal decision distributions. -/
theorem reedSolomonBasisRandomCheck_congr_proof [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) (word : L → F)
    {left right : List (F ⊕ F) → F → F → F}
    (h : ∀ path (cell : F × F), cell ∈ reedSolomonBasisProofCells basis path →
      left path cell.1 cell.2 = right path cell.1 cell.2) :
    reedSolomonBasisRandomCheck basis word left = reedSolomonBasisRandomCheck basis word right := by
  classical
  fun_induction reedSolomonBasisRandomCheck basis word left generalizing right with
  | case1 k L basis word left hk v hv hsplit split combined ihRow ihCol =>
    have hroot :
        (fun a : split.proofAddresses L => left [] a.val.1 a.val.2) =
          (fun a : split.proofAddresses L => right [] a.val.1 a.val.2) := by
      funext a
      exact h [] a.val (by rw [reedSolomonBasisProofCells_of_large basis hk]; exact a.property)
    rw [reedSolomonBasisRandomCheck_of_large basis hk, ← hroot]
    congr 1
    funext row
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> funext label
    · exact ihCol label fun path cell hcell =>
        h (.inr label.val :: path) cell (by
          rw [reedSolomonBasisProofCells_of_large basis hk]
          dsimp only [v, split] at label ⊢
          simpa only [ite_eq_left label.property] using hcell)
    · exact ihRow label fun path cell hcell =>
        h (.inl label.val :: path) cell (by
          rw [reedSolomonBasisProofCells_of_large basis hk]
          dsimp only [v, split] at label ⊢
          simpa only [ite_eq_left label.property] using hcell)
  | case2 k L basis word left hk =>
    rw [reedSolomonBasisRandomCheck_of_small basis (by omega)]

/-- A structured Reed–Solomon proof supplies one field symbol at each legal
off-graph coordinate of each node reached from the ordered root basis. -/
abbrev ReedSolomonBasisProof {k : ℕ} {L : Submodule (ZMod 2) F}
    (basis : Basis (Fin k) (ZMod 2) L) :=
  (path : List (F ⊕ F)) → reedSolomonBasisProofCells basis path → F

namespace ReedSolomonBasisProof

/-- The field-valued check with a structured proof. The zero extension supplies
values outside the proof domain, where they have no effect on the verdict. -/
noncomputable def randomCheck [Finite F] {k : ℕ} {L : Submodule (ZMod 2) F}
    {basis : Basis (Fin k) (ZMod 2) L} (proof : ReedSolomonBasisProof basis)
    (word : L → F) : PMF Bool :=
  open Classical in
  reedSolomonBasisRandomCheck basis word fun path x y =>
    if h : (x, y) ∈ reedSolomonBasisProofCells basis path then proof path ⟨(x, y), h⟩ else 0

/-- Every reply function extending the structured proof gives the same decision distribution. -/
theorem randomCheck_eq_of_agree [Finite F] {k : ℕ} {L : Submodule (ZMod 2) F}
    {basis : Basis (Fin k) (ZMod 2) L} (proof : ReedSolomonBasisProof basis)
    (word : L → F) (reply : List (F ⊕ F) → F → F → F)
    (h : ∀ path (cell : reedSolomonBasisProofCells basis path),
      proof path cell = reply path cell.val.1 cell.val.2) :
    proof.randomCheck word = reedSolomonBasisRandomCheck basis word reply := by
  classical
  apply reedSolomonBasisRandomCheck_congr_proof basis word
  intro path cell hc
  rw [dite_eq_left hc]
  exact h path ⟨cell, hc⟩

private theorem exists_basisRandomCheck_eq_pure_true [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ reply : List (F ⊕ F) → F → F → F,
      reedSolomonBasisRandomCheck basis word reply = PMF.pure true := by
  classical
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases hsmall : k ≤ 6
    · refine ⟨fun _ _ _ => 0, ?_⟩
      rw [reedSolomonBasisRandomCheck_of_small basis hsmall, decide_eq_true hword]
    have hk : 7 ≤ k := by omega
    have hsplit : 5 ≤ k := by omega
    let v := Subtype.val ∘ basis
    let hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let split := reedSolomonSplitOfBasis v hsplit
    obtain ⟨cells, hrows, hcolumns⟩ :=
      ReedSolomonSplit.exists_proofValues_mem_reedSolomon_slices basis hsplit hword
    choose rows hrow using fun label : split.rowLabels =>
      ih (k / 2 + 3) (by omega) (reedSolomonRowBasis v hv hsplit label.val) (hrows label)
    choose columns hcolumn using fun label : split.columnLabels =>
      ih (k - k / 2) (by omega) (reedSolomonColumnBasis v hv hsplit) (hcolumns label)
    let reply : List (F ⊕ F) → F → F → F
      | [], x, y => if h : (x, y) ∈ split.proofAddresses L then cells ⟨(x, y), h⟩ else 0
      | .inl label :: path, x, y =>
        if h : label ∈ split.rowLabels then rows ⟨label, h⟩ path x y else 0
      | .inr label :: path, x, y =>
        if h : label ∈ split.columnLabels then columns ⟨label, h⟩ path x y else 0
    have hcells : (fun a : split.proofAddresses L => reply [] a.val.1 a.val.2) = cells := by
      funext a
      rcases a with ⟨⟨x, y⟩, ha⟩
      simp only [reply, dite_eq_left ha]
    refine ⟨reply, ?_⟩
    rw [reedSolomonBasisRandomCheck_of_large basis hk, hcells]
    apply Probability.PMF.bind_eq_pure_of_forall_mem_support
    intro row _
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      apply Probability.PMF.bind_eq_pure_of_forall_mem_support <;> intro label _
    · refine Eq.trans ?_ (hcolumn label)
      congr 1
      funext path x y
      rcases label with ⟨l, hl⟩
      simp only [reply, dite_eq_left (show l ∈ split.columnLabels from hl)]
    · refine Eq.trans ?_ (hrow label)
      congr 1
      funext path x y
      rcases label with ⟨l, hl⟩
      simp only [reply, dite_eq_left (show l ∈ split.rowLabels from hl)]

/-- Every Reed–Solomon codeword admits a structured proof that is accepted with probability one. -/
theorem exists_randomCheck_eq_pure_true_of_mem [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ proof : ReedSolomonBasisProof basis, proof.randomCheck word = PMF.pure true := by
  obtain ⟨reply, happ⟩ := exists_basisRandomCheck_eq_pure_true basis hword
  let proof : ReedSolomonBasisProof basis := fun path a => reply path a.val.1 a.val.2
  exact ⟨proof, (proof.randomCheck_eq_of_agree word reply (fun _ _ => rfl)).trans happ⟩

end ReedSolomonBasisProof

variable [FiniteDimensional (ZMod 2) F]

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
    simp only [Bool.false_eq_true, ite_false, ite_true, PMF.map_bind, PMF.map_comp] <;> rfl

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
  have hcancel : (Fintype.card ι : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  calc
    _ = ((size : ℝ≥0∞) * scale *
        ((Fintype.card ι : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)⁻¹)) * (∑ i, probability i) := by
      rw [hcancel, mul_one]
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
    rowProb (2 ^ (k / 2 + 3)) scale (fun l => by rw [← hrowSize l]; exact her l)
  have hcols' := sum_slice_errors_le_uniform_mean
    (fun x : split.columnLabels => Nat.card {y : split.columnSpace | f x y ≠ c x y})
    colProb (2 ^ (k - k / 2)) scale (fun x => by rw [← hcolSize]; exact hec x)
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
  change _ ≤ (Nat.card L : ℝ≥0∞) * (880 * scale) *
    ((2 : ℝ≥0∞)⁻¹ * meanC + (2 : ℝ≥0∞)⁻¹ * meanR)
  have hhalf : (880 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 440 := by
    rw [show (880 : ℝ≥0∞) = 440 * 2 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  calc
    _ ≤ 55 * (8 * (Nat.card L : ℝ≥0∞) * scale * meanR) +
        55 * (8 * (Nat.card L : ℝ≥0∞) * scale * meanC) := by
      refine add_le_add (mul_le_mul_right hrows' _) ?_
      gcongr
      · norm_num
      · refine hcols'.trans ?_
        gcongr
        norm_num
    _ = ((880 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * ((Nat.card L : ℝ≥0∞) * scale) * (meanC + meanR) := by
      rw [hhalf]
      ring
    _ = _ := by rw [← mul_add]; ac_rfl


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
      (880 : ℝ≥0∞) ^ Nat.clog 2 (finrank (ZMod 2) S - 5) ≤ scale := by
    have h := AdditiveReedSolomonPath.child_clog_lt hk hS
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [depth]; omega)
  obtain ⟨w, hw, hcount⟩ := exists_reedSolomon_graph_of_slice_bounds b (by omega) f scale
    (fun l => rowCheck l false) (fun x => columnCheck x false)
    (fun l => by
      obtain ⟨r, hre, hdist⟩ := hrow l
      exact ⟨r, hre, hdist.trans (mul_le_mul_left (mul_le_mul_right (hscale (hr l).le) _) _)⟩)
    (fun x => by
      obtain ⟨c, hce, hdist⟩ := hcolumn x
      have hdim : finrank (ZMod 2) split.columnSpace = k - k / 2 := hc
      exact ⟨c, hce, hdist.trans
        (mul_le_mul_left (mul_le_mul_right (hscale (S := split.columnSpace) (by omega)) _) _)⟩)
  refine ⟨w, hw, ?_⟩
  have hdepth : depth + 1 = Nat.clog 2 (k - 5) := by
    have := Nat.clog_pos (by decide : 1 < 2) (show 1 < k - 5 by omega)
    dsimp only [depth]
    omega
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
  fun_induction reedSolomonBasisRandomCheck basis word proof with
  | case1 k L basis word proof hk v hv hsplit split f ihRow ihCol =>
    obtain ⟨w, hw, hcount⟩ := ReedSolomonSplit.exists_reedSolomon_graph_of_slice_rejection
      basis hk f _ _
      (fun label => by
        rw [finrank_eq_card_basis (reedSolomonRowBasis v hv hsplit label.val), Fintype.card_fin]
        exact ihRow label)
      (fun label => by
        rw [finrank_eq_card_basis (reedSolomonColumnBasis v hv hsplit), Fintype.card_fin]
        exact ihCol label)
    change (Nat.card {z : L | f z (split.vertical.eval z) ≠ w z} : ℝ≥0∞) ≤ _ at hcount
    simp only [f, ReedSolomonSplit.combinedTable_on_graph] at hcount
    exact ⟨w, hw, hcount⟩
  | case2 k L basis word proof hk =>
    rw [Nat.clog_of_right_le_one (show k - 5 ≤ 1 by omega), pow_zero, mul_one]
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
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * proof.randomCheck word false :=
  exists_reedSolomon_close_of_basisRandomCheck basis word _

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
