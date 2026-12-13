/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck.PathSampler
import CslibFrontier.Probability.PMF.Support
import Mathlib.Data.Set.Finite.List

/-!
# Basis-carried randomized Reed–Solomon proof check and cell family

Defines the basis-carried check `reedSolomonBasisRandomCheck`, its proof-cell domain
`reedSolomonBasisProofCells` along with the `8 * 2 ^ k * 13 ^ Nat.clog 2 (k - 5)` cardinality
bound (`natCard_reedSolomonBasisProofCells_le`), and structured proofs `ReedSolomonBasisProof`
including agreement invariance and completeness (`ReedSolomonBasisProof.randomCheck_eq_of_agree`,
`ReedSolomonBasisProof.exists_randomCheck_eq_pure_true_of_mem`).
-/

public section

namespace Cslib.PCP

open Code Module

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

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
  | case2 _ _ _ _ _ _ _ _ _ _ _ ih => exact (Nat.succ_le_succ (ih hcell)).trans (by omega)
  | case3 => exact hcell.elim
  | case4 _ _ _ _ _ _ _ _ _ _ _ ih => exact (Nat.succ_le_succ (ih hcell)).trans (by omega)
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
  refine Finite.of_injective encode fun ⟨p, a⟩ ⟨q, b⟩ h => ?_
  have hp : p = q := congrArg (fun x => x.1.val) h
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext (congrArg Prod.snd h))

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
    | .inr (.inl ⟨l, path, a⟩) =>
      ⟨.inl l.val :: path, ⟨a.val, by simpa only [hrow, ite_eq_left l.property] using a.property⟩⟩
    | .inr (.inr (l, ⟨path, a⟩)) => ⟨.inr l.val :: path, ⟨a.val, by
        simpa only [hcolumn, ite_eq_left l.property] using a.property⟩⟩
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
    exact Nat.card_le_card_of_injective
      (fun a : split.proofAddresses L => (⟨a.val, a.property.1⟩ : split.tableAddresses))
      fun _ _ h => Subtype.ext (congrArg (fun x : split.tableAddresses => x.val) h)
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
          Nat.card (Σ path, reedSolomonBasisProofCells b path) ≤ 8 * 2 ^ d * scale :=
        (ih d (by omega) b).trans <| Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (by decide) <|
          Nat.le_sub_one_of_lt (AdditiveReedSolomonPath.child_clog_lt hk hd)
      obtain ⟨hrow, hcolumn⟩ := finrank_reedSolomonSplitOfBasis_labels v hv hsplit
      have hcard (S : Submodule (ZMod 2) F) : Nat.card S = 2 ^ finrank (ZMod 2) S := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      have hweight (m d extra : ℕ) (h : m + d = k + extra) :
          2 ^ m * (8 * 2 ^ d * scale) = (8 * 2 ^ extra) * 2 ^ k * scale := by
        rw [show 2 ^ m * (8 * 2 ^ d * scale) = 8 * (2 ^ m * 2 ^ d) * scale by ring,
          ← pow_add, h, pow_add]
        ring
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
      refine hcount.trans ((Nat.add_le_add_left (Nat.add_le_add hrowCount hcolCount) _).trans ?_)
      have hdepth := Nat.clog_pos (by decide : 1 < 2) (show 1 < k - 5 by omega)
      have hs : 1 ≤ scale := Nat.one_le_pow _ _ (by decide)
      calc _ ≤ 8 * 2 ^ k * scale + (64 * 2 ^ k * scale + 32 * 2 ^ k * scale) :=
          Nat.add_le_add_right (by simpa only [mul_one] using Nat.mul_le_mul_left _ hs) _
        _ = _ := by
          rw [show Nat.clog 2 (k - 5) = depth + 1 by omega, pow_succ, ← mul_assoc]
          ring
    · have : IsEmpty (Σ path, reedSolomonBasisProofCells basis path) :=
        ⟨fun ⟨_, _, hcell⟩ =>
          (reedSolomonBasisProofCells_of_small basis (by omega) _ ▸ hcell).elim⟩
      simp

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
      exact h [] a.val (reedSolomonBasisProofCells_of_large basis hk [] ▸ a.property)
    rw [reedSolomonBasisRandomCheck_of_large basis hk, ← hroot]
    congr 1
    funext row
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine congrArg _ (funext fun label =>
        ihCol label fun path cell hcell => h (.inr label.val :: path) cell ?_)
      rw [reedSolomonBasisProofCells_of_large basis hk]
      dsimp only [v, split] at label ⊢
      simpa only [ite_eq_left label.property] using hcell
    · refine congrArg _ (funext fun label =>
        ihRow label fun path cell hcell => h (.inl label.val :: path) cell ?_)
      rw [reedSolomonBasisProofCells_of_large basis hk]
      dsimp only [v, split] at label ⊢
      simpa only [ite_eq_left label.property] using hcell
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
    have hcells : (fun a : split.proofAddresses L => reply [] a.val.1 a.val.2) = cells :=
      funext fun ⟨⟨x, y⟩, ha⟩ => by simp only [reply, dite_eq_left ha]
    refine ⟨reply, ?_⟩
    rw [reedSolomonBasisRandomCheck_of_large basis hk, hcells]
    apply Probability.PMF.bind_eq_pure_of_forall_mem_support
    intro row _
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · apply Probability.PMF.bind_eq_pure_of_forall_mem_support
      intro label _
      have hrp : (fun path => reply (.inr label.val :: path)) = columns label :=
        funext fun _ => funext fun _ => funext fun _ => dite_eq_left label.property
      rw [hrp, hcolumn]
    · apply Probability.PMF.bind_eq_pure_of_forall_mem_support
      intro label _
      have hrp : (fun path => reply (.inl label.val :: path)) = rows label :=
        funext fun _ => funext fun _ => funext fun _ => dite_eq_left label.property
      rw [hrp, hrow]

/-- Every Reed–Solomon codeword admits a structured proof that is accepted with probability one. -/
theorem exists_randomCheck_eq_pure_true_of_mem [Finite F] {k : ℕ}
    {L : Submodule (ZMod 2) F} (basis : Basis (Fin k) (ZMod 2) L) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ proof : ReedSolomonBasisProof basis, proof.randomCheck word = PMF.pure true := by
  obtain ⟨reply, happ⟩ := exists_basisRandomCheck_eq_pure_true basis hword
  let proof : ReedSolomonBasisProof basis := fun path a => reply path a.val.1 a.val.2
  exact ⟨proof, (proof.randomCheck_eq_of_agree word reply (fun _ _ => rfl)).trans happ⟩

end ReedSolomonBasisProof

end Cslib.PCP
