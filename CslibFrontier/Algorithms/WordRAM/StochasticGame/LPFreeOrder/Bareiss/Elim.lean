/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Bareiss.MatrixInit
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 3c: No-Pivot Sign-Magnitude Bareiss Elimination

Realizes and specifies Stage 4 (`bareissElimProg`) of Phase 3 of the LP-free permutation-order
Simple Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: executes `r` columns of no-pivot
fraction-free Bareiss elimination in double-buffered sign-magnitude memory (`[matSignBase,
nextSignBase)` and `[nextSignBase, metaBase)`) in `O((r + 1) ^ 3)` Word-RAM operations, and
exports the Phase 3 postcondition `BareissResultIntact` together with its frame-preservation
lemma `BareissResultIntact.of_modifies`.

## Main definitions

* `BareissResultIntact`: postcondition of Phase 3 relating the final determinant `det` and the
  final RHS column in `[matSignBase, nextSignBase)` to `inst.game.permBareissState π`.
* `bareissElimProg`, `BareissElimSafe`: Stage 4 Word-RAM Bareiss elimination program and safety
  precondition.

## Main results

* `BareissResultIntact.of_modifies`: frame preservation for `BareissResultIntact` across
  modifications outside `[matSignBase, nextSignBase)`.
* `realizes_bareissElimProg`: `Basis.exact` realization certificate with zero local work.
* `bareissElimProg_spec`: functional correctness against `permBareissState` and `O((r + 1) ^ 3)`
  memory-cost bound.

## Implementation notes

* All inner step programs (`bareissCellStep`, `bareissRowStep`, `copyNextStep`, `bareissColStep`),
  their structured argument and state records (`BareissCellArgs`, `BareissRowArgs`,
  `BareissColState`), their `Prop`-structure safety predicates, and intermediate loop specs remain
  `private`; only `BareissResultIntact`, `BareissResultIntact.of_modifies`, and the Stage 4 entry
  point `bareissElimProg` are exported.
* `mmatrix_bareiss_step_eq` returns a `private structure` (`BareissStepEq`) with named fields so
  single-cell proofs avoid positional conjunction projections.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-! ## Phase 3 postcondition and frame preservation -/

/-- Postcondition of Phase 3 (`runActiveReachAndBareiss`): the final denominator `det` and
sign-magnitude matrix cells match `inst.game.permBareissState π`. -/
structure BareissResultIntact (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (det : ℕ) (s : Memory.State) : Prop where
  /-- Final Bareiss pivot determinant is positive. -/
  det_pos : 0 < det
  /-- Final Bareiss pivot determinant is bounded by `2 ^ r`. -/
  det_le : det ≤ 2 ^ inst.game.r
  /-- Final pivot determinant equals `(permBareissState π).pivotDet`. -/
  det_eq : (det : ℤ) = (inst.game.permBareissState π).pivotDet
  /-- Final RHS column signs are `0` and magnitudes match `permBareissState π`. -/
  rhs_eq : ∀ k : Fin inst.game.r,
    s.mem (matSignBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) = 0 ∧
    (s.mem (matMagBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) : ℤ) =
      (inst.game.permBareissState π).table.entry k.val inst.game.r
  /-- Final RHS column magnitudes are bounded by `2 ^ r`. -/
  rhs_le : ∀ k : Fin inst.game.r,
    s.mem (matMagBase (pInst inst) + (k.val * (inst.game.r + 1) + inst.game.r)) ≤ 2 ^ inst.game.r

/-- Frame preservation for `BareissResultIntact` across modifications outside `[matSignBase,
  nextSignBase)`. -/
theorem BareissResultIntact.of_modifies {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {det : ℕ} {S : Set ℕ} {s t : Memory.State}
    (h : BareissResultIntact inst π det s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hmod : Memory.Modifies S s t)
    (hdisj : ∀ a ∈ S, a < matSignBase (pInst inst) ∨ nextSignBase (pInst inst) ≤ a) :
    BareissResultIntact inst π det t := by
  have heq : ∀ a, matSignBase (pInst inst) ≤ a → a < nextSignBase (pInst inst) →
      t.mem a = s.mem a := fun a ha1 ha2 =>
    hmod.2 a (by wram_omega) fun hm => by
      rcases hdisj a hm with h1 | h2
      · omega
      · omega
  refine ⟨h.det_pos, h.det_le, h.det_eq, fun k => ?_, fun k => ?_⟩
  · have hk := k.isLt
    have hmul : k.val * (inst.game.r + 1) + inst.game.r < inst.game.r * (inst.game.r + 1) := by
      stride_omega
    rw [heq _ (by wram_omega) (by wram_omega), heq _ (by wram_omega) (by wram_omega)]
    exact h.rhs_eq k
  · have hk := k.isLt
    have hmul : k.val * (inst.game.r + 1) + inst.game.r < inst.game.r * (inst.game.r + 1) := by
      stride_omega
    rw [heq _ (by wram_omega) (by wram_omega)]
    exact h.rhs_le k

/-! ## Stage 4 program and Word-RAM realization -/

private structure BareissCellArgs where
  params : SSGParams
  col : ℕ
  row : ℕ
  piv : ℕ
  det : ℕ

private word_enc_structure bareissCellArgsWords : BareissCellArgs where
  params : ssgParamsWords, col : wordWords, row : wordWords, piv : wordWords, det : wordWords

private instance : WordEncoding BareissCellArgs := ⟨8, bareissCellArgsWords⟩

private structure BareissRowArgs where
  params : SSGParams
  col : ℕ
  piv : ℕ
  det : ℕ

private word_enc_structure bareissRowArgsWords : BareissRowArgs where
  params : ssgParamsWords, col : wordWords, piv : wordWords, det : wordWords

private instance : WordEncoding BareissRowArgs := ⟨7, bareissRowArgsWords⟩

private structure BareissColState where
  col : ℕ
  det : ℕ

private word_enc_structure bareissColStateWords : BareissColState where
  col : wordWords, det : wordWords

private instance : WordEncoding BareissColState := ⟨2, bareissColStateWords⟩

private def bareissCellStep (d : BareissCellArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let c := d.1.col
  let i := d.1.row
  let piv := d.1.piv
  let det := d.1.det
  let j := d.2
  let idx := i * (p.r + 1) + j
  let sa ← Memory.read (matSignBase p + idx)
  let ma ← Memory.read (matMagBase p + idx)
  if i = c then
    Memory.write (nextSignBase p + idx) sa
    Memory.write (nextMagBase p + idx) ma
  else
    let sb ← Memory.read (matSignBase p + (i * (p.r + 1) + c))
    let mb ← Memory.read (matMagBase p + (i * (p.r + 1) + c))
    let sc ← Memory.read (matSignBase p + (c * (p.r + 1) + j))
    let mc ← Memory.read (matMagBase p + (c * (p.r + 1) + j))
    let p1 := piv * ma
    let p2 := mb * mc
    let s2 := if sb = sc then 1 else 0
    if sa = s2 then
      let q := (p1 + p2) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else sa)
      Memory.write (nextMagBase p + idx) q
    else if p2 ≤ p1 then
      let q := (p1 - p2) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else sa)
      Memory.write (nextMagBase p + idx) q
    else
      let q := (p2 - p1) / det
      Memory.write (nextSignBase p + idx) (if q = 0 then 0 else s2)
      Memory.write (nextMagBase p + idx) q
  pure (j + 1)

private def bareissRowStep (d : BareissRowArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let c := d.1.col
  let piv := d.1.piv
  let det := d.1.det
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate bareissCellStep ⟨p, c, i, piv, det⟩ (p.r + 1) 0
  pure (i + 1)

private def copyNextStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let k := d.2
  let s ← Memory.read (nextSignBase p + k)
  let m ← Memory.read (nextMagBase p + k)
  Memory.write (matSignBase p + k) s
  Memory.write (matMagBase p + k) m
  pure (k + 1)

private def bareissColStep (d : SSGParams × BareissColState) : Memory.Prog BareissColState := do
  let p := d.1
  let c := d.2.col
  let det := d.2.det
  let piv ← Memory.read (matMagBase p + (c * (p.r + 1) + c))
  let _ ← iterate bareissRowStep ⟨p, c, piv, det⟩ p.r 0
  let _ ← iterate copyNextStep p (p.r * (p.r + 1)) 0
  pure ⟨c + 1, piv⟩

/-- Stage 4 Word-RAM subroutine: executes `r` columns of no-pivot sign-magnitude Bareiss
elimination and returns the final positive pivot determinant. -/
def bareissElimProg (p : SSGParams) : Memory.Prog ℕ := do
  let res ← iterate bareissColStep p p.r ⟨0, 1⟩
  pure res.det

private structure BareissCellSafe (w : ℕ) (d : BareissCellArgs × ℕ) (s : Memory.State) :
    Prop where
  base : ssgBaseSafe w d.1.params s
  col_lt : d.1.col < d.1.params.r
  row_lt : d.1.row < d.1.params.r
  j_le : d.2 ≤ d.1.params.r
  det_pos : 0 < d.1.det
  piv_le : d.1.piv ≤ 2 ^ d.1.params.r
  mag_a_le : s.mem (matMagBase d.1.params + (d.1.row * (d.1.params.r + 1) + d.2)) ≤
    2 ^ d.1.params.r
  mag_b_le : s.mem (matMagBase d.1.params + (d.1.row * (d.1.params.r + 1) + d.1.col)) ≤
    2 ^ d.1.params.r
  mag_c_le : s.mem (matMagBase d.1.params + (d.1.col * (d.1.params.r + 1) + d.2)) ≤
    2 ^ d.1.params.r

private structure CopyNextSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  idx_lt : d.2 < d.1.r * (d.1.r + 1)

private structure BareissRowSafe (w : ℕ) (d : BareissRowArgs × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1.params s
  col_lt : d.1.col < d.1.params.r
  row_lt : d.2 < d.1.params.r
  cell_safe :
    iterationSafe bareissCellStep BareissCellSafe w
      ⟨d.1.params, d.1.col, d.2, d.1.piv, d.1.det⟩ (d.1.params.r + 1) 0 s

private structure BareissColSafe (w : ℕ) (d : SSGParams × BareissColState)
    (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  col_lt : d.2.col < d.1.r
  row_safe :
    let piv := s.mem (matMagBase d.1 + (d.2.col * (d.1.r + 1) + d.2.col))
    iterationSafe bareissRowStep BareissRowSafe w ⟨d.1, d.2.col, piv, d.2.det⟩ d.1.r 0 s
  copy_safe :
    let piv := s.mem (matMagBase d.1 + (d.2.col * (d.1.r + 1) + d.2.col))
    let s1 :=
      (Memory.spec 0).clientState s (iterate bareissRowStep ⟨d.1, d.2.col, piv, d.2.det⟩ d.1.r 0)
    iterationSafe copyNextStep CopyNextSafe w d.1 (d.1.r * (d.1.r + 1)) 0 s1

private structure BareissElimSafeRep (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop where
  base : ssgBaseSafe w p s
  cols_safe : iterationSafe bareissColStep BareissColSafe w p p.r ⟨0, 1⟩ s

/-- Word-width and address safety precondition for `bareissElimProg`. -/
def BareissElimSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  BareissElimSafeRep w p s

private theorem prod_add_prod_le_two_pow {r a b c d : ℕ}
    (ha : a ≤ 2 ^ r) (hb : b ≤ 2 ^ r) (hc : c ≤ 2 ^ r) (hd : d ≤ 2 ^ r) :
    a * b + c * d ≤ 2 ^ (2 * r + 3) := by
  have hsq : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
    rw [← pow_add, two_mul]
  have h1 : a * b ≤ 2 ^ (2 * r) := (Nat.mul_le_mul ha hb).trans_eq hsq
  have h2 : c * d ≤ 2 ^ (2 * r) := (Nat.mul_le_mul hc hd).trans_eq hsq
  stride_omega

private theorem realizes_bareissCellStep :
    Realizes .exact bareissCellStep WordEncoding.encode WordEncoding.encode
      BareissCellSafe (fun _ _ => 0) := by
  unfold bareissCellStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, _⟩, hc, hi, hj, hdet, hpiv, hma, hmb, hmc⟩ := h
    first
    | omega
    | exact hw.of_le (by stride_omega)
    | exact hwpow.of_le (by
        have hsum := prod_add_prod_le_two_pow hpiv hma hmb hmc
        omega)

private theorem realizes_copyNextStep :
    Realizes .exact copyNextStep WordEncoding.encode WordEncoding.encode
      CopyNextSafe (fun _ _ => 0) := by
  unfold copyNextStep
  realize
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hk⟩ := h
    exact hw.of_le (by wram_omega)

private theorem realizes_bareissRowStep :
    Realizes .exact bareissRowStep WordEncoding.encode WordEncoding.encode
      BareissRowSafe (fun _ _ => 0) := by
  unfold bareissRowStep
  realize [realizes_bareissCellStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hc, hi, hiter⟩ := h
    first
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

private theorem realizes_bareissColStep :
    Realizes .exact bareissColStep WordEncoding.encode WordEncoding.encode
      BareissColSafe (fun _ _ => 0) := by
  unfold bareissColStep
  realize [realizes_bareissRowStep, realizes_copyNextStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hc, h1, h2⟩ := h
    first
    | exact iterationSafe_imp h1 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by stride_omega)

/-- `Basis.exact` realization certificate for `bareissElimProg`. -/
theorem realizes_bareissElimProg :
    Realizes .exact bareissElimProg WordEncoding.encode WordEncoding.encode
      BareissElimSafe (fun _ _ => 0) := by
  unfold bareissElimProg
  realize [realizes_bareissColStep]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hcols⟩ := h
    first
    | exact hcols
    | exact hw.of_le (by wram_omega)

/-! ## Pure Bareiss step algebra and sign-magnitude cell exactness -/

private abbrev activeBareiss (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (c : ℕ) :
    Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols
    (halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)) c

private abbrev NextCanonSM (p : SSGParams) (f : Fin p.r → Fin (p.r + 1) → ℤ)
    (s : Memory.State) : Prop :=
  ∀ (a : Fin p.r) (b : Fin (p.r + 1)),
    IsCanonSM (s.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
      (s.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (f a b)

private structure BareissStepEq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)
    (c : ℕ) : Prop where
  pivotDet_eq :
    (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) (c + 1)).pivotDet =
      (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry c c
  entry_eq : ∀ (i : Fin r) (j : Fin (r + 1)),
    (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) (c + 1)).table.entry i.val j.val =
      if i.val = c then
        (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry i.val j.val
      else
        ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry c c *
            (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry
              i.val j.val -
          (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry i.val c *
            (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry c j.val) /
          (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).pivotDet
  dvd_update : ∀ (i : Fin r), i.val ≠ c → ∀ (j : Fin (r + 1)),
    (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).pivotDet ∣
      ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry c c *
          (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry i.val j.val -
        (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry i.val c *
          (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) c).table.entry c j.val)

private theorem signedBareiss_cell_eq {sa ma sb mb sc mc piv det : ℕ} {a b c' : ℤ}
    (ha : IsCanonSM sa ma a) (hb : IsCanonSM sb mb b) (hc : IsCanonSM sc mc c')
    (hdet : 0 < det) (hdvd : (det : ℤ) ∣ ((piv : ℤ) * a - b * c')) :
    IsCanonSM (signedBareissCell piv det sa ma sb mb sc mc).1
      (signedBareissCell piv det sa ma sb mb sc mc).2
      (((piv : ℤ) * a - b * c') / (det : ℤ)) := by
  obtain ⟨hsa, _, hda⟩ := ha
  obtain ⟨hsb, _, hdb⟩ := hb
  obtain ⟨hsc, _, hdc⟩ := hc
  subst hda hdb hdc
  obtain ⟨hdec, hsg, hzero⟩ := decodeSM_signedBareissCell hdet hsa hsb hsc hdvd
  exact ⟨hsg, fun h1 => Nat.pos_of_ne_zero fun h0 => by
    have := hzero h0
    omega, hdec⟩

private theorem mmatrix_bareiss_step_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2)
    {c : ℕ} (hc : c < r) :
    BareissStepEq A b c := by
  let T := halfAvgSystemTable A b
  let M := halfAvgSystemMatrix A b
  have hc_le : c ≤ r := Nat.le_of_lt hc
  have hspec := bareissElimCols_halfAvgSystemTable hA hb0 hb1 hc_le
  have hnb := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).stage c hc_le
  set st := Cslib.LinearAlgebra.bareissElimCols T c
  have hcc_ne : st.table.entry c c ≠ 0 := by
    have h1 : 1 ≤ st.table.entry c c := hnb.diag_pos ⟨c, hc⟩ le_rfl
    omega
  have hfind : Cslib.LinearAlgebra.findPivotRow st c = some c :=
    findPivotRow_range_eq_some (hspec.numRows_eq.symm ▸ hc) hspec.pivotRows_eq hcc_ne
  have hstep : Cslib.LinearAlgebra.bareissElimCols T (c + 1) =
      Cslib.LinearAlgebra.bareissStep st c := by
    simp [Cslib.LinearAlgebra.bareissElimCols, st, List.range_succ]
  refine ⟨by
      rw [hstep]
      simp only [Cslib.LinearAlgebra.bareissStep, hfind]
      rfl,
    fun i j => ?_, fun i hi j => ?_⟩
  · -- One column step updates non-pivot rows via the Sylvester/Bareiss formula.
    rw [hstep]
    simp only [Cslib.LinearAlgebra.bareissStep, hfind]
    rw [Cslib.RowTable.entry_tabulate_of_lt _
      (by
        rw [hspec.numRows_eq]
        exact i.isLt)
      (by
        rw [hspec.numCols_eq]
        exact j.isLt)]
    by_cases hic : i.val = c
    · simp [hic, st, T]
    · simp [hic, st, T]
  · -- Exact divisibility by `st.pivotDet` follows from the Sylvester determinant identity.
    let S : Fin c → Fin r := Fin.castLE hc_le
    let C : Fin c → Fin (r + 1) := Fin.castLE (Nat.le_trans hc_le (Nat.le_succ r))
    have hΔ : Matrix.pivotDet M S C ≠ 0 := by
      have h1 : 1 ≤ st.pivotDet := hnb.pivotDet_pos
      rw [← hspec.pivotDet_eq]
      omega
    have hΔ' : Matrix.bareissMatrix M S C ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩ ≠ 0 := by
      rwa [← hspec.entry_eq ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩]
    have hp_notMem : ∀ a : Fin c, S a ≠ ⟨c, hc⟩ := fun a ha => by
      have : a.val = c := by simpa [S] using congrArg Fin.val ha
      omega
    have hi_ne : i ≠ ⟨c, hc⟩ := fun h => hi (congrArg Fin.val h)
    have hmul := (Matrix.pivotDet_mul_bareissMatrix_snoc_int M hΔ hp_notMem
      ⟨c, Nat.lt_succ_of_lt hc⟩ hΔ' i j).2 hi_ne
    rw [← hspec.pivotDet_eq, ← hspec.entry_eq ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩,
      ← hspec.entry_eq i j, ← hspec.entry_eq i ⟨c, Nat.lt_succ_of_lt hc⟩,
      ← hspec.entry_eq ⟨c, hc⟩ j] at hmul
    exact ⟨_, hmul.symm⟩

private theorem bareiss_entry_natAbs_le {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {c : ℕ} (hc : c ≤ G.r) (a : Fin G.r) (b : Fin (G.r + 1)) :
    ((activeBareiss G π c).table.entry a.val b.val).natAbs ≤ 2 ^ G.r := by
  have hA := G.permActiveMatrix_isHalfAvgAbsorbing π
  have h2 :=
    ((mmatrix_bareiss_nopivot_bound hA.absorbing hA.rhs_nonneg hA.rowSum_add_rhs_le).stage c
      hc).abs_le a b
  have : (((activeBareiss G π c).table.entry a.val b.val).natAbs : ℤ) ≤ (2 : ℤ) ^ G.r := by
    rw [Int.natCast_natAbs]
    exact h2
  exact_mod_cast this

/-! ## Stage 4 loop specifications and `O((r + 1)^3)` cost -/

section ElimSpecs

variable {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}

private theorem bareissCellStep_spec {c piv det : ℕ} {t2 : Memory.State}
    (hc : c < inst.game.r) (i : Fin inst.game.r) (j : Fin (inst.game.r + 1))
    (ht2_base : ssgBaseSafe w (pInst inst) t2) (hdet_pos : 0 < det)
    (hdet_eq : (det : ℤ) = (activeBareiss inst.game π c).pivotDet)
    (hpiv_le : piv ≤ 2 ^ inst.game.r)
    (hpiv_eq : (piv : ℤ) = (activeBareiss inst.game π c).table.entry c c)
    (hmat2 : MatCanonSM (pInst inst)
      (fun a b => (activeBareiss inst.game π c).table.entry a.val b.val) t2) :
    BareissCellSafe w (⟨pInst inst, c, i.val, piv, det⟩, j.val) t2 ∧
      Memory.FramedTriple w t2 (bareissCellStep (⟨pInst inst, c, i.val, piv, det⟩, j.val)) 8
        (Set.Ico (nextSignBase (pInst inst)) (metaBase (pInst inst)))
        fun jj t3 => jj = j.val + 1 ∧
          IsCanonSM (t3.mem (nextSignBase (pInst inst) + (i.val * ((pInst inst).r + 1) + j.val)))
            (t3.mem (nextMagBase (pInst inst) + (i.val * ((pInst inst).r + 1) + j.val)))
            ((activeBareiss inst.game π (c + 1)).table.entry i.val j.val) ∧
          ∀ a, a ≠ nextSignBase (pInst inst) + (i.val * ((pInst inst).r + 1) + j.val) →
            a ≠ nextMagBase (pInst inst) + (i.val * ((pInst inst).r + 1) + j.val) →
            t3.mem a = t2.mem a := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hi : i.val < p.r := i.isLt
  have hj : j.val < p.r + 1 := j.isLt
  have ⟨hw, hwpow, _, _, hfr_t2⟩ := ht2_base
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  let bSt := activeBareiss inst.game π c
  let bSt' := activeBareiss inst.game π (c + 1)
  have hstep_c := mmatrix_bareiss_step_eq hA_props.absorbing hA_props.rhs_nonneg
    hA_props.rowSum_add_rhs_le hc
  -- Bound the three matrix operands read by `bareissCellStep`.
  have hcell_le (a : Fin inst.game.r) (b : Fin (inst.game.r + 1)) :
      t2.mem (matMagBase p + (a.val * (p.r + 1) + b.val)) ≤ 2 ^ p.r :=
    (hmat2 a b).natAbs_eq.symm ▸ bareiss_entry_natAbs_le (Nat.le_of_lt hc) a b
  have hmul_ij : i.val * (p.r + 1) + j.val < p.r * (p.r + 1) := by stride_omega
  have hmul_ic : i.val * (p.r + 1) + c < p.r * (p.r + 1) := by stride_omega
  have hmul_cj : c * (p.r + 1) + j.val < p.r * (p.r + 1) := by stride_omega
  have hma_le := hcell_le i j
  have hmb_le := hcell_le i ⟨c, Nat.lt_succ_of_lt hc⟩
  have hmc_le := hcell_le ⟨c, hc⟩ j
  have hsm_a : IsCanonSM (t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
      (t2.mem (matMagBase p + (i.val * (p.r + 1) + j.val))) (bSt.table.entry i.val j.val) :=
    hmat2 i j
  have hsa_le1 : t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) ≤ 1 := by
    rcases hsm_a.sign_bits with h | h <;> omega
  let p1 := piv * t2.mem (matMagBase p + (i.val * (p.r + 1) + j.val))
  let p2 := t2.mem (matMagBase p + (i.val * (p.r + 1) + c)) *
    t2.mem (matMagBase p + (c * (p.r + 1) + j.val))
  let s2 := if t2.mem (matSignBase p + (i.val * (p.r + 1) + c)) =
    t2.mem (matSignBase p + (c * (p.r + 1) + j.val)) then 1 else 0
  have hp12_le : p1 + p2 ≤ 2 ^ (2 * p.r + 3) :=
    prod_add_prod_le_two_pow hpiv_le hma_le hmb_le hmc_le
  refine ⟨⟨ht2_base, hc, hi, Nat.le_of_lt_succ hj, hdet_pos, hpiv_le, hma_le, hmb_le, hmc_le⟩, ?_⟩
  have hfq (x : ℕ) (hx : x ≤ 2 ^ (2 * p.r + 3)) : Fits w (x / det) :=
    hwpow.of_le ((Nat.div_le_self _ _).trans hx)
  have hfs (s : ℕ) (hs : s ≤ 1) : Fits w s := hw.of_le (by wram_omega)
  have hpost {s' m' : ℕ} (hsm' : IsCanonSM s' m' (bSt'.table.entry i.val j.val)) :
      let m := Function.update
        (Function.update t2.mem (nextSignBase p + (i.val * (p.r + 1) + j.val)) s')
        (nextMagBase p + (i.val * (p.r + 1) + j.val)) m'
      j.val + 1 = j.val + 1 ∧
      IsCanonSM (m (nextSignBase p + (i.val * (p.r + 1) + j.val)))
        (m (nextMagBase p + (i.val * (p.r + 1) + j.val))) (bSt'.table.entry i.val j.val) ∧
      ∀ a, a ≠ nextSignBase p + (i.val * (p.r + 1) + j.val) →
        a ≠ nextMagBase p + (i.val * (p.r + 1) + j.val) → m a = t2.mem a :=
    ⟨rfl, by
      update_simp
      exact hsm',
      fun a ha1 ha2 => by update_simp⟩
  unfold bareissCellStep
  by_cases hic : i.val = c
  · -- Pivot row `i = c`: copy `(sa, ma)` unchanged to `next`.
    have hfit_sa := hfs _ hsa_le1
    have hfit_ma : Fits w (t2.mem (matMagBase p + (i.val * (p.r + 1) + j.val))) :=
      hwpow.of_le (by stride_omega)
    have hcond : (i.val = c) = True := propext ⟨fun _ => trivial, fun _ => hic⟩
    framed_triple [hcond]
    exact hpost ((by simpa [hic] using hstep_c.entry_eq i j :
      bSt'.table.entry i.val j.val = bSt.table.entry i.val j.val).symm ▸ hsm_a)
  · -- Non-pivot row `i ≠ c`: match the three sign-magnitude branches of `signedBareissCell`.
    have hcell_sm := (by simpa [hic, ← hdet_eq, ← hpiv_eq] using hstep_c.entry_eq i j :
      bSt'.table.entry i.val j.val = _).symm ▸
      signedBareiss_cell_eq hsm_a (hmat2 i ⟨c, Nat.lt_succ_of_lt hc⟩) (hmat2 ⟨c, hc⟩ j)
        hdet_pos (hdet_eq ▸ hpiv_eq ▸ hstep_c.dvd_update i hic j)
    dsimp only [signedBareissCell] at hcell_sm
    change IsCanonSM (if t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) = s2 then
        (if (p1 + p2) / det = 0 then 0 else t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)),
          (p1 + p2) / det)
      else if p2 ≤ p1 then
        (if (p1 - p2) / det = 0 then 0 else t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)),
          (p1 - p2) / det)
      else (if (p2 - p1) / det = 0 then 0 else s2, (p2 - p1) / det)).1 _ _ at hcell_sm
    by_cases h1 : t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) = s2
    · rw [ite_eq_left h1] at hcell_sm
      have hfit_q := hfq _ hp12_le
      have hfit_s := hfs _ (by
        split_ifs <;> omega :
        (if (p1 + p2) / det = 0 then 0
          else t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val))) ≤ 1)
      have hcond1 : (t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val)) = s2) = True :=
        propext ⟨fun _ => trivial, fun _ => h1⟩
      framed_triple [hic, hcond1]
      exact hpost hcell_sm
    · rw [ite_eq_right h1] at hcell_sm
      by_cases h2 : p2 ≤ p1
      · rw [ite_eq_left h2] at hcell_sm
        have hfit_q := hfq _ (by omega : p1 - p2 ≤ 2 ^ (2 * p.r + 3))
        have hfit_s := hfs _ (by
          split_ifs <;> omega :
          (if (p1 - p2) / det = 0 then 0
            else t2.mem (matSignBase p + (i.val * (p.r + 1) + j.val))) ≤ 1)
        framed_triple [hic, h1, h2]
        exact hpost hcell_sm
      · rw [ite_eq_right h2] at hcell_sm
        have hfit_q := hfq _ (by omega : p2 - p1 ≤ 2 ^ (2 * p.r + 3))
        have hfit_s := hfs _ (by
          dsimp only [s2]
          split_ifs <;> omega :
          (if (p2 - p1) / det = 0 then 0 else s2) ≤ 1)
        framed_triple [hic, h1, h2]
        exact hpost hcell_sm

private theorem bareissRowInner_spec {c piv det : ℕ} {t1 : Memory.State}
    (hc : c < inst.game.r) (i : Fin inst.game.r)
    (ht1_base : ssgBaseSafe w (pInst inst) t1) (hdet_pos : 0 < det)
    (hdet_eq : (det : ℤ) = (activeBareiss inst.game π c).pivotDet)
    (hpiv_le : piv ≤ 2 ^ inst.game.r)
    (hpiv_eq : (piv : ℤ) = (activeBareiss inst.game π c).table.entry c c)
    (hmat1 : MatCanonSM (pInst inst)
      (fun a b => (activeBareiss inst.game π c).table.entry a.val b.val) t1)
    (hprev : ∀ a : Fin inst.game.r, a.val < i.val → ∀ b : Fin (inst.game.r + 1),
      IsCanonSM (t1.mem (nextSignBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        (t1.mem (nextMagBase (pInst inst) + (a.val * (inst.game.r + 1) + b.val)))
        ((activeBareiss inst.game π (c + 1)).table.entry a.val b.val)) :
    iterationSafe bareissCellStep BareissCellSafe w
        ⟨pInst inst, c, i.val, piv, det⟩ ((pInst inst).r + 1) 0 t1 ∧
      Memory.FramedTriple w t1
        (iterate bareissCellStep ⟨pInst inst, c, i.val, piv, det⟩ ((pInst inst).r + 1) 0)
        (8 * ((pInst inst).r + 1)) (Set.Ico (nextSignBase (pInst inst)) (metaBase (pInst inst)))
        fun _ t2 => ∀ a : Fin inst.game.r, a.val < i.val + 1 → ∀ b : Fin (inst.game.r + 1),
          IsCanonSM (t2.mem (nextSignBase (pInst inst) + (a.val * ((pInst inst).r + 1) + b.val)))
            (t2.mem (nextMagBase (pInst inst) + (a.val * ((pInst inst).r + 1) + b.val)))
            ((activeBareiss inst.game π (c + 1)).table.entry a.val b.val) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hi : i.val < p.r := i.isLt
  let bSt' := activeBareiss inst.game π (c + 1)
  have ⟨_, _, _, _, hfr_t1⟩ := ht1_base
  exact Memory.FramedTriple.iterate
    (fun j jj t2 => jj = j ∧
      (∀ a : Fin inst.game.r, a.val < i.val → ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t2.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
          (t2.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val)) ∧
      (∀ b : Fin (inst.game.r + 1), b.val < j →
        IsCanonSM (t2.mem (nextSignBase p + (i.val * (p.r + 1) + b.val)))
          (t2.mem (nextMagBase p + (i.val * (p.r + 1) + b.val))) (bSt'.table.entry i.val b.val)))
    ⟨rfl, hprev, fun _ h => by omega⟩
    (fun j hj jj t2 ⟨hjj, hprev2, hcur2⟩ hmod2 => by
      subst jj
      have ht2_base := ssgBaseSafe_of_modifies ht1_base hmod2
      have hmat2 := hmat1.of_modifies hfr_t1 hmod2 fun _ hm =>
        Or.inr (by
          have := (Set.mem_Ico.mp hm).1
          wram_omega)
      have hstep :=
        bareissCellStep_spec hc i ⟨j, hj⟩ ht2_base hdet_pos hdet_eq hpiv_le hpiv_eq hmat2
      have hmul_ij : i.val * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
      refine ⟨hstep.1, hstep.2.mono le_rfl fun jj t3 ⟨hjj', hsm', hoth⟩ => ?_⟩
      change ∀ a, a ≠ nextSignBase p + (i.val * (p.r + 1) + j) →
        a ≠ nextMagBase p + (i.val * (p.r + 1) + j) → t3.mem a = t2.mem a at hoth
      refine ⟨hjj', fun a ha b => ?_, fun b hb => ?_⟩
      · have hne : a.val * (p.r + 1) + b.val ≠ i.val * (p.r + 1) + j := fun h => by
          have ha_eq := (List.fin_mul_add_inj (x₁ := a) (x₂ := i) (y₁ := b) (y₂ := ⟨j, hj⟩)).mp h
          have : a.val = i.val := congrArg Fin.val ha_eq.1
          omega
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        rw [hoth _ (by omega) (by stride_omega), hoth _ (by stride_omega) (by omega)]
        exact hprev2 a ha b
      · by_cases hbj : b.val = j
        · exact hbj.symm ▸ hsm'
        · have hb_lt := b.isLt
          rw [hoth _ (by omega) (by stride_omega), hoth _ (by stride_omega) (by omega)]
          exact hcur2 b (by omega))
    (fun _ t2 ⟨_, hprev2, hcur2⟩ _ a ha b => by
      by_cases hai : a.val = i.val
      · exact hai.symm ▸ hcur2 b b.isLt
      · exact hprev2 a (by omega) b)

private theorem bareissRowSteps_spec {c : ℕ} {t : Memory.State} (hc : c < inst.game.r)
    (ht_base : ssgBaseSafe w (pInst inst) t)
    (hmat : MatCanonSM (pInst inst)
      (fun i j => (activeBareiss inst.game π c).table.entry i.val j.val) t) :
    iterationSafe bareissRowStep BareissRowSafe w
        ⟨pInst inst, c, t.mem (matMagBase (pInst inst) + (c * ((pInst inst).r + 1) + c)),
          (activeBareiss inst.game π c).pivotDet.toNat⟩ (pInst inst).r 0 t ∧
      Memory.FramedTriple w t
        (iterate bareissRowStep
          ⟨pInst inst, c, t.mem (matMagBase (pInst inst) + (c * ((pInst inst).r + 1) + c)),
            (activeBareiss inst.game π c).pivotDet.toNat⟩ (pInst inst).r 0)
        ((1 + 8 * ((pInst inst).r + 1)) * (pInst inst).r)
        (Set.Ico (nextSignBase (pInst inst)) (metaBase (pInst inst)))
        fun _ t1 => NextCanonSM (pInst inst)
          (fun a b => (activeBareiss inst.game π (c + 1)).table.entry a.val b.val) t1 := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨_, _, _, _, hfr_t⟩ := ht_base
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  let bSt := activeBareiss inst.game π c
  let bSt' := activeBareiss inst.game π (c + 1)
  have hbnd_c := (mmatrix_bareiss_nopivot_bound hA_props.absorbing hA_props.rhs_nonneg
    hA_props.rowSum_add_rhs_le).stage c (Nat.le_of_lt hc)
  let det := bSt.pivotDet.toNat
  have hdet1 : 1 ≤ bSt.pivotDet := hbnd_c.pivotDet_pos
  have hdet_pos : 0 < det := by omega
  have hdet_eq : (det : ℤ) = bSt.pivotDet := by omega
  let piv := t.mem (matMagBase p + (c * (p.r + 1) + c))
  have hcc_sm := hmat ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  have hpiv_eq : (piv : ℤ) = bSt.table.entry c c :=
    (hcc_sm.of_nonneg (by
      have hdiag := hbnd_c.diag_pos ⟨c, hc⟩ le_rfl
      dsimp only [bSt, activeBareiss] at hdiag ⊢
      omega)).2
  have hpiv_le : piv ≤ 2 ^ p.r := by
    change t.mem (matMagBase p + (c * (p.r + 1) + c)) ≤ 2 ^ p.r
    rw [hcc_sm.natAbs_eq]
    exact bareiss_entry_natAbs_le (Nat.le_of_lt hc) ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩
  exact Memory.FramedTriple.iterate
    (fun i idx t1 => idx = i ∧
      ∀ a : Fin inst.game.r, a.val < i → ∀ b : Fin (inst.game.r + 1),
        IsCanonSM (t1.mem (nextSignBase p + (a.val * (p.r + 1) + b.val)))
          (t1.mem (nextMagBase p + (a.val * (p.r + 1) + b.val))) (bSt'.table.entry a.val b.val))
    ⟨rfl, fun _ h => by omega⟩
    (fun i hi idx t1 ⟨hidx, hprev⟩ hmod1 => by
      subst idx
      have ht1_base := ssgBaseSafe_of_modifies ht_base hmod1
      have ⟨_, _, _, _, hfr_t1⟩ := ht1_base
      have hmat1 := hmat.of_modifies hfr_t hmod1 fun _ hm =>
        Or.inr (by
          have := (Set.mem_Ico.mp hm).1
          wram_omega)
      have hBCells :=
        bareissRowInner_spec hc ⟨i, hi⟩ ht1_base hdet_pos hdet_eq hpiv_le hpiv_eq hmat1 hprev
      obtain ⟨_, t2, _, _, hft_bc, -, hpost2⟩ := hBCells.2.exists_eq
      refine ⟨⟨ht1_base, hc, hi, hBCells.1⟩, ?_⟩
      unfold bareissRowStep
      framed_triple)
    (fun _ t1 ⟨_, hpost⟩ _ a b => hpost a a.isLt b)

private theorem copyNextLoop_spec {c : ℕ} {tNext : Memory.State} (hc : c < inst.game.r)
    (htNext_base : ssgBaseSafe w (pInst inst) tNext)
    (htNext_post : NextCanonSM (pInst inst)
      (fun a b => (activeBareiss inst.game π (c + 1)).table.entry a.val b.val) tNext) :
    iterationSafe copyNextStep CopyNextSafe w (pInst inst) ((pInst inst).r * ((pInst inst).r + 1))
        0 tNext ∧
      Memory.FramedTriple w tNext
        (iterate copyNextStep (pInst inst) ((pInst inst).r * ((pInst inst).r + 1)) 0)
        (4 * ((pInst inst).r * ((pInst inst).r + 1)))
        (Set.Ico (matSignBase (pInst inst)) (nextSignBase (pInst inst)))
        fun _ t2 => MatCanonSM (pInst inst)
          (fun a b => (activeBareiss inst.game π (c + 1)).table.entry a.val b.val) t2 := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, hwpow, _, _, hfr_tn⟩ := htNext_base
  let bSt' := activeBareiss inst.game π (c + 1)
  exact Memory.FramedTriple.iterate
    (fun k idx t2 => idx = k ∧
      ∀ q < k, t2.mem (matSignBase p + q) = tNext.mem (nextSignBase p + q) ∧
        t2.mem (matMagBase p + q) = tNext.mem (nextMagBase p + q))
    ⟨rfl, fun _ h => by omega⟩
    (fun k hk idx t2 ⟨hidx, hcopied⟩ hmod2 => by
      subst idx
      have ht2_base := ssgBaseSafe_of_modifies htNext_base hmod2
      have ⟨_, _, _, _, hfr_t2⟩ := ht2_base
      have ha_lt : k / (p.r + 1) < inst.game.r := by stride_omega
      have hb_lt : k % (p.r + 1) < inst.game.r + 1 := by stride_omega
      have hdecomp : k / (p.r + 1) * (p.r + 1) + k % (p.r + 1) = k := by stride_omega
      have hnext_s_eq : t2.mem (nextSignBase p + k) = tNext.mem (nextSignBase p + k) :=
        mem_eq_of_modifies_Ico_ge hfr_tn hmod2 (by wram_omega) (by wram_omega)
      have hnext_m_eq : t2.mem (nextMagBase p + k) = tNext.mem (nextMagBase p + k) :=
        mem_eq_of_modifies_Ico_ge hfr_tn hmod2 (by wram_omega) (by wram_omega)
      have hsm_k : IsCanonSM (tNext.mem (nextSignBase p + k)) (tNext.mem (nextMagBase p + k))
          (bSt'.table.entry (k / (p.r + 1)) (k % (p.r + 1))) := by
        have h := htNext_post ⟨k / (p.r + 1), ha_lt⟩ ⟨k % (p.r + 1), hb_lt⟩
        change IsCanonSM (tNext.mem (nextSignBase p + (k / (p.r + 1) * (p.r + 1) + k % (p.r + 1))))
          (tNext.mem (nextMagBase p + (k / (p.r + 1) * (p.r + 1) + k % (p.r + 1))))
          (bSt'.table.entry (k / (p.r + 1)) (k % (p.r + 1))) at h
        rwa [hdecomp] at h
      have hm_fits : Fits w (t2.mem (nextMagBase p + k)) := by
        rw [hnext_m_eq, hsm_k.natAbs_eq]
        have hle : (bSt'.table.entry (k / (p.r + 1)) (k % (p.r + 1))).natAbs ≤ 2 ^ p.r :=
          bareiss_entry_natAbs_le (π := π) (Nat.succ_le_of_lt hc)
            ⟨k / (p.r + 1), ha_lt⟩ ⟨k % (p.r + 1), hb_lt⟩
        exact hwpow.of_le (by stride_omega)
      have hs_fits : Fits w (t2.mem (nextSignBase p + k)) := by
        rw [hnext_s_eq]
        rcases hsm_k.sign_bits with h | h
        · exact hw.of_le (by wram_omega)
        · exact hw.of_le (by wram_omega)
      refine ⟨⟨ht2_base, hk⟩, ?_⟩
      unfold copyNextStep
      framed_triple
      refine ⟨rfl, fun q hq => ?_⟩
      by_cases hqk : q = k
      · subst hqk
        update_simp
        exact ⟨hnext_s_eq, hnext_m_eq⟩
      · update_simp using hcopied q (by omega))
    (fun _ t2 ⟨_, hcopied⟩ _ a b => by
      have ha := a.isLt
      have hb := b.isLt
      obtain ⟨h1, h2⟩ := hcopied _ (by stride_omega : a.val * (p.r + 1) + b.val < p.r * (p.r + 1))
      rw [h1, h2]
      exact htNext_post a b)

private theorem bareissCols_post {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {res : BareissColState} {t : Memory.State}
    (hres : res = ⟨inst.game.r, (inst.game.permBareissState π).pivotDet.toNat⟩)
    (hmat : MatCanonSM (pInst inst)
      (fun i j => (inst.game.permBareissState π).table.entry i.val j.val) t) :
    BareissResultIntact inst π res.det t := by
  have hA := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  have hbnd_r := (mmatrix_bareiss_nopivot_bound hA.absorbing hA.rhs_nonneg
    hA.rowSum_add_rhs_le).stage inst.game.r le_rfl
  have hres2 : res.det = (inst.game.permBareissState π).pivotDet.toNat :=
    congrArg BareissColState.det hres
  have hdet1 : 1 ≤ (inst.game.permBareissState π).pivotDet := hbnd_r.pivotDet_pos
  have hdet2 : (inst.game.permBareissState π).pivotDet ≤ (2 : ℤ) ^ inst.game.r :=
    hbnd_r.pivotDet_le
  refine ⟨by omega, ?_, by omega, fun k => ?_, fun k => ?_⟩
  · have : ((res.det : ℕ) : ℤ) ≤ (2 : ℤ) ^ inst.game.r := by omega
    exact_mod_cast this
  · simpa only [Fin.val_last] using (hmat k (Fin.last inst.game.r)).of_nonneg (hbnd_r.rhs_nonneg k)
  · have h1 := (hmat k (Fin.last inst.game.r)).natAbs_eq
    simpa only [Fin.val_last] using
      h1 ▸ bareiss_entry_natAbs_le (π := π) le_rfl k (Fin.last inst.game.r)

/-- Functional and `O((r + 1) ^ 3)` memory-cost specification for `bareissElimProg`. -/
theorem bareissElimProg_spec {s3 : Memory.State}
    (hs3_base : ssgBaseSafe w (pInst inst) s3)
    (hs3_mat : MatCanonSM (pInst inst)
      (fun i j =>
        (halfAvgSystemTable (inst.game.permActiveMatrix π) (inst.game.permActiveRhs π)).entry
          i.val j.val) s3) :
    BareissElimSafe w (pInst inst) s3 ∧
      Memory.FramedTriple w s3 (bareissElimProg (pInst inst))
        ((1 + (pInst inst).r * (1 + 8 * ((pInst inst).r + 1)) +
          4 * ((pInst inst).r * ((pInst inst).r + 1))) * (pInst inst).r)
        (Set.Ico (matSignBase (pInst inst)) (metaBase (pInst inst)))
        fun det t => BareissResultIntact inst π det t := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hA_props := inst.game.permActiveMatrix_isHalfAvgAbsorbing π
  have hCols :
      iterationSafe bareissColStep BareissColSafe w p p.r ⟨0, 1⟩ s3 ∧
      Memory.FramedTriple w s3 (iterate bareissColStep p p.r ⟨0, 1⟩)
        ((1 + p.r * (1 + 8 * (p.r + 1)) + 4 * (p.r * (p.r + 1))) * p.r)
        (Set.Ico (matSignBase p) (metaBase p))
        fun res t => BareissResultIntact inst π res.det t :=
    Memory.FramedTriple.iterate
      (fun c st t =>
        st = ⟨c, (activeBareiss inst.game π c).pivotDet.toNat⟩ ∧
        MatCanonSM p (fun i j => (activeBareiss inst.game π c).table.entry i.val j.val) t)
      ⟨by simp [activeBareiss, Cslib.LinearAlgebra.bareissElimCols,
            Cslib.LinearAlgebra.bareissInit],
        fun i j => by
          simpa [activeBareiss, Cslib.LinearAlgebra.bareissElimCols,
            Cslib.LinearAlgebra.bareissInit] using hs3_mat i j⟩
      (fun c hc st t ⟨hst, hmat⟩ hmod => by
        subst hst
        have ht_base := ssgBaseSafe_of_modifies hs3_base hmod
        have ⟨_, _, _, _, hfr_t⟩ := ht_base
        let bSt := activeBareiss inst.game π c
        let bSt' := activeBareiss inst.game π (c + 1)
        have hbnd_c := (mmatrix_bareiss_nopivot_bound hA_props.absorbing hA_props.rhs_nonneg
          hA_props.rowSum_add_rhs_le).stage c (Nat.le_of_lt hc)
        have hstep_c := mmatrix_bareiss_step_eq hA_props.absorbing hA_props.rhs_nonneg
          hA_props.rowSum_add_rhs_le hc
        let piv := t.mem (matMagBase p + (c * (p.r + 1) + c))
        have hpiv_eq : (piv : ℤ) = bSt.table.entry c c :=
          ((hmat ⟨c, hc⟩ ⟨c, Nat.lt_succ_of_lt hc⟩).of_nonneg (by
            have hdiag := hbnd_c.diag_pos ⟨c, hc⟩ le_rfl
            dsimp only [bSt, activeBareiss] at hdiag ⊢
            omega)).2
        have hBRows := bareissRowSteps_spec hc ht_base hmat
        obtain ⟨_, tNext, _, htNext_st, hft_br, hbr_mod, hbr_post⟩ := hBRows.2.exists_eq
        have htNext_base := ssgBaseSafe_of_modifies ht_base hbr_mod
        have hCopy := copyNextLoop_spec hc htNext_base hbr_post
        obtain ⟨_, t2, _, _, hft_cp, -, hcp_post⟩ := hCopy.2.exists_eq
        have hmul_cc : c * (p.r + 1) + c < p.r * (p.r + 1) := by stride_omega
        refine ⟨?_, ?_⟩
        · refine ⟨ht_base, hc, hBRows.1, ?_⟩
          dsimp only
          rw [htNext_st]
          exact hCopy.1
        · unfold bareissColStep
          have hDetNext : (⟨c + 1, piv⟩ : BareissColState) = ⟨c + 1, bSt'.pivotDet.toNat⟩ := by
            have h1 : bSt'.pivotDet = bSt.table.entry c c := hstep_c.pivotDet_eq
            congr 1
            omega
          framed_triple
          dsimp only [p]
          rw [Nat.mul_comm (1 + 8 * (inst.game.r + 1)) inst.game.r]
          omega)
      (fun res t ⟨hres, hmat⟩ _ => bareissCols_post hres hmat)
  obtain ⟨res, t_fin, _, _, hft_cols, -, hpost⟩ := hCols.2.exists_eq
  refine ⟨⟨hs3_base, hCols.1⟩, ?_⟩
  unfold bareissElimProg
  framed_triple

end ElimSpecs

end Cslib.Algorithms.WordRAM.StochasticGame
