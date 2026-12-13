/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Phase2Attractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermEval
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 3a: Sign-Magnitude Matrix Representation and Initialization

Defines the canonical sign-magnitude integer encoding invariant (`IsCanonSM`), the row-major
matrix memory invariant (`MatCanonSM`), the raw reduced system entry (`rawPermEntry`), and Stage 1
(`buildMatProg`) of Phase 3 of the LP-free permutation-order Simple Stochastic Game solver:
initializing `[2I - A_π | b_π]` in `[matSignBase, nextSignBase)` and seeding initial active
reachability flags in `[reachBase, escBase)` in `O((r + 1) ^ 2)` Word-RAM operations.

## Main definitions

* `IsCanonSM`: canonical sign-magnitude representation (`sign ∈ {0, 1}`, zero uses sign `0`).
* `rawPermEntry`: entry `(i, j)` of the unreduced `[2I - A_π | b_π]` table for permutation `π`.
* `MatCanonSM`: memory invariant stating that `[matSignBase, nextSignBase)` holds a matrix in
  canonical sign-magnitude form.
* `buildMatProg`, `BuildMatSafe`: Stage 1 Word-RAM matrix-initialization program and safety
  precondition.

## Main results

* `IsCanonSM.natAbs_eq`, `IsCanonSM.of_nonneg`, `IsCanonSM.neg_iff`: sign-magnitude arithmetic
  characterizations shared across Phase 3 stages.
* `MatCanonSM.of_modifies`: frame preservation for `MatCanonSM` outside
  `[matSignBase, nextSignBase)`.
* `realizes_buildMatProg`: `Basis.exact` realization certificate for `buildMatProg`.
* `buildMatProg_spec`: functional correctness and `(2 * r + 20) * r` memory-cost bound for
  `buildMatProg`.

## Implementation notes

* All inner step programs (`zeroRowStep`, `decMatEntry`, `maybeDecMat`, `buildMatRowStep`),
  their structured argument records (`RowInitArgs`, `MatCellArgs`), their `Prop`-structure safety
  predicates, and their `realize` / `FramedTriple` lemmas remain `private`; only the Stage 1
  entry point `buildMatProg` and the shared sign-magnitude invariants are exported.
* Row-major index bounds and distinctness use `stride_omega` and `List.fin_mul_add_inj`, and
  `buildMatRowStep_spec` drives the `do`-block directly with `framed_triple`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-! ## Canonical sign-magnitude representation and matrix memory invariant -/

/-- Canonical sign-magnitude representation of an integer `z` (`sg ∈ {0, 1}`, `0` uses `sg = 0`). -/
structure IsCanonSM (sg mg : ℕ) (z : ℤ) : Prop where
  /-- The sign word is either `0` (nonnegative) or `1` (strictly negative). -/
  sign_bits : sg = 0 ∨ sg = 1
  /-- Negative sign implies a strictly positive magnitude (no `-0`). -/
  mag_pos : sg = 1 → 0 < mg
  /-- Decoding `(sg, mg)` recovers `z`. -/
  decode_eq : decodeSM sg mg = z

/-- Any natural number is canonically represented with sign `0`. -/
theorem IsCanonSM.ofNat (m : ℕ) : IsCanonSM 0 m (m : ℤ) where
  sign_bits := Or.inl rfl
  mag_pos h := absurd h (by decide)
  decode_eq := rfl

section CanonSM

variable {sg mg : ℕ} {z : ℤ}

/-- The magnitude of a canonical sign-magnitude representation equals `z.natAbs`. -/
theorem IsCanonSM.natAbs_eq (h : IsCanonSM sg mg z) : mg = z.natAbs := by
  obtain ⟨hsg, _, hdec⟩ := h
  subst hdec
  rcases hsg with rfl | rfl
  · simp [decodeSM]
  · simp [decodeSM]

/-- A canonical sign-magnitude representation of a nonnegative integer has sign `0`. -/
theorem IsCanonSM.of_nonneg (h : IsCanonSM sg mg z) (hz : 0 ≤ z) :
    sg = 0 ∧ (mg : ℤ) = z := by
  obtain ⟨hsg, hpos, hdec⟩ := h
  rcases hsg with rfl | rfl
  · exact ⟨rfl, by simpa [decodeSM] using hdec⟩
  · have hmg : 0 < mg := hpos rfl
    simp only [decodeSM, one_ne_zero, ↓reduceIte] at hdec
    omega

/-- A canonical sign-magnitude pair encodes a strictly negative integer iff `sg = 1 ∧ 0 < mg`. -/
theorem IsCanonSM.neg_iff (h : IsCanonSM sg mg z) : (sg = 1 ∧ 0 < mg) ↔ z < 0 := by
  obtain ⟨hsg, hpos, hdec⟩ := h
  subst hdec
  rcases hsg with rfl | rfl
  · simp [decodeSM]
  · simp [decodeSM, hpos rfl]

end CanonSM

/-- Unreduced `[2I - A_π | b_π]` table entry at row `i` and column `j` before zeroing inactive
rows and columns. -/
@[expose] def rawPermEntry (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) (j : Fin (G.r + 1)) : ℤ :=
  if hj : j.val < G.r then halfAvgMMatrix (G.permMatrix π) i ⟨j.val, hj⟩ else G.permRhs π i

/-- Memory invariant stating that the row-major matrix buffers `[matSignBase p, nextSignBase p)`
store the `r × (r + 1)` integer matrix `f` in canonical sign-magnitude representation. -/
@[expose] def MatCanonSM (p : SSGParams) (f : Fin p.r → Fin (p.r + 1) → ℤ)
    (s : Memory.State) : Prop :=
  ∀ (a : Fin p.r) (b : Fin (p.r + 1)),
    IsCanonSM (s.mem (matSignBase p + (a.val * (p.r + 1) + b.val)))
      (s.mem (matMagBase p + (a.val * (p.r + 1) + b.val))) (f a b)

/-- Frame preservation for `MatCanonSM` across modifications outside
`[matSignBase p, nextSignBase p)`. -/
theorem MatCanonSM.of_modifies {p : SSGParams} {S : Set ℕ} {s t : Memory.State}
    {f : Fin p.r → Fin (p.r + 1) → ℤ} (hfr : memEnd p ≤ s.frontier)
    (hmod : Memory.Modifies S s t)
    (hdisj : ∀ a ∈ S, a < matSignBase p ∨ nextSignBase p ≤ a)
    (hm : MatCanonSM p f s) :
    MatCanonSM p f t := by
  intro a b
  have ha := a.isLt
  have hb := b.isLt
  have hmul : a.val * (p.r + 1) + b.val < p.r * (p.r + 1) := by stride_omega
  have hmem_eq : ∀ addr, matSignBase p ≤ addr → addr < nextSignBase p → t.mem addr = s.mem addr :=
    fun addr hlo hhi =>
      hmod.2 addr (by wram_omega) fun hmem => by
        rcases hdisj addr hmem with h1 | h2
        · omega
        · omega
  rw [hmem_eq _ (by wram_omega) (by wram_omega), hmem_eq _ (by wram_omega) (by wram_omega)]
  exact hm a b

/-! ## Stage 1 program and Word-RAM realization -/

private structure RowInitArgs where
  params : SSGParams
  row : ℕ

private word_enc_structure rowInitArgsWords : RowInitArgs where
  params : ssgParamsWords, row : wordWords

private instance : WordEncoding RowInitArgs := ⟨5, rowInitArgsWords⟩

private structure MatCellArgs where
  params : SSGParams
  row : ℕ
  col : ℕ

private word_enc_structure matCellArgsWords : MatCellArgs where
  params : ssgParamsWords, row : wordWords, col : wordWords

private instance : WordEncoding MatCellArgs := ⟨6, matCellArgsWords⟩

private def zeroRowStep (d : RowInitArgs × ℕ) : Memory.Prog ℕ := do
  let p := d.1.params
  let i := d.1.row
  let j := d.2
  let idx := i * (p.r + 1) + j
  Memory.write (matSignBase p + idx) 0
  Memory.write (matMagBase p + idx) 0
  pure (j + 1)

private def decMatEntry (d : MatCellArgs) : Memory.Prog Unit := do
  let p := d.params
  let i := d.row
  let j := d.col
  let idx := i * (p.r + 1) + j
  let s ← Memory.read (matSignBase p + idx)
  let m ← Memory.read (matMagBase p + idx)
  if s = 0 then
    if m = 0 then
      Memory.write (matSignBase p + idx) 1
      Memory.write (matMagBase p + idx) 1
    else
      Memory.write (matMagBase p + idx) (m - 1)
  else
    Memory.write (matMagBase p + idx) (m + 1)

private def maybeDecMat (d : MatCellArgs) : Memory.Prog Unit := do
  let p := d.params
  let i := d.row
  let rk := d.col
  if 0 < rk ∧ rk ≤ p.r then
    decMatEntry ⟨p, i, rk - 1⟩

private def buildMatRowStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  let _ ← Memory.read 0
  let _ ← iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0
  Memory.write (matMagBase p + (i * (p.r + 1) + i)) 2
  let pi ← Memory.read (permBase p + i)
  let u ← Memory.read (randBase p + pi)
  let l ← Memory.read (avgLAddr p u)
  let r' ← Memory.read (avgRAddr p u)
  let rkl ← Memory.read (rankBase p + l)
  let rkr ← Memory.read (rankBase p + r')
  let mutRhs0 := if rkl = p.r + 1 then 1 else 0
  let mutRhs := mutRhs0 + (if rkr = p.r + 1 then 1 else 0)
  Memory.write (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs
  Memory.write (reachBase p + i) (if 0 < mutRhs then 1 else 0)
  maybeDecMat ⟨p, i, rkl⟩
  maybeDecMat ⟨p, i, rkr⟩
  pure (i + 1)

/-- Stage 1 Word-RAM subroutine: builds `[2I - A_π | b_π]` in canonical sign-magnitude form and
seeds `reach[i] = 1` iff `0 < permRhs π i`. -/
def buildMatProg (p : SSGParams) : Memory.Prog ℕ :=
  iterate buildMatRowStep p p.r 0

private structure ZeroRowSafe (w : ℕ) (d : RowInitArgs × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1.params s
  row_lt : d.1.row < d.1.params.r
  col_le : d.2 ≤ d.1.params.r

private structure DecMatEntrySafe (w : ℕ) (d : MatCellArgs) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.params s
  row_lt : d.row < d.params.r
  col_le : d.col ≤ d.params.r
  mag_le : s.mem (matMagBase d.params + (d.row * (d.params.r + 1) + d.col)) ≤ 2

private structure MaybeDecMatSafe (w : ℕ) (d : MatCellArgs) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.params s
  row_lt : d.row < d.params.r
  mag_le : 0 < d.col → d.col ≤ d.params.r →
    s.mem (matMagBase d.params + (d.row * (d.params.r + 1) + (d.col - 1))) ≤ 2

private structure BuildMatRowLookups (w : ℕ) (p : SSGParams) (i : ℕ) (s : Memory.State)
    (pi u l r' rkl rkr : ℕ) : Prop where
  pi_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (permBase p + i) = pi
  u_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (randBase p + pi) = u
  l_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (avgLAddr p u) = l
  r'_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (avgRAddr p u) = r'
  rkl_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (rankBase p + l) = rkl
  rkr_eq :
    (Function.update
      ((Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)).mem
      (matMagBase p + (i * (p.r + 1) + i)) 2) (rankBase p + r') = rkr
  pi_lt : pi < p.r
  u_lt : u < p.n
  l_lt : l < p.n
  r'_lt : r' < p.n
  rkl_le : rkl ≤ p.r + 1
  rkr_le : rkr ≤ p.r + 1
  dec1_safe :
    let s0 := (Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)
    let m1 := Function.update s0.mem (matMagBase p + (i * (p.r + 1) + i)) 2
    let mutRhs := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
    let s2 : Memory.State :=
      ⟨Function.update (Function.update m1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
        (reachBase p + i) (if 0 < mutRhs then 1 else 0), s0.frontier⟩
    MaybeDecMatSafe w ⟨p, i, rkl⟩ s2
  dec2_safe :
    let s0 := (Memory.spec 0).clientState s (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0)
    let m1 := Function.update s0.mem (matMagBase p + (i * (p.r + 1) + i)) 2
    let mutRhs := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
    let s2 : Memory.State :=
      ⟨Function.update (Function.update m1 (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
        (reachBase p + i) (if 0 < mutRhs then 1 else 0), s0.frontier⟩
    MaybeDecMatSafe w ⟨p, i, rkr⟩ ((Memory.spec 0).clientState s2 (maybeDecMat ⟨p, i, rkl⟩))

private structure BuildMatRowSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop where
  base : ssgBaseSafe w d.1 s
  row_lt : d.2 < d.1.r
  zero_safe : iterationSafe zeroRowStep ZeroRowSafe w ⟨d.1, d.2⟩ (d.1.r + 1) 0 s
  lookups : ∃ pi u l r' rkl rkr, BuildMatRowLookups w d.1 d.2 s pi u l r' rkl rkr

/-- Word-width and address safety precondition for `buildMatProg`. -/
def BuildMatSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  iterationSafe buildMatRowStep BuildMatRowSafe w p p.r 0 s

private theorem realizes_zeroRowStep :
    Realizes .exact zeroRowStep WordEncoding.encode WordEncoding.encode
      ZeroRowSafe (fun _ _ => 0) := by
  unfold zeroRowStep
  realize
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hj⟩ := h
    exact hw.of_le (by stride_omega)

private theorem realizes_decMatEntry :
    Realizes .exact decMatEntry WordEncoding.encode WordEncoding.encode
      DecMatEntrySafe (fun _ _ => 0) := by
  unfold decMatEntry
  realize
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hj, hm⟩ := h
    first
    | omega
    | exact hw.of_le (by stride_omega)

private theorem realizes_maybeDecMat :
    Realizes .exact maybeDecMat WordEncoding.encode WordEncoding.encode
      MaybeDecMatSafe (fun _ _ => 0) := by
  unfold maybeDecMat
  realize [realizes_decMatEntry]
  · obtain ⟨_, _, _⟩ := h
    omega
  · obtain ⟨hbase, hi, hm⟩ := h
    refine ⟨hbase, hi, ?_, hm (by omega) (by omega)⟩
    dsimp only
    omega

private theorem realizes_buildMatRowStep :
    Realizes .exact buildMatRowStep WordEncoding.encode WordEncoding.encode
      BuildMatRowSafe (fun _ _ => 0) := by
  unfold buildMatRowStep
  realize [realizes_zeroRowStep, realizes_maybeDecMat]
  all_goals
    obtain ⟨⟨hw, _, hrn, hsn, _⟩, hi, hzero, pi, u, l, r', rkl, rkr,
      ⟨hpi, hu, hl, hr', hrkl, hrkr, hpi_lt, hu_lt, hl_lt, hr_lt, hrkl_le, hrkr_le, hm1, hm2⟩⟩ := h
    dsimp only at hpi hu hl hr' hrkl hrkr hm1 hm2 ⊢
    try simp only [hpi, hu, hl, hr', hrkl, hrkr]
    first
    | exact hzero
    | exact hm1
    | exact hm2
    | omega
    | exact hw.of_le (by stride_omega)

/-- `Basis.exact` realization certificate for `buildMatProg`. -/
theorem realizes_buildMatProg :
    Realizes .exact buildMatProg WordEncoding.encode WordEncoding.encode
      BuildMatSafe (fun _ _ => 0) := by
  unfold buildMatProg
  realize [realizes_buildMatRowStep]
  exact h

/-! ## Stage 1 functional specification and `O((r + 1)^2)` cost -/

private theorem decMatEntry_spec {w : ℕ} {p : SSGParams} {i j : ℕ} {z : ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r) (hj : j ≤ p.r)
    (hsm : IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) z)
    (hm_le : s.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 2) :
    Memory.FramedTriple w s (decMatEntry ⟨p, i, j⟩) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j))) (z - 1) ∧
        t.mem (matMagBase p + (i * (p.r + 1) + j)) ≤ 3 ∧
        ∀ a, a ≠ matSignBase p + (i * (p.r + 1) + j) →
          a ≠ matMagBase p + (i * (p.r + 1) + j) → t.mem a = s.mem a := by
  obtain ⟨hw, _, hrn, hsn, hfr⟩ := hbase
  have hmul : i * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
  obtain ⟨hsg, hpos, hdec⟩ := hsm
  have hfit1 : Fits w 1 := hw.of_le (by wram_omega)
  have hfit_sub : Fits w (s.mem (matMagBase p + (i * (p.r + 1) + j)) - 1) :=
    hw.of_le (by wram_omega)
  have hfit_add : Fits w (s.mem (matMagBase p + (i * (p.r + 1) + j)) + 1) :=
    hw.of_le (by wram_omega)
  unfold decMatEntry
  -- Case split on current sign and zero-magnitude boundary.
  by_cases h0 : s.mem (matSignBase p + (i * (p.r + 1) + j)) = 0
  · rw [h0] at hdec
    simp only [decodeSM, ↓reduceIte] at hdec
    by_cases h1 : s.mem (matMagBase p + (i * (p.r + 1) + j)) = 0
    · framed_triple [h0, h1]
      refine ⟨⟨Or.inr (by update_simp), fun _ => ?_, ?_⟩, ?_, fun a ha1 ha2 => by update_simp⟩
      · update_simp
        omega
      · update_simp
        rw [h1] at hdec
        simp only [decodeSM, one_ne_zero, ↓reduceIte]
        omega
      · update_simp
        omega
    · framed_triple [h0, h1]
      refine ⟨⟨Or.inl ?_, fun h => ?_, ?_⟩, ?_, fun a _ ha2 => by update_simp⟩
      · update_simp
        exact h0
      · update_simp at h
        omega
      · update_simp
        simp only [h0, decodeSM, ↓reduceIte]
        omega
      · update_simp
        omega
  · have hsg1 : s.mem (matSignBase p + (i * (p.r + 1) + j)) = 1 := hsg.resolve_left h0
    rw [hsg1] at hdec
    simp only [decodeSM, one_ne_zero, ↓reduceIte] at hdec
    framed_triple [h0]
    refine ⟨⟨Or.inr ?_, fun _ => ?_, ?_⟩, ?_, fun a _ ha2 => by update_simp⟩
    · update_simp
      exact hsg1
    · update_simp
      omega
    · update_simp
      simp only [hsg1, decodeSM, one_ne_zero, ↓reduceIte]
      omega
    · update_simp
      omega

private theorem maybeDecMat_spec {w : ℕ} {p : SSGParams} {i rk : ℕ}
    {rowZ : ℕ → ℤ} {s : Memory.State}
    (hbase : ssgBaseSafe w p s) (hi : i < p.r)
    (hrow : ∀ j ≤ p.r, IsCanonSM (s.mem (matSignBase p + (i * (p.r + 1) + j)))
      (s.mem (matMagBase p + (i * (p.r + 1) + j))) (rowZ j))
    (hm_le : 0 < rk → rk ≤ p.r → s.mem (matMagBase p + (i * (p.r + 1) + (rk - 1))) ≤ 2) :
    Memory.FramedTriple w s (maybeDecMat ⟨p, i, rk⟩) 4 (Set.Ico (reachBase p) (metaBase p))
      fun _ t =>
        (∀ j ≤ p.r, IsCanonSM (t.mem (matSignBase p + (i * (p.r + 1) + j)))
          (t.mem (matMagBase p + (i * (p.r + 1) + j)))
          (rowZ j - if 0 < rk ∧ rk ≤ p.r ∧ j = rk - 1 then 1 else 0)) ∧
        ∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
            a ≠ matMagBase p + (i * (p.r + 1) + j)) → t.mem a = s.mem a := by
  unfold maybeDecMat
  dsimp only
  split_ifs with hcond
  · have hjm : rk - 1 ≤ p.r := by omega
    refine (decMatEntry_spec hbase hi hjm (hrow (rk - 1) hjm)
      (hm_le hcond.1 hcond.2)).mono le_rfl fun _ t ⟨hdec, _, hother⟩ => ⟨fun j hj => ?_, ?_⟩
    · by_cases hjeq : j = rk - 1
      · subst hjeq
        rw [ite_eq_left ⟨hcond.1, hcond.2, rfl⟩]
        exact hdec
      · rw [ite_eq_right (fun ⟨_, _, h⟩ => hjeq h), sub_zero]
        rw [hother _ (by omega) (by stride_omega), hother _ (by stride_omega) (by omega)]
        exact hrow j hj
    · intro a ha
      exact hother a (ha (rk - 1) hjm).1 (ha (rk - 1) hjm).2
  · exact (Memory.FramedTriple.pure (S := Set.Ico (reachBase p) (metaBase p))
      ⟨fun j hj => by
        rw [ite_eq_right (fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩), sub_zero]
        exact hrow j hj,
        fun _ _ => rfl⟩).mono (Nat.zero_le _) fun _ _ h => h

private theorem zeroRow_spec {w : ℕ} {p : SSGParams} {i : ℕ} {t : Memory.State}
    (hi : i < p.r) (ht_base : ssgBaseSafe w p t) :
    iterationSafe zeroRowStep ZeroRowSafe w ⟨p, i⟩ (p.r + 1) 0 t ∧
      Memory.FramedTriple w t (iterate zeroRowStep ⟨p, i⟩ (p.r + 1) 0) (2 * (p.r + 1))
        (Set.Ico (reachBase p) (metaBase p))
        fun _ t' =>
          (∀ j ≤ p.r, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
            t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
          (∀ a, (∀ j ≤ p.r, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
            a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a) := by
  have ⟨hw, _, _, _, _⟩ := ht_base
  have hfit0 : Fits w 0 := hw.of_le (by wram_omega)
  exact Memory.FramedTriple.iterate
    (fun k jj t' => jj = k ∧
      (∀ j < k, t'.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
        t'.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) ∧
      (∀ a, (∀ j < k, a ≠ matSignBase p + (i * (p.r + 1) + j) ∧
        a ≠ matMagBase p + (i * (p.r + 1) + j)) → t'.mem a = t.mem a))
    ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
    (fun k hk jj t' ⟨hjj, hdone, hkeep⟩ hmod' => by
      subst jj
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have ⟨_, _, _, _, hfr_t'⟩ := ht'_base
      have hmul : i * (p.r + 1) + k < p.r * (p.r + 1) := by stride_omega
      refine ⟨⟨ht'_base, hi, Nat.le_of_lt_succ hk⟩, ?_⟩
      unfold zeroRowStep
      framed_triple
      refine ⟨rfl, fun j hj => ?_, fun a ha => ?_⟩
      · by_cases hjk : j = k
        · subst hjk
          exact ⟨by update_simp, by update_simp⟩
        · have hmul_j : i * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
          update_simp using hdone j (by omega)
      · obtain ⟨h1, h2⟩ := ha k (by omega)
        update_simp
        exact hkeep a fun j hj => ha j (by omega))
    (fun _ t' ⟨_, hdone, hkeep⟩ _ =>
      ⟨fun j hj => hdone j (by omega), fun a ha => hkeep a fun j hj => ha j (by omega)⟩)

private theorem buildMatRow_init_row {p : SSGParams} {i mutRhs : ℕ} {t0 : Memory.State}
    (hi : i < p.r) (ht0_z : ∀ j ≤ p.r,
      t0.mem (matSignBase p + (i * (p.r + 1) + j)) = 0 ∧
      t0.mem (matMagBase p + (i * (p.r + 1) + j)) = 0) :
    ∀ j ≤ p.r,
      IsCanonSM
        (Function.update
          (Function.update (Function.update t0.mem (matMagBase p + (i * (p.r + 1) + i)) 2)
            (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
          (reachBase p + i) (if 0 < mutRhs then 1 else 0)
          (matSignBase p + (i * (p.r + 1) + j)))
        (Function.update
          (Function.update (Function.update t0.mem (matMagBase p + (i * (p.r + 1) + i)) 2)
            (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
          (reachBase p + i) (if 0 < mutRhs then 1 else 0)
          (matMagBase p + (i * (p.r + 1) + j)))
        (if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) := by
  intro j hj
  have hmul_ii : i * (p.r + 1) + i < p.r * (p.r + 1) := by stride_omega
  have hmul_ir : i * (p.r + 1) + p.r < p.r * (p.r + 1) := by stride_omega
  have hmul_j : i * (p.r + 1) + j < p.r * (p.r + 1) := by stride_omega
  by_cases hjr : j = p.r
  · subst hjr
    update_simp
    rw [(ht0_z p.r hj).1]
    exact IsCanonSM.ofNat _
  · by_cases hji : j = i
    · subst j
      update_simp
      rw [(ht0_z i hj).1]
      exact IsCanonSM.ofNat _
    · update_simp
      rw [(ht0_z j hj).1, (ht0_z j hj).2]
      exact IsCanonSM.ofNat _

private theorem buildMatRow_m2_of_dec {p : SSGParams} {i rkl mutRhs : ℕ} (rkr : ℕ)
    {t3 : Memory.State}
    (ht3_row : ∀ j ≤ p.r, IsCanonSM (t3.mem (matSignBase p + (i * (p.r + 1) + j)))
      (t3.mem (matMagBase p + (i * (p.r + 1) + j)))
      ((if j = i then 2 else if j = p.r then (mutRhs : ℤ) else 0) -
        if 0 < rkl ∧ rkl ≤ p.r ∧ j = rkl - 1 then 1 else 0)) :
    0 < rkr → rkr ≤ p.r → t3.mem (matMagBase p + (i * (p.r + 1) + (rkr - 1))) ≤ 2 := fun h1 h2 => by
  have hnat := (ht3_row (rkr - 1) (by omega)).natAbs_eq
  rw [ite_eq_right (by omega : rkr - 1 ≠ p.r)] at hnat
  have hz : (t3.mem (matMagBase p + (i * (p.r + 1) + (rkr - 1))) : ℤ) ≤ 2 := by
    rw [hnat, Int.natCast_natAbs, abs_le]
    split_ifs <;> omega
  exact_mod_cast hz

private theorem buildMatRowPost {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {i : Fin inst.game.r} {t t0 t4 : Memory.State}
    (hprev_m : ∀ i' : Fin inst.game.r, i'.val < i.val → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i' j))
    (hprev_r : ∀ i' : Fin inst.game.r, i'.val < i.val →
      t.mem (reachBase (pInst inst) + i'.val) = if 0 < inst.game.permRhs π i' then 1 else 0)
    (ht0_keep : ∀ a, (∀ j ≤ inst.game.r,
      a ≠ matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j) ∧
      a ≠ matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j)) → t0.mem a = t.mem a)
    (ht4_row : ∀ j ≤ inst.game.r,
      IsCanonSM (t4.mem (matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j)))
        (t4.mem (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j)))
        (((if j = i.val then 2
          else if j = inst.game.r then
            (((if inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) =
                inst.game.r + 1 then 1 else 0) +
              (if inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) =
                inst.game.r + 1 then 1 else 0) : ℕ) : ℤ)
          else 0) -
          if 0 < inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) ∧
            inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) ≤ inst.game.r ∧
            j = inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) - 1
          then 1 else 0) -
          if 0 < inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) ∧
            inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) ≤ inst.game.r ∧
            j = inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) - 1
          then 1 else 0))
    (ht4_other : ∀ a, (∀ j ≤ inst.game.r,
      a ≠ matSignBase (pInst inst) + (i.val * (inst.game.r + 1) + j) ∧
      a ≠ matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + j)) →
      t4.mem a =
        Function.update
          (Function.update
            (Function.update t0.mem
              (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + i.val)) 2)
            (matMagBase (pInst inst) + (i.val * (inst.game.r + 1) + inst.game.r))
            ((if inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) =
                inst.game.r + 1 then 1 else 0) +
              (if inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) =
                inst.game.r + 1 then 1 else 0)))
          (reachBase (pInst inst) + i.val)
          (if 0 < (if inst.game.permRank π (inst.game.avgLeft (inst.game.randomVertex (π i))) =
              inst.game.r + 1 then 1 else 0) +
            (if inst.game.permRank π (inst.game.avgRight (inst.game.randomVertex (π i))) =
              inst.game.r + 1 then 1 else 0)
          then 1 else 0) a) :
    (∀ i' : Fin inst.game.r, i'.val < i.val + 1 → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t4.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t4.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game π i' j)) ∧
    (∀ i' : Fin inst.game.r, i'.val < i.val + 1 →
      t4.mem (reachBase (pInst inst) + i'.val) =
        if 0 < inst.game.permRhs π i' then 1 else 0) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hi := i.isLt
  set u := inst.game.randomVertex (π i)
  set rkl := inst.game.permRank π (inst.game.avgLeft u)
  set rkr := inst.game.permRank π (inst.game.avgRight u)
  set mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  have hrow_neq : ∀ (i' : Fin inst.game.r) (j : Fin (inst.game.r + 1)), i'.val ≠ i.val →
      ∀ j' ≤ p.r, i'.val * (p.r + 1) + j.val ≠ i.val * (p.r + 1) + j' := fun i' j hne j' hj' heq =>
    hne (congrArg Fin.val
      ((List.fin_mul_add_inj (x₁ := i') (x₂ := i) (y₁ := j) (y₂ := ⟨j', Nat.lt_succ_of_le hj'⟩)).mp
        heq).1)
  refine ⟨fun i' hi' j => ?_, fun i' hi' => ?_⟩
  · -- Matrix entries: row `i` matches `rawPermEntry`, earlier rows are preserved from `t`.
    by_cases hieq : i'.val = i.val
    · have hi'_eq : i' = i := Fin.ext hieq
      subst i'
      have hsm := ht4_row j.val (Nat.le_of_lt_succ j.isLt)
      have hz_eq : (((if j.val = i.val then 2 else if j.val = p.r then (mutRhs : ℤ) else 0) -
          if 0 < rkl ∧ rkl ≤ p.r ∧ j.val = rkl - 1 then 1 else 0) -
          if 0 < rkr ∧ rkr ≤ p.r ∧ j.val = rkr - 1 then 1 else 0) =
          rawPermEntry inst.game π i j := by
        dsimp only [rawPermEntry]
        by_cases hj : j.val < inst.game.r
        · rw [dite_eq_left hj]
          have h1 : (0 < rkl ∧ rkl ≤ p.r ∧ j.val = rkl - 1) ↔ rkl = j.val + 1 := by omega
          have h2 : (0 < rkr ∧ rkr ≤ p.r ∧ j.val = rkr - 1) ↔ rkr = j.val + 1 := by omega
          simp only [h1, h2, halfAvgMMatrix, SimpleStochasticGame.permMatrix,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            smul_eq_mul, Fin.ext_iff, u, rkl, rkr]
          rw [ite_eq_right (by omega : j.val ≠ p.r)]
          split_ifs <;> omega
        · have hjr : j.val = p.r := by
            have := j.isLt
            omega
          rw [dite_eq_right hj, ite_eq_right (by omega : j.val ≠ i.val), ite_eq_left hjr,
            ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [mutRhs, SimpleStochasticGame.permRhs, u, rkl, rkr, p]
          split_ifs <;> omega
      exact hz_eq ▸ hsm
    · have hneq {b : ℕ} (hb : b = matSignBase p ∨ b = matMagBase p) : ∀ j' ≤ p.r,
          b + (i'.val * (p.r + 1) + j.val) ≠ matSignBase p + (i.val * (p.r + 1) + j') ∧
          b + (i'.val * (p.r + 1) + j.val) ≠ matMagBase p + (i.val * (p.r + 1) + j') :=
        fun j' hj' => by
          have hi'_lt := i'.isLt
          have hj_lt := j.isLt
          have hne := hrow_neq i' j hieq j' hj'
          rcases hb with rfl | rfl
          · exact ⟨by stride_omega, by stride_omega⟩
          · exact ⟨by stride_omega, by stride_omega⟩
      change IsCanonSM (t4.mem (matSignBase p + (i'.val * (p.r + 1) + j.val)))
        (t4.mem (matMagBase p + (i'.val * (p.r + 1) + j.val))) (rawPermEntry inst.game π i' j)
      rw [ht4_other _ (hneq (.inl rfl)), ht4_other _ (hneq (.inr rfl))]
      have hne_ir := hrow_neq i' j hieq p.r le_rfl
      have hne_ii := hrow_neq i' j hieq i.val (Nat.le_of_lt hi)
      have hi'_lt := i'.isLt
      have hj_lt := j.isLt
      have hmul1 : i'.val * (p.r + 1) + j.val < p.r * (p.r + 1) := by stride_omega
      have hmul_ii : i.val * (p.r + 1) + i.val < p.r * (p.r + 1) := by stride_omega
      have hmul_ir : i.val * (p.r + 1) + p.r < p.r * (p.r + 1) := by stride_omega
      update_simp
      rw [ht0_keep _ (hneq (.inl rfl)), ht0_keep _ (hneq (.inr rfl))]
      exact hprev_m i' (by omega) j
  · -- Reachability flags: row `i` is seeded from `mutRhs`, earlier rows are preserved.
    have hi'_lt := i'.isLt
    rw [ht4_other _ fun j' hj' => ⟨by stride_omega, by stride_omega⟩]
    by_cases hieq : i'.val = i.val
    · have hi'_eq : i' = i := Fin.ext hieq
      subst i'
      update_simp
      have hiff : 0 < mutRhs ↔ 0 < inst.game.permRhs π i := by
        simp only [mutRhs, SimpleStochasticGame.permRhs, u, rkl, rkr, p]
        split_ifs <;> omega
      simp only [hiff]
    · update_simp
      rw [ht0_keep _ fun j' hj' => ⟨by stride_omega, by stride_omega⟩]
      exact hprev_r i' (by omega)

private theorem buildMatRowStep_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {i : ℕ}
    {t : Memory.State} (hi : i < (pInst inst).r) (ht_base : ssgBaseSafe w (pInst inst) t)
    (ht_in : InputIntact inst t) (ht_rand : RandListIntact inst t)
    (ht_perm : PermIntact inst l t)
    (ht_attr : AttrResultIntact inst (permOfList ht_perm.1) t)
    (hprev_m : ∀ i' : Fin inst.game.r, i'.val < i → ∀ j : Fin (inst.game.r + 1),
      IsCanonSM (t.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (t.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
        (rawPermEntry inst.game (permOfList ht_perm.1) i' j))
    (hprev_r : ∀ i' : Fin inst.game.r, i'.val < i →
      t.mem (reachBase (pInst inst) + i'.val) =
        if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) :
    BuildMatRowSafe w (pInst inst, i) t ∧
      Memory.FramedTriple w t (buildMatRowStep (pInst inst, i)) (2 * (pInst inst).r + 20)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun idx t' => idx = i + 1 ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 → ∀ j : Fin (inst.game.r + 1),
            IsCanonSM (t'.mem (matSignBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (t'.mem (matMagBase (pInst inst) + (i'.val * (inst.game.r + 1) + j.val)))
              (rawPermEntry inst.game (permOfList ht_perm.1) i' j)) ∧
          (∀ i' : Fin inst.game.r, i'.val < i + 1 →
            t'.mem (reachBase (pInst inst) + i'.val) =
              if 0 < inst.game.permRhs (permOfList ht_perm.1) i' then 1 else 0) := by
  set p := pInst inst
  have ⟨hw, hwpow, hrn, hsn, hfr_t⟩ := ht_base
  let π := permOfList ht_perm.1
  -- Step 1: Zero row `i` of `matSign` and `matMag`.
  have hZero := zeroRow_spec hi ht_base
  obtain ⟨_, t0, _, ht0_st, hft_z, ht0_mod, ht0_z, ht0_keep⟩ := hZero.2.exists_eq
  have ht0_base := ssgBaseSafe_of_modifies ht_base ht0_mod
  have ⟨_, _, _, _, hfr_t0⟩ := ht0_base
  have hmul_ii : i * (p.r + 1) + i < p.r * (p.r + 1) := by stride_omega
  have hmul_ir : i * (p.r + 1) + p.r < p.r * (p.r + 1) := by stride_omega
  let t1 : Memory.State :=
    ⟨Function.update t0.mem (matMagBase p + (i * (p.r + 1) + i)) 2, t0.frontier⟩
  have ht1_out : ∀ a, a < matSignBase p → t1.mem a = t.mem a := fun a ha => by
    dsimp only [t1]
    update_simp
    exact ht0_keep a fun j hj => ⟨by stride_omega, by stride_omega⟩
  -- Step 2: Resolve the six CSR/attractor lookups for row `i`.
  let iFin : Fin inst.game.r := ⟨i, hi⟩
  let u := inst.game.randomVertex (π iFin)
  let lV := inst.game.avgLeft u
  let rV := inst.game.avgRight u
  let rkl := inst.game.permRank π lV
  let rkr := inst.game.permRank π rV
  have hpi_lt : (π iFin).val < inst.game.r := (π iFin).isLt
  have hu_lt : u.val < inst.game.n := u.isLt
  have hl_lt : lV.val < inst.game.n := lV.isLt
  have hr_lt : rV.val < inst.game.n := rV.isLt
  have hpi_eq : t1.mem (permBase p + i) = (π iFin).val :=
    (ht1_out _ (by wram_omega)).trans
      ((ht_perm.2 i hi).trans (permOfList_apply_val ht_perm.1 iFin).symm)
  have hu_eq : t1.mem (randBase p + (π iFin).val) = u.val :=
    (ht1_out _ (by wram_omega)).trans (ht_rand (π iFin))
  have hl_eq : t1.mem (avgLAddr p u.val) = lV.val :=
    (ht1_out _ (by wram_omega)).trans (ht_in.avgL u)
  have hr_eq : t1.mem (avgRAddr p u.val) = rV.val :=
    (ht1_out _ (by wram_omega)).trans (ht_in.avgR u)
  have hrkl_eq : t1.mem (rankBase p + lV.val) = rkl :=
    (ht1_out _ (by wram_omega)).trans (ht_attr.rank_eq lV)
  have hrkr_eq : t1.mem (rankBase p + rV.val) = rkr :=
    (ht1_out _ (by wram_omega)).trans (ht_attr.rank_eq rV)
  -- Step 3: Write the RHS and reach flag, then apply both `maybeDecMat` calls.
  let mutRhs : ℕ := (if rkl = p.r + 1 then 1 else 0) + (if rkr = p.r + 1 then 1 else 0)
  let t2 : Memory.State :=
    ⟨Function.update (Function.update t1.mem (matMagBase p + (i * (p.r + 1) + p.r)) mutRhs)
      (reachBase p + i) (if 0 < mutRhs then 1 else 0), t0.frontier⟩
  have ht2_base : ssgBaseSafe w p t2 := ⟨hw, hwpow, hrn, hsn, hfr_t0⟩
  have ht2_row := buildMatRow_init_row (mutRhs := mutRhs) hi ht0_z
  have ht2_m2 : 0 < rkl → rkl ≤ p.r →
      t2.mem (matMagBase p + (i * (p.r + 1) + (rkl - 1))) ≤ 2 :=
    buildMatRow_m2_of_dec (rkl := 0) rkl fun j hj => by simpa [t2, t1] using ht2_row j hj
  have hDec1 := maybeDecMat_spec ht2_base hi ht2_row ht2_m2
  obtain ⟨_, t3, _, ht3_st, hft_d1, hd1_mod, ht3_row, ht3_keep⟩ := hDec1.exists_eq
  have ht3_base := ssgBaseSafe_of_modifies ht2_base hd1_mod
  have ht3_m2 := buildMatRow_m2_of_dec rkr ht3_row
  have hDec2 := maybeDecMat_spec ht3_base hi ht3_row ht3_m2
  obtain ⟨_, t4, _, _, hft_d2, -, ht4_row, ht4_keep⟩ := hDec2.exists_eq
  refine ⟨?_, ?_⟩
  · refine ⟨ht_base, hi, hZero.1, (π iFin).val, u.val, lV.val, rV.val, rkl, rkr, ?_⟩
    subst ht0_st ht3_st
    exact ⟨hpi_eq, hu_eq, hl_eq, hr_eq, hrkl_eq, hrkr_eq, hpi_lt, hu_lt, hl_lt, hr_lt,
      inst.game.permRank_le π lV, inst.game.permRank_le π rV, ⟨ht2_base, hi, ht2_m2⟩,
      ⟨ht3_base, hi, ht3_m2⟩⟩
  · have hmut_le : mutRhs ≤ 2 := by
      dsimp only [mutRhs]
      split_ifs <;> omega
    have hfit2 : Fits w 2 := hw.of_le (by wram_omega)
    have hfit_mut : Fits w mutRhs := hw.of_le (by wram_omega)
    have hfit_reach : Fits w (if 0 < mutRhs then 1 else 0) :=
      hw.of_le (by
        have : (if 0 < mutRhs then 1 else 0) ≤ 1 := by split_ifs <;> decide
        wram_omega)
    have hpost := buildMatRowPost (i := iFin) hprev_m hprev_r ht0_keep ht4_row fun a ha =>
      (ht4_keep a ha).trans (ht3_keep a ha)
    dsimp only [t1] at hpi_eq hu_eq hl_eq hr_eq hrkl_eq hrkr_eq
    dsimp only [t2, t1] at hft_d1
    have hwalk : Memory.FramedTriple w t (buildMatRowStep (p, i)) (2 * p.r + 20)
        (Set.Ico (reachBase p) (metaBase p)) fun idx t' => idx = i + 1 ∧ t' = t4 := by
      have hpr : p.r = inst.game.r := rfl
      have hpn : p.n = inst.game.n := rfl
      clear_value u lV rV rkl rkr iFin π t1 t2
      unfold buildMatRowStep
      framed_triple [hpi_eq, hu_eq, hl_eq, hr_eq, hrkl_eq, hrkr_eq]
    exact hwalk.mono le_rfl fun _ _ ⟨h1, h2⟩ => ⟨h1, h2 ▸ hpost⟩

/-- Functional and `(2 * r + 20) * r` memory-cost specification for `buildMatProg`. -/
theorem buildMatProg_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {s₀ : Memory.State}
    (hin : InputIntact inst s₀) (hrand : RandListIntact inst s₀) (hperm : PermIntact inst l s₀)
    (hbase : ssgBaseSafe w (pInst inst) s₀)
    (hattr : AttrResultIntact inst (permOfList hperm.1) s₀) :
    BuildMatSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (buildMatProg (pInst inst))
        ((2 * (pInst inst).r + 20) * (pInst inst).r)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun _ t =>
          MatCanonSM (pInst inst) (rawPermEntry inst.game (permOfList hperm.1)) t ∧
          (∀ i : Fin inst.game.r,
            t.mem (reachBase (pInst inst) + i.val) =
              if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0) := by
  set p := pInst inst
  have ⟨_, _, _, _, hfr⟩ := hbase
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      (∀ i : Fin inst.game.r, i.val < k → ∀ j : Fin (inst.game.r + 1),
        IsCanonSM (t.mem (matSignBase p + (i.val * (p.r + 1) + j.val)))
          (t.mem (matMagBase p + (i.val * (p.r + 1) + j.val)))
          (rawPermEntry inst.game (permOfList hperm.1) i j)) ∧
      (∀ i : Fin inst.game.r, i.val < k →
        t.mem (reachBase p + i.val) =
          if 0 < inst.game.permRhs (permOfList hperm.1) i then 1 else 0))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun i hi idx t ⟨hidx, hprev_m, hprev_r⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have ht_in := hin.of_modifies_Ico hfr hmod (by wram_omega)
      have ht_rand := hrand.of_modifies_Ico hfr hmod (by wram_omega)
      have ht_perm := hperm.of_modifies_Ico hfr hmod (by wram_omega)
      have ht_attr := hattr.of_modifies hfr hmod fun a ha =>
        Or.inr (by
          have := (Set.mem_Ico.mp ha).1
          wram_omega)
      exact buildMatRowStep_spec hi ht_base ht_in ht_rand ht_perm ht_attr hprev_m hprev_r)
    (fun _ t ⟨_, hm, hr⟩ _ => ⟨fun i => hm i i.isLt, fun i => hr i i.isLt⟩)

end Cslib.Algorithms.WordRAM.StochasticGame
