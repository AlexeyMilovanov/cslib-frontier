/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The pointer function and quadratic separations against unambiguous and two-sided certificates

This module defines a total Boolean **pointer function** `pointerFn m` on an `m × (m + 1)` grid of
cells, following the pointer-function framework of Göös, Pitassi, and Watson
[GoosPitassiWatson2018] (ECCC TR15-050, Theorem 5 and Section 2.1) and Ambainis, Balodis, Belovs,
Lee, Santha, and Smotrovs [AmbainisBalodisBelovsLeeSanthaSmotrovs2017] (Section 1.2, pp. 3–5), and
proves:

1. **Quadratic deterministic query lower bound (`m * (m + 3) / 2 ≤ D(pointerFn m)`):**
   Every deterministic decision tree computing `pointerFn m` has depth at least `m * (m + 3) / 2`
   (`Cslib.QueryComplexity.le_complexity_pointerFn`). An adversary maintains a set of eliminated
   columns and, on the first bit queried in cell `(i, a)` of an alive column `a`, commits the cell
   to `val = true` pointing to a fresh previously eliminated column's `0`-cell while fewer than `k`
   rows of `a` have been touched (where `k` columns have been eliminated so far), and eliminates
   `a` by committing `val = false` only on the `(k + 1)`-th touched row. Thus eliminating `m`
   columns costs `∑_{t=0}^{m-1} (t + 1) = m * (m + 1) / 2` distinct cells, and certifying the last
   surviving column costs `m` more.
2. **Near-linear unambiguous 1-certificate upper bound (`UP₁(pointerFn m) ≤ m * cellBits m + m`):**
   Every `1`-input has a unique valid column (`Cslib.QueryComplexity.isValidCol_unique`), so fixing
   that column's `m` cells and its `m` pointed `0`-bits partitions `pointerFn m ⁻¹(true)` into
   pairwise disjoint subcubes of width at most `m * cellBits m + m`
   (`Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`).
3. **Near-linear two-sided certificate upper bound (`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`):**
   Every `1`-input is certified by revealing the unique valid column and its `m` pointed `0`-bits;
   every `0`-input is certified by refuting each of the `m + 1` columns in at most `2` cells
   (`Cslib.QueryComplexity.certificateComplexity_pointerFn_le`).
4. **Tight polylogarithmic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations:**
   For every `m : ℕ`,
   `UP₁(pointerFn m)² ≤ 32 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`
   (`Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_sq_le`,
   [GoosPitassiWatson2018], Theorem 5) and
   `C(pointerFn m)² ≤ 288 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`
   (`Cslib.QueryComplexity.certificateComplexity_pointerFn_sq_le`), with the immediate asymptotic
   consequences `∀ᶠ m in Filter.atTop, (UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α` and
   `∀ᶠ m in Filter.atTop, (C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α` for every `α > 1 / 2`
   (`Cslib.QueryComplexity.eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow`,
   `Cslib.QueryComplexity.eventually_certificateComplexity_lt_complexity_rpow`), matching the
   Blum–Impagliazzo / Tardos upper bound `D(f) ≤ C(f)²`.

Unlike the sequential pointer-chain variant of [GoosPitassiWatson2018], Section 2.1 (on a `k × k`
grid with a single special cell in the valid column starting a length-`k - 1` pointer path),
`pointerFn m` uses a direct-pointer (fan-out) variant on an `m × (m + 1)` grid in which the `m`
cells of a valid column point directly to `0`-cells in the `m` distinct other columns. Both variants
have `UP₁ = O(m log m)` and `D = Ω(m²)`, establishing the same polylogarithmic Theorem 5
separation `D = Ω̃(UP₁²)`.

## Main definitions

* `Cslib.QueryComplexity.IsUnambiguousCertificateCover`,
  `Cslib.QueryComplexity.unambiguousCertificateComplexityFor`: unambiguous `b`-certificate covers
  (subcube partitions of `f⁻¹(b)`) and unambiguous `b`-certificate complexity `UP_b(f)`.
* `Cslib.QueryComplexity.cellBits`, `Cslib.QueryComplexity.pointerBits`,
  `Cslib.QueryComplexity.pointerIndexEquiv`: bit-level layout of the `m × (m + 1)` pointer grid.
* `Cslib.QueryComplexity.cellVal`, `Cslib.QueryComplexity.cellRowPtr`,
  `Cslib.QueryComplexity.cellColPtr`: cell value and little-endian pointer decoders.
* `Cslib.QueryComplexity.IsValidCol`, `Cslib.QueryComplexity.pointerFn`: the direct-pointer grid
  Boolean function.

## Main results

* `Cslib.QueryComplexity.certificateComplexityAt_le_unambiguousCertificateComplexityFor`:
  `C(f, x) ≤ UP_{f x}(f)`.
* `Cslib.QueryComplexity.isValidCol_unique`: at most one column can be valid on any input.
* `Cslib.QueryComplexity.le_complexity_pointerFn`: `m * (m + 3) / 2 ≤ D(pointerFn m)`.
* `Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`:
  `UP₁(pointerFn m) ≤ m * cellBits m + m`.
* `Cslib.QueryComplexity.certificateComplexity_pointerFn_le`:
  `C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`.
* `Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_sq_le`,
  `Cslib.QueryComplexity.certificateComplexity_pointerFn_sq_le`: explicit polylogarithmic
  quadratic separations `UP₁² ≤ 32 * D * (log₂ D + 1)²` and `C² ≤ 288 * D * (log₂ D + 1)²`.
* `Cslib.QueryComplexity.eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow`,
  `Cslib.QueryComplexity.eventually_certificateComplexity_lt_complexity_rpow`: for every
  `α > 1 / 2`, eventually `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α` and
  `(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`.

## References

* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree

/-! ### Unambiguous certificate complexity -/

/-- A finite family `𝒞` of partial assignments is an **unambiguous `b`-certificate cover** of `f`
of width at most `w` (a partition of `f⁻¹(b)` into pairwise disjoint subcubes of codimension at
most `w`, as in [GoosPitassiWatson2018], Section 1.1, and
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2, footnote 3) when every `C ∈ 𝒞` fixes at
most `w` coordinates and forces `f = b`, and every input `x` with `f x = b` agrees with a unique
`C ∈ 𝒞`. -/
@[expose] def IsUnambiguousCertificateCover {n : ℕ} (f : BooleanFunction n) (b : Bool) (w : ℕ)
    (𝒞 : Finset (PartialAssignment n)) : Prop :=
  (∀ C ∈ 𝒞, size C ≤ w ∧ Forces f C b) ∧
  ∀ x : BitString n, f x = b → ∃! C ∈ 𝒞, Agrees C x

/-- Every Boolean function admits a trivial unambiguous `b`-certificate cover of width `n`,
consisting of the singleton subcubes `{ofBitString x | f x = b}`. -/
private theorem exists_isUnambiguousCertificateCover {n : ℕ} (f : BooleanFunction n) (b : Bool) :
    ∃ w : ℕ, ∃ 𝒞 : Finset (PartialAssignment n), IsUnambiguousCertificateCover f b w 𝒞 := by
  classical
  refine ⟨n, (Finset.univ.filter fun x : BitString n => f x = b).image ofBitString, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hfx : f x = b := (Finset.mem_filter.1 hx).2
    refine ⟨?_, fun y hy => by rw [agrees_ofBitString_iff.1 hy, hfx]⟩
    simp [size, support, ofBitString]
  · intro x hx
    refine ⟨ofBitString x, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩),
      agrees_ofBitString_iff.2 rfl⟩, ?_⟩
    rintro C ⟨hC, hA⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hC
    rw [agrees_ofBitString_iff.1 hA]

/-- **Unambiguous `b`-certificate complexity** `UP_b(f)` (denoted `UPdt(f)` for `b = true` and
`coUPdt(f)` for `b = false` in [GoosPitassiWatson2018]): the minimum width `w` of an unambiguous
`b`-certificate cover of `f`. -/
noncomputable def unambiguousCertificateComplexityFor {n : ℕ} (f : BooleanFunction n)
    (b : Bool) : ℕ :=
  sInf {w : ℕ | ∃ 𝒞 : Finset (PartialAssignment n), IsUnambiguousCertificateCover f b w 𝒞}

/-- Upper-bound rule for `UP_b(f)`: exhibit one unambiguous `b`-certificate cover of width `w`. -/
theorem unambiguousCertificateComplexityFor_le {n : ℕ} {f : BooleanFunction n} {b : Bool} {w : ℕ}
    {𝒞 : Finset (PartialAssignment n)} (h : IsUnambiguousCertificateCover f b w 𝒞) :
    unambiguousCertificateComplexityFor f b ≤ w :=
  Nat.sInf_le ⟨𝒞, h⟩

/-- Every Boolean function achieves its unambiguous `b`-certificate complexity via some
unambiguous `b`-certificate cover. -/
theorem exists_isUnambiguousCertificateCover_eq {n : ℕ} (f : BooleanFunction n) (b : Bool) :
    ∃ 𝒞 : Finset (PartialAssignment n),
      IsUnambiguousCertificateCover f b (unambiguousCertificateComplexityFor f b) 𝒞 :=
  Nat.sInf_mem (s := {w : ℕ | ∃ 𝒞, IsUnambiguousCertificateCover f b w 𝒞})
    (exists_isUnambiguousCertificateCover f b)

/-- Unambiguous `b`-certificate complexity upper-bounds pointwise certificate complexity on every
`b`-input: `C(f, x) ≤ UP_{f x}(f)`. -/
theorem certificateComplexityAt_le_unambiguousCertificateComplexityFor {n : ℕ}
    (f : BooleanFunction n) {b : Bool} {x : BitString n} (hx : f x = b) :
    certificateComplexityAt f x ≤ unambiguousCertificateComplexityFor f b := by
  obtain ⟨𝒞, hcov, huniq⟩ := exists_isUnambiguousCertificateCover_eq f b
  obtain ⟨C, ⟨hC, hA⟩, -⟩ := huniq x hx
  have hcert : IsCertificate f x (support C) :=
    (forces_iff_isCertificate_support hA).1 (hx.symm ▸ (hcov C hC).2)
  exact (certificateComplexityAt_le hcert).trans (hcov C hC).1

/-! ### Grid layout and cell accessors -/

/-- Number of input bits stored in each cell of the `m × (m + 1)` pointer grid:
`1` value bit, `⌈log₂ m⌉` row-pointer bits, and `⌈log₂ (m + 1)⌉` column-pointer bits. -/
@[expose] def cellBits (m : ℕ) : ℕ :=
  1 + Nat.clog 2 m + Nat.clog 2 (m + 1)

private theorem cellBits_pos (m : ℕ) : 1 ≤ cellBits m := by
  unfold cellBits; omega

/-- Total number of input bits of `pointerFn m`: `m * (m + 1) * cellBits m`. -/
@[expose] def pointerBits (m : ℕ) : ℕ :=
  m * (m + 1) * cellBits m

/-- Explicit bijection between `((row, col), bitOffset)` and `Fin (pointerBits m)`.

Layout of each cell `(i, j)` (in row-major order via `finProdFinEquiv`):
* offset `0`: the Boolean value bit (`cellVal`),
* offsets `1 .. Nat.clog 2 m`: little-endian binary bits of the row pointer (`cellRowPtr`),
* offsets `1 + Nat.clog 2 m .. cellBits m - 1`: little-endian binary bits of the column pointer
  (`cellColPtr`).

Out-of-range pointer bit patterns are reduced modulo `m` and `m + 1`, respectively, so
`pointerFn m` is a total Boolean function on `BitString (pointerBits m)`. -/
@[expose] def pointerIndexEquiv (m : ℕ) :
    (Fin m × Fin (m + 1)) × Fin (cellBits m) ≃ Fin (pointerBits m) :=
  ((finProdFinEquiv (m := m) (n := m + 1)).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv (m := m * (m + 1)) (n := cellBits m))

/-- The value-bit index of cell `(i, j)` in `pointerFn m`. -/
@[expose] def valBit (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Fin (pointerBits m) :=
  pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩)

/-- The finite set of all `cellBits m` input-bit indices belonging to cell `(i, j)`. -/
private def cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Finset (Fin (pointerBits m)) :=
  Finset.univ.image fun b : Fin (cellBits m) => pointerIndexEquiv m ((i, j), b)

/-- The grid cell owning input bit `idx`. -/
private def cellOfBit (m : ℕ) (idx : Fin (pointerBits m)) : Fin m × Fin (m + 1) :=
  ((pointerIndexEquiv m).symm idx).1

/-- Each cell occupies exactly `cellBits m` input bits. -/
private theorem card_cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (cellBitSet m i j).card = cellBits m := by
  unfold cellBitSet
  rw [Finset.card_image_of_injective _ fun a b h =>
    (Prod.mk.inj ((pointerIndexEquiv m).injective h)).2]
  simp

/-- A bit `idx` lies in `cellBitSet m i j` iff its owning cell is `(i, j)`. -/
private theorem mem_cellBitSet_iff {m : ℕ} {i : Fin m} {j : Fin (m + 1)}
    {idx : Fin (pointerBits m)} :
    idx ∈ cellBitSet m i j ↔ cellOfBit m idx = (i, j) := by
  simp only [cellBitSet, cellOfBit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · intro h
    refine ⟨((pointerIndexEquiv m).symm idx).2, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The value bit of cell `(i, j)` belongs to `cellBitSet m i j`. -/
private theorem valBit_mem_cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    valBit m i j ∈ cellBitSet m i j :=
  mem_cellBitSet_iff.2 (by simp [valBit, cellOfBit])

/-- The Boolean value stored in cell `(i, j)`. -/
@[expose] def cellVal {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Bool :=
  x (pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩))

/-- The row pointer stored in cell `(i, j)` (little-endian `BitString.equivFin`, modulo `m`). -/
@[expose] def cellRowPtr {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Fin m :=
  ⟨(BitString.equivFin (Nat.clog 2 m) fun t =>
      x (pointerIndexEquiv m ((i, j), ⟨1 + t.val, by unfold cellBits; omega⟩))).val % m,
    Nat.mod_lt _ (Fin.pos i)⟩

/-- The column pointer stored in cell `(i, j)` (little-endian `BitString.equivFin`, modulo
`m + 1`). -/
@[expose] def cellColPtr {m : ℕ} (x : BitString (pointerBits m))
    (i : Fin m) (j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(BitString.equivFin (Nat.clog 2 (m + 1)) fun t =>
      x (pointerIndexEquiv m ((i, j), ⟨1 + Nat.clog 2 m + t.val, by unfold cellBits; omega⟩))).val %
      (m + 1),
    Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Agreement on `cellBitSet m i j` determines `cellVal`, `cellRowPtr`, and `cellColPtr`. -/
private theorem cellVal_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellVal x i j = cellVal y i j :=
  h _ (valBit_mem_cellBitSet m i j)

private theorem cellRowPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellRowPtr x i j = cellRowPtr y i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

private theorem cellColPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellColPtr x i j = cellColPtr y i j := by
  apply Fin.ext
  dsimp only [cellColPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

/-- Encode a cell `(b, r, c)` into its `cellBits m` bits using `BitString.indexBits`. -/
private def encodeCell {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1)) :
    Fin (cellBits m) → Bool := fun off =>
  if h0 : off.val = 0 then b
  else if h : off.val < 1 + Nat.clog 2 m then
    BitString.indexBits r ⟨off.val - 1, by omega⟩
  else
    BitString.indexBits c ⟨off.val - (1 + Nat.clog 2 m), by
      have := off.isLt; unfold cellBits at this; omega⟩

/-- Build a full input `BitString (pointerBits m)` from grid functions `(v, r, c)`. -/
private def mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1)) :
    BitString (pointerBits m) := fun idx =>
  let ((i, j), off) := (pointerIndexEquiv m).symm idx
  encodeCell (v i j) (r i j) (c i j) off

@[simp] private theorem mkGridInput_apply {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) (off : Fin (cellBits m)) :
    mkGridInput v r c (pointerIndexEquiv m ((i, j), off)) =
      encodeCell (v i j) (r i j) (c i j) off := by
  simp [mkGridInput]

private theorem encodeCell_rowBit {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1))
    (t : Fin (Nat.clog 2 m)) (ht : 1 + t.val < cellBits m) :
    encodeCell b r c ⟨1 + t.val, ht⟩ = BitString.indexBits r t := by
  have hne0 : (1 + t.val) ≠ 0 := by omega
  have hlt : 1 + t.val < 1 + Nat.clog 2 m := by omega
  simp only [encodeCell, hne0, ↓reduceDIte, hlt]
  congr 1
  exact Fin.ext (by simp)

private theorem encodeCell_colBit {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1))
    (t : Fin (Nat.clog 2 (m + 1))) (ht : 1 + Nat.clog 2 m + t.val < cellBits m) :
    encodeCell b r c ⟨1 + Nat.clog 2 m + t.val, ht⟩ = BitString.indexBits c t := by
  have hne0 : (1 + Nat.clog 2 m + t.val) ≠ 0 := by omega
  have hnotlt : ¬ (1 + Nat.clog 2 m + t.val < 1 + Nat.clog 2 m) := by omega
  simp only [encodeCell, hne0, ↓reduceDIte, hnotlt]
  congr 1
  exact Fin.ext (by simp)

@[simp] private theorem cellVal_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellVal (mkGridInput v r c) i j = v i j := by
  simp [cellVal, encodeCell]

@[simp] private theorem cellRowPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellRowPtr (mkGridInput v r c) i j = r i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  simp only [mkGridInput_apply, encodeCell_rowBit, BitString.indexBits,
    Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (r i j).isLt]

@[simp] private theorem cellColPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellColPtr (mkGridInput v r c) i j = c i j := by
  apply Fin.ext
  dsimp only [cellColPtr]
  simp only [mkGridInput_apply, encodeCell_colBit, BitString.indexBits,
    Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (c i j).isLt]

/-! ### The pointer function `pointerFn m` -/

/-- Column `j` is **valid** on input `x` if every cell in column `j` has value `true`, and the
`m` pointers of column `j` target the `m` distinct other columns `j' ≠ j`, landing on a `false`
cell in each one. -/
structure IsValidCol {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) : Prop where
  /-- Every cell in column `j` has value `true`. -/
  all_true : ∀ i : Fin m, cellVal x i j = true
  /-- No pointer in column `j` targets column `j` itself. -/
  colPtr_ne : ∀ i : Fin m, cellColPtr x i j ≠ j
  /-- The `m` column pointers in column `j` are pairwise distinct. -/
  colPtr_inj : Function.Injective (fun i : Fin m => cellColPtr x i j)
  /-- Every pointer in column `j` lands on a cell with value `false`. -/
  pointed_false : ∀ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = false

instance instDecidableIsValidCol {m : ℕ} (x : BitString (pointerBits m))
    (j : Fin (m + 1)) : Decidable (IsValidCol x j) :=
  decidable_of_iff
    ((∀ i : Fin m, cellVal x i j = true) ∧
      (∀ i : Fin m, cellColPtr x i j ≠ j) ∧
      (∀ i₁ i₂ : Fin m, cellColPtr x i₁ j = cellColPtr x i₂ j → i₁ = i₂) ∧
      (∀ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = false))
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- **The direct-pointer grid function** on `pointerBits m` input bits: evaluates to `true` iff
some column `j : Fin (m + 1)` is valid. -/
@[expose] def pointerFn (m : ℕ) : BooleanFunction (pointerBits m) :=
  fun x => decide (∃ j : Fin (m + 1), IsValidCol x j)

/-- Characterization of `pointerFn m x = true`. -/
theorem pointerFn_eq_true_iff {m : ℕ} (x : BitString (pointerBits m)) :
    pointerFn m x = true ↔ ∃ j : Fin (m + 1), IsValidCol x j := by
  simp [pointerFn]

/-- Characterization of `pointerFn m x = false`. -/
theorem pointerFn_eq_false_iff {m : ℕ} (x : BitString (pointerBits m)) :
    pointerFn m x = false ↔ ∀ j : Fin (m + 1), ¬ IsValidCol x j := by
  simp [pointerFn]

/-- In a valid column `j`, the column pointers `cellColPtr x · j` map `Fin m` bijectively onto
`Finset.univ.erase j`. -/
theorem IsValidCol.image_cellColPtr_eq_erase {m : ℕ} {x : BitString (pointerBits m)}
    {j : Fin (m + 1)} (h : IsValidCol x j) :
    (Finset.univ.image fun i : Fin m => cellColPtr x i j) = Finset.univ.erase j := by
  have himg_sub : (Finset.univ.image fun i : Fin m => cellColPtr x i j) ⊆ Finset.univ.erase j :=
    Finset.image_subset_iff.2 fun i _ => Finset.mem_erase.2 ⟨h.colPtr_ne i, Finset.mem_univ _⟩
  have hcard : (Finset.univ.image fun i : Fin m => cellColPtr x i j).card =
      (Finset.univ.erase j).card := by
    rw [Finset.card_image_of_injective _ h.colPtr_inj, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  exact Finset.eq_of_subset_of_card_le himg_sub hcard.ge

/-- **Uniqueness of the valid column**: at most one column can satisfy `IsValidCol x`. -/
theorem isValidCol_unique {m : ℕ} {x : BitString (pointerBits m)} {j₁ j₂ : Fin (m + 1)}
    (h₁ : IsValidCol x j₁) (h₂ : IsValidCol x j₂) : j₁ = j₂ := by
  by_contra hne
  have hj₂_mem : j₂ ∈ Finset.univ.image fun i : Fin m => cellColPtr x i j₁ := by
    rw [h₁.image_cellColPtr_eq_erase]
    exact Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hj₂_mem
  have hfalse := h₁.pointed_false i
  rw [hi] at hfalse
  exact Bool.noConfusion (hfalse.symm.trans (h₂.all_true (cellRowPtr x i j₁)))

/-! ### Quadratic deterministic query lower bound (`D(pointerFn m) ≥ m * (m + 3) / 2`) -/

section DeterministicLowerBound

variable {m : ℕ}

/-- State of the deterministic adversary for `pointerFn m`. Cell values and row pointers on touched
cells are determined from `(elim, zeroRow, colPtr)`: `(i, j)` has value `false` iff `j ∈ elim` and
`i = zeroRow j`, and its row pointer is `zeroRow (colPtr i j)`. -/
private structure AdvState (m : ℕ) where
  elim : Finset (Fin (m + 1))
  zeroRow : Fin (m + 1) → Fin m
  touched : Fin (m + 1) → Finset (Fin m)
  colPtr : Fin m → Fin (m + 1) → Fin (m + 1)

/-- Committed value of cell `(i, j)` in adversary state `st`. -/
private def AdvState.val (st : AdvState m) (i : Fin m) (j : Fin (m + 1)) : Bool :=
  !decide (j ∈ st.elim ∧ i = st.zeroRow j)

/-- Committed row pointer of cell `(i, j)` in adversary state `st`. -/
private def AdvState.rowPtr (st : AdvState m) (i : Fin m) (j : Fin (m + 1)) : Fin m :=
  st.zeroRow (st.colPtr i j)

/-- Invariant maintained by the deterministic adversary. -/
private structure AdvValid (st : AdvState m) : Prop where
  elim_card : st.elim.card ≤ m
  elim_zero : ∀ c ∈ st.elim, st.zeroRow c ∈ st.touched c
  touched_col : ∀ j, ∀ i ∈ st.touched j, st.colPtr i j ∈ st.elim
  alive_inj : ∀ a ∉ st.elim, Set.InjOn (fun i => st.colPtr i a) (st.touched a)
  elim_sum : st.elim.card * (st.elim.card + 1) / 2 ≤ ∑ c ∈ st.elim, (st.touched c).card

/-- Total number of touched cells in `st`. -/
private def AdvState.totalTouched (st : AdvState m) : ℕ :=
  ∑ a : Fin (m + 1), (st.touched a).card

/-- Input `x` agrees with `st` on every bit of every touched cell. -/
private def AdvState.Agrees (st : AdvState m) (x : BitString (pointerBits m)) : Prop :=
  ∀ i j, i ∈ st.touched j →
    ∀ off : Fin (cellBits m),
      x (pointerIndexEquiv m ((i, j), off)) =
        encodeCell (st.val i j) (st.rowPtr i j) (st.colPtr i j) off

/-- Every `mkGridInput` matching `st` on touched cells satisfies `st.Agrees`. -/
private theorem agrees_mkGridInput {st : AdvState m}
    {v : Fin m → Fin (m + 1) → Bool} {r : Fin m → Fin (m + 1) → Fin m}
    {c : Fin m → Fin (m + 1) → Fin (m + 1)}
    (hv : ∀ i j, i ∈ st.touched j → v i j = st.val i j)
    (hr : ∀ i j, i ∈ st.touched j → r i j = st.rowPtr i j)
    (hc : ∀ i j, i ∈ st.touched j → c i j = st.colPtr i j) :
    st.Agrees (mkGridInput v r c) := fun i j hij off => by
  rw [mkGridInput_apply, hv i j hij, hr i j hij, hc i j hij]

/-- Every alive column has at most `st.elim.card` touched rows. -/
private theorem AdvValid.card_touched_alive_le {st : AdvState m} (h : AdvValid st)
    {a : Fin (m + 1)} (ha : a ∉ st.elim) : (st.touched a).card ≤ st.elim.card := by
  have himg_sub : (st.touched a).image (fun i => st.colPtr i a) ⊆ st.elim :=
    Finset.image_subset_iff.2 fun i hi => h.touched_col a i hi
  calc (st.touched a).card
      = ((st.touched a).image (fun i => st.colPtr i a)).card :=
        (Finset.card_image_of_injOn (h.alive_inj a ha)).symm
    _ ≤ st.elim.card := Finset.card_le_card himg_sub

/-- Every valid adversary state admits a consistent completion where `pointerFn m` is `true`. -/
private theorem AdvValid.exists_true_completion (hm : 1 ≤ m) {st : AdvState m} (h : AdvValid st) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = true := by
  classical
  obtain ⟨jstar, -, hjstar⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show st.elim.card < (Finset.univ : Finset (Fin (m + 1))).card by
      simpa using Nat.lt_succ_of_le h.elim_card)
  have hfree : ∀ c : Fin (m + 1), c ∉ st.elim → c ≠ jstar → ∃ i : Fin m, i ∉ st.touched c := by
    intro c hc hne
    have hcard_elim : st.elim.card < m := by
      have : (insert jstar (insert c st.elim)).card ≤ m + 1 := by
        simpa using Finset.card_le_univ (insert jstar (insert c st.elim))
      rw [Finset.card_insert_of_notMem (by simp [hjstar, Ne.symm hne]),
        Finset.card_insert_of_notMem hc] at this
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (st.touched c).card < (Finset.univ : Finset (Fin m)).card by
        simpa using (h.card_touched_alive_le hc).trans_lt hcard_elim)
    exact ⟨i, hi⟩
  let zRow (c : Fin (m + 1)) : Fin m :=
    if hc : c ∈ st.elim then st.zeroRow c
    else if hne : c = jstar then ⟨0, hm⟩ else (hfree c hc hne).choose
  let U : Finset (Fin m) := Finset.univ \ st.touched jstar
  let usedCols : Finset (Fin (m + 1)) := (st.touched jstar).image (fun i => st.colPtr i jstar)
  let R : Finset (Fin (m + 1)) := (Finset.univ.erase jstar) \ usedCols
  have hused_sub : usedCols ⊆ Finset.univ.erase jstar := Finset.image_subset_iff.2 fun i hi =>
    Finset.mem_erase.2 ⟨fun heq => hjstar (heq ▸ h.touched_col jstar i hi), Finset.mem_univ _⟩
  have hcard_UR : U.card = R.card := by
    have h2 : usedCols.card = (st.touched jstar).card :=
      Finset.card_image_of_injOn (h.alive_inj jstar hjstar)
    finset_card
  let e : U ≃ R := Finset.equivOfCardEq hcard_UR
  let cJ (i : Fin m) : Fin (m + 1) :=
    if hi : i ∈ st.touched jstar then st.colPtr i jstar
    else (e ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩⟩).val
  have hcJ_ne (i : Fin m) : cJ i ≠ jstar := by
    by_cases hi : i ∈ st.touched jstar
    · simpa only [cJ, hi, ↓reduceDIte] using
        fun (heq : st.colPtr i jstar = jstar) => hjstar (heq ▸ h.touched_col jstar i hi)
    · simpa only [cJ, hi, ↓reduceDIte] using
        (Finset.mem_erase.1 (Finset.mem_sdiff.1 (e ⟨i, _⟩).property).1).1
  let v (i : Fin m) (j : Fin (m + 1)) : Bool :=
    if i ∈ st.touched j then st.val i j else decide (j = jstar)
  let cPtr (i : Fin m) (j : Fin (m + 1)) : Fin (m + 1) :=
    if j = jstar then cJ i else st.colPtr i j
  let rPtr (i : Fin m) (j : Fin (m + 1)) : Fin m :=
    if j = jstar then zRow (cJ i) else st.rowPtr i j
  refine ⟨mkGridInput v rPtr cPtr, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun i j hij => by
      rcases eq_or_ne j jstar with rfl | hj
      · simp [rPtr, cJ, hij, zRow, h.touched_col j i hij, AdvState.rowPtr]
      · simp [rPtr, hj])
    (fun i j hij => by
      rcases eq_or_ne j jstar with rfl | hj
      · simp [cPtr, cJ, hij]
      · simp [cPtr, hj]), ?_⟩
  rw [pointerFn_eq_true_iff]
  refine ⟨jstar, ⟨fun i => by
      by_cases hi : i ∈ st.touched jstar <;> simp [v, hi, AdvState.val, hjstar],
    fun i => by simpa [cPtr] using hcJ_ne i,
    fun i₁ i₂ heq => ?_,
    fun i => ?_⟩⟩
  · simp only [cellColPtr_mkGridInput, cPtr, ↓reduceIte, cJ] at heq
    by_cases h₁ : i₁ ∈ st.touched jstar <;> by_cases h₂ : i₂ ∈ st.touched jstar <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · exact h.alive_inj jstar hjstar h₁ h₂ heq
    · exact absurd (heq ▸ Finset.mem_image_of_mem (fun r => st.colPtr r jstar) h₁)
        (Finset.mem_sdiff.1 (e ⟨i₂, _⟩).property).2
    · exact absurd (heq.symm ▸ Finset.mem_image_of_mem (fun r => st.colPtr r jstar) h₂)
        (Finset.mem_sdiff.1 (e ⟨i₁, _⟩).property).2
    · exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · simp only [cellRowPtr_mkGridInput, cellColPtr_mkGridInput, cellVal_mkGridInput,
      cPtr, rPtr, ↓reduceIte]
    by_cases hc : cJ i ∈ st.elim
    · simp [zRow, hc, v, AdvState.val, h.elim_zero _ hc]
    · have hnot : (hfree (cJ i) hc (hcJ_ne i)).choose ∉ st.touched (cJ i) :=
        (hfree (cJ i) hc (hcJ_ne i)).choose_spec
      simp [zRow, hc, hcJ_ne i, v, hnot]

/-- Whenever `totalTouched st < m * (m + 3) / 2`, there is a consistent completion where
`pointerFn m` is `false`. -/
private theorem AdvValid.exists_false_completion {st : AdvState m} (h : AdvValid st)
    (hlt : st.totalTouched < m * (m + 3) / 2) :
    ∃ x : BitString (pointerBits m), st.Agrees x ∧ pointerFn m x = false := by
  classical
  let v (i : Fin m) (j : Fin (m + 1)) : Bool := if i ∈ st.touched j then st.val i j else false
  refine ⟨mkGridInput v st.rowPtr st.colPtr, agrees_mkGridInput (fun i j hij => by simp [v, hij])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl), (pointerFn_eq_false_iff _).2 fun j hj => ?_⟩
  by_cases hje : j ∈ st.elim
  · have htrue := hj.all_true (st.zeroRow j)
    simp [v, h.elim_zero j hje, AdvState.val, hje] at htrue
  · have hltm : (st.touched j).card < m := by
      have hle := h.card_touched_alive_le hje
      by_contra hge
      have heq_m : (st.touched j).card = m :=
        le_antisymm (by simpa using Finset.card_le_univ (st.touched j)) (by omega)
      have helim_m : st.elim.card = m := by have := h.elim_card; omega
      have htot : (st.touched j).card + ∑ c ∈ st.elim, (st.touched c).card ≤ st.totalTouched := by
        rw [← Finset.sum_insert (f := fun c => (st.touched c).card) hje]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hsum := h.elim_sum
      rw [helim_m] at hsum
      have harith : m * (m + 3) / 2 = m + m * (m + 1) / 2 := by
        rw [show m * (m + 3) = 2 * m + m * (m + 1) by ring, Nat.mul_add_div (by omega)]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (st.touched j).card < (Finset.univ : Finset (Fin m)).card by simpa using hltm)
    have htrue := hj.all_true i
    simp [v, hi] at htrue

/-- Updating column `a`'s touched set by inserting an untouched row `i` increments `totalTouched`
by `1`. -/
private theorem sum_card_update_insert {touched : Fin (m + 1) → Finset (Fin m)}
    {a : Fin (m + 1)} {i : Fin m} (hi : i ∉ touched a) :
    ∑ c : Fin (m + 1), (Function.update touched a (insert i (touched a)) c).card =
      (∑ c : Fin (m + 1), (touched c).card) + 1 := by
  classical
  have hsplit (f : Fin (m + 1) → ℕ) :
      ∑ c : Fin (m + 1), f c = f a + ∑ c ∈ Finset.univ.erase a, f c :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  rw [hsplit, hsplit]
  have hrest : ∑ c ∈ Finset.univ.erase a,
      (Function.update touched a (insert i (touched a)) c).card =
      ∑ c ∈ Finset.univ.erase a, (touched c).card :=
    Finset.sum_congr rfl fun c hc => by simp [Function.update_of_ne (Finset.mem_erase.1 hc).1]
  rw [hrest, Function.update_self, Finset.card_insert_of_notMem hi]
  omega

/-- Shared validity and backward-agreement wrapper for an adversary step touching `(i, a)`. -/
private theorem AdvValid.step_of_update {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a)
    (elim' : Finset (Fin (m + 1))) (zeroRow' : Fin (m + 1) → Fin m) (target : Fin (m + 1))
    (hsub : st.elim ⊆ elim') (htarget : target ∈ elim') (hcard : elim'.card ≤ m)
    (hzero_eq : ∀ c ∈ st.elim, zeroRow' c = st.zeroRow c)
    (hval_eq : ∀ r c, r ∈ st.touched c →
      decide (c ∈ elim' ∧ r = zeroRow' c) = decide (c ∈ st.elim ∧ r = st.zeroRow c))
    (helim_zero : ∀ c ∈ elim',
      zeroRow' c ∈ Function.update st.touched a (insert i (st.touched a)) c)
    (halive_a : a ∉ elim' →
      Set.InjOn (fun r => if r = i then target else st.colPtr r a)
        ((insert i (st.touched a) : Finset (Fin m)) : Set (Fin m)))
    (hsum : elim'.card * (elim'.card + 1) / 2 ≤
      ∑ c ∈ elim', (Function.update st.touched a (insert i (st.touched a)) c).card) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  let st' : AdvState m :=
    { elim := elim'
      zeroRow := zeroRow'
      touched := Function.update st.touched a (insert i (st.touched a))
      colPtr := fun r c => if r = i ∧ c = a then target else st.colPtr r c }
  refine ⟨st', ⟨hcard, helim_zero, ?_, ?_, hsum⟩, sum_card_update_insert hi, by simp [st'], ?_⟩
  · intro c r hr
    by_cases hca : c = a
    · subst hca
      simp only [st', Function.update_self, Finset.mem_insert] at hr ⊢
      rcases hr with rfl | hr
      · simp [htarget]
      · have hne : r ≠ i := fun heq => hi (heq ▸ hr)
        simp [hne, hsub (h.touched_col c r hr)]
    · simp only [st', Function.update_of_ne hca] at hr ⊢
      simp [hca, hsub (h.touched_col c r hr)]
  · intro b hb r₁ hr₁ r₂ hr₂ heq
    by_cases hba : b = a
    · subst hba
      simp only [st', Function.update_self, and_true] at hr₁ hr₂ heq
      exact halive_a hb hr₁ hr₂ heq
    · simp only [st', Function.update_of_ne hba, hba, and_false, ↓reduceIte] at hr₁ hr₂ heq
      exact h.alive_inj b (fun hm => hb (hsub hm)) hr₁ hr₂ heq
  · intro x hx r c hrc off
    have hmem' : r ∈ st'.touched c := by
      by_cases hca : c = a
      · subst hca; simp [st', hrc]
      · simp [st', Function.update_of_ne hca, hrc]
    have hne : ¬ (r = i ∧ c = a) := fun ⟨hr, hc⟩ => hi (hr ▸ hc ▸ hrc)
    have hcol : st'.colPtr r c = st.colPtr r c := by simp [st', hne]
    have hrow : st'.rowPtr r c = st.rowPtr r c := by
      simp only [AdvState.rowPtr, hcol]
      exact hzero_eq _ (h.touched_col c r hrc)
    have hval : st'.val r c = st.val r c := by simp [AdvState.val, st', hval_eq r c hrc]
    simpa only [hval, hrow, hcol] using hx r c hmem' off

/-- One adversary step on an untouched cell `(i, a)`: advances to a valid state `st'` with
`st'.totalTouched = st.totalTouched + 1` and backward agreement. -/
private theorem AdvValid.step_untouched {st : AdvState m} (h : AdvValid st)
    {i : Fin m} {a : Fin (m + 1)} (hi : i ∉ st.touched a) :
    ∃ st' : AdvState m, AdvValid st' ∧
      st'.totalTouched = st.totalTouched + 1 ∧
      i ∈ st'.touched a ∧
      (∀ x, st'.Agrees x → st.Agrees x) := by
  classical
  by_cases ha : a ∈ st.elim
  · exact h.step_of_update hi st.elim st.zeroRow a subset_rfl ha h.elim_card (fun _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun c hc => by
        rcases eq_or_ne c a with rfl | hca
        · simp [h.elim_zero c hc]
        · simp [hca, h.elim_zero c hc])
      (fun hna => absurd ha hna)
      (h.elim_sum.trans (Finset.sum_le_sum fun c _ => by
        rcases eq_or_ne c a with rfl | hca
        · simp [Finset.card_insert_of_notMem hi]
        · simp [hca]))
  · by_cases hlt : (st.touched a).card < st.elim.card
    · obtain ⟨cstar, hcstar_elim, hcstar_fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_image_le.trans_lt hlt :
          ((st.touched a).image fun r => st.colPtr r a).card < st.elim.card)
      refine h.step_of_update hi st.elim st.zeroRow cstar subset_rfl hcstar_elim h.elim_card
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun c hc => by simp [show c ≠ a from fun e => ha (e ▸ hc), h.elim_zero c hc])
        (fun _ => ?_)
        (h.elim_sum.trans (le_of_eq (Finset.sum_congr rfl fun c hc => by
          simp [show c ≠ a from fun e => ha (e ▸ hc)])))
      rw [Finset.coe_insert, Set.injOn_insert (Finset.mem_coe.not.2 hi)]
      refine ⟨(h.alive_inj a ha).congr fun r hr => by
          simp [show r ≠ i from fun e => hi (e ▸ hr)],
        fun himg => ?_⟩
      obtain ⟨r, hr, hr_eq⟩ := himg
      have hne : r ≠ i := fun e => hi (e ▸ hr)
      simp only [hne, ↓reduceIte] at hr_eq
      exact hcstar_fresh (hr_eq ▸ Finset.mem_image_of_mem (fun r => st.colPtr r a) hr)
    · have heq_len : (st.touched a).card = st.elim.card :=
        le_antisymm (h.card_touched_alive_le ha) (Nat.not_lt.1 hlt)
      have hlt_m : st.elim.card < m := by
        have := Finset.card_lt_card
          (Finset.ssubset_univ_iff.2 fun (hu : st.touched a = Finset.univ) =>
            hi (hu ▸ Finset.mem_univ i))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      refine h.step_of_update hi (insert a st.elim) (Function.update st.zeroRow a i) a
        (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
        (by rw [Finset.card_insert_of_notMem ha]; omega)
        (fun c hc => Function.update_of_ne (show c ≠ a from fun e => ha (e ▸ hc)) _ _)
        (fun r c hrc => by
          rcases eq_or_ne c a with rfl | hca
          · simp [ha, show r ≠ i from fun e => hi (e ▸ hrc)]
          · simp [hca])
        (fun c hc => by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · simp
          · simp [show c ≠ a from fun e => ha (e ▸ hc), h.elim_zero c hc])
        (fun hna => absurd (Finset.mem_insert_self _ _) hna) ?_
      have hrest : ∑ c ∈ st.elim,
          (Function.update st.touched a (insert i (st.touched a)) c).card =
          ∑ c ∈ st.elim, (st.touched c).card :=
        Finset.sum_congr rfl fun c hc => by simp [show c ≠ a from fun e => ha (e ▸ hc)]
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Function.update_self,
        Finset.card_insert_of_notMem hi, heq_len, hrest]
      have hsum := h.elim_sum
      set k := st.elim.card
      have htri : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
        rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) by ring,
          Nat.mul_add_div (by omega)]
      omega

/-- Core induction: any subtree computing `pointerFn m` on all inputs agreeing with a valid
adversary state `st` satisfies `m * (m + 3) / 2 ≤ t.depth + st.totalTouched`. -/
private theorem adv_depth_add_touched (hm : 1 ≤ m) :
    ∀ (t : DecisionTree (Fin (pointerBits m)) Bool) (st : AdvState m),
      AdvValid st →
      (∀ x, st.Agrees x → t.eval x = pointerFn m x) →
      m * (m + 3) / 2 ≤ t.depth + st.totalTouched
  | .leaf b, st, hvalid, heval => by
    by_contra hlt
    simp only [depth, zero_add, not_le] at hlt
    obtain ⟨xT, hAT, hT⟩ := hvalid.exists_true_completion hm
    obtain ⟨xF, hAF, hF⟩ := hvalid.exists_false_completion hlt
    exact Bool.noConfusion (((heval xT hAT).trans hT).symm.trans ((heval xF hAF).trans hF))
  | .node idx t₀ t₁, st, hvalid, heval => by
    rcases hdec : (pointerIndexEquiv m).symm idx with ⟨⟨i, a⟩, off⟩
    have hidx : idx = pointerIndexEquiv m ((i, a), off) := by rw [← hdec, Equiv.apply_symm_apply]
    obtain ⟨st', hvalid', htot', hmem', hagree⟩ : ∃ st' : AdvState m, AdvValid st' ∧
        st'.totalTouched ≤ st.totalTouched + 1 ∧ i ∈ st'.touched a ∧
        (∀ x, st'.Agrees x → st.Agrees x) := by
      by_cases hmem : i ∈ st.touched a
      · exact ⟨st, hvalid, Nat.le_succ _, hmem, fun _ hx => hx⟩
      · obtain ⟨st', hv, ht, hm', ha⟩ := hvalid.step_untouched hmem
        exact ⟨st', hv, ht.le, hm', ha⟩
    let bit := encodeCell (st'.val i a) (st'.rowPtr i a) (st'.colPtr i a) off
    have hval (b : Bool) (hbit : bit = b) (x) (hx : st'.Agrees x) :
        (cond b t₁ t₀).eval x = pointerFn m x := by
      have hxi : x idx = b := by rw [hidx, ← hbit]; exact hx i a hmem' off
      cases b <;> simpa [eval, hxi] using heval x (hagree x hx)
    have ih : m * (m + 3) / 2 ≤ (cond bit t₁ t₀).depth + st'.totalTouched := by
      cases hbit : bit
      · exact adv_depth_add_touched hm t₀ st' hvalid' (hval false hbit)
      · exact adv_depth_add_touched hm t₁ st' hvalid' (hval true hbit)
    have hdepth : (cond bit t₁ t₀).depth + 1 ≤ (DecisionTree.node idx t₀ t₁).depth := by
      cases bit <;> simp [depth]
    omega

/-- **Deterministic query lower bound for `pointerFn m`**: for every `m : ℕ`,
`m * (m + 3) / 2 ≤ D(pointerFn m)`. -/
theorem le_complexity_pointerFn (m : ℕ) :
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [DecisionTree.le_complexity_iff]
    intro t ht
    let st₀ : AdvState m :=
      { elim := ∅
        zeroRow := fun _ => ⟨0, hm⟩
        touched := fun _ => ∅
        colPtr := fun _ _ => 0 }
    have hvalid₀ : AdvValid st₀ :=
      ⟨by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀]⟩
    have h := adv_depth_add_touched hm t st₀ hvalid₀ (fun x _ => ht x)
    have htot₀ : st₀.totalTouched = 0 := by simp [AdvState.totalTouched, st₀]
    omega

end DeterministicLowerBound

/-! ### Unambiguous 1-certificate and two-sided certificate upper bounds -/

/-- Canonical `1`-certificate bit set for a valid column `j` on input `x`: all bits of column `j`,
plus the `m` value bits pointed to by column `j`. -/
private def oneCertSet {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    Finset (Fin (pointerBits m)) :=
  (Finset.univ.biUnion fun i : Fin m => cellBitSet m i j) ∪
    (Finset.univ.image fun i : Fin m => valBit m (cellRowPtr x i j) (cellColPtr x i j))

/-- Agreement with `x` on `oneCertSet x j` preserves validity of column `j`. -/
private theorem isValidCol_of_eqOn_oneCertSet {m : ℕ} {x y : BitString (pointerBits m)}
    {j : Fin (m + 1)} (hj : IsValidCol x j)
    (hy : ∀ idx ∈ oneCertSet x j, y idx = x idx) : IsValidCol y j := by
  have hcell : ∀ i : Fin m, ∀ idx ∈ cellBitSet m i j, y idx = x idx := fun i idx hidx =>
    hy idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
  refine ⟨fun i => (cellVal_eq_of_eqOn_cellBitSet (hcell i)).trans (hj.all_true i),
    fun i => by rw [cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]; exact hj.colPtr_ne i,
    fun i₁ i₂ heq => by
      dsimp only at heq
      rw [cellColPtr_eq_of_eqOn_cellBitSet (hcell i₁),
        cellColPtr_eq_of_eqOn_cellBitSet (hcell i₂)] at heq
      exact hj.colPtr_inj heq,
    fun i => by
      rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
      have hv : cellVal y (cellRowPtr x i j) (cellColPtr x i j) =
          cellVal x (cellRowPtr x i j) (cellColPtr x i j) :=
        hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact hv.trans (hj.pointed_false i)⟩

/-- Cardinality bound `(oneCertSet x j).card ≤ m * cellBits m + m`. -/
private theorem card_oneCertSet_le {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    (oneCertSet x j).card ≤ m * cellBits m + m := by
  have h1 : (Finset.univ.biUnion fun i : Fin m => cellBitSet m i j).card ≤ m * cellBits m :=
    Finset.card_biUnion_le.trans (by simp [card_cellBitSet])
  have h2 : (Finset.univ.image fun i : Fin m =>
      valBit m (cellRowPtr x i j) (cellColPtr x i j)).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- **Near-linear unambiguous 1-certificate upper bound**: for every `m : ℕ`,
`UP₁(pointerFn m) ≤ m * cellBits m + m = O(m log m)`. -/
theorem unambiguousCertificateComplexityFor_pointerFn_true_le (m : ℕ) :
    unambiguousCertificateComplexityFor (pointerFn m) true ≤ m * cellBits m + m := by
  classical
  let oneCert : BitString (pointerBits m) → PartialAssignment (pointerBits m) := fun x =>
    if h : ∃ j : Fin (m + 1), IsValidCol x j then restrict x (oneCertSet x h.choose)
    else ofBitString x
  let 𝒞 := (Finset.univ.filter fun x : BitString (pointerBits m) => pointerFn m x = true).image
    oneCert
  refine unambiguousCertificateComplexityFor_le (𝒞 := 𝒞) ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hfx : pointerFn m x = true := (Finset.mem_filter.1 hx).2
    have hex : ∃ j : Fin (m + 1), IsValidCol x j := (pointerFn_eq_true_iff x).1 hfx
    simp only [oneCert, hex, ↓reduceDIte]
    refine ⟨by simpa [size] using card_oneCertSet_le x hex.choose, ?_⟩
    rw [← hfx, ← isCertificate_iff_forces_restrict]
    intro y hy
    rw [hfx, pointerFn_eq_true_iff]
    exact ⟨hex.choose, isValidCol_of_eqOn_oneCertSet hex.choose_spec hy⟩
  · intro y hy
    have hey : ∃ j : Fin (m + 1), IsValidCol y j := (pointerFn_eq_true_iff y).1 hy
    refine ⟨oneCert y, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩),
      ?_⟩, ?_⟩
    · simp only [oneCert, hey, ↓reduceDIte]
      exact agrees_restrict_iff.2 fun _ _ => rfl
    · rintro C ⟨hC, hA⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      have hex : ∃ j : Fin (m + 1), IsValidCol x j :=
        (pointerFn_eq_true_iff x).1 (Finset.mem_filter.1 hx).2
      simp only [oneCert, hex, hey, ↓reduceDIte] at hA ⊢
      have hyx : ∀ idx ∈ oneCertSet x hex.choose, y idx = x idx := agrees_restrict_iff.1 hA
      have hj_eq : hex.choose = hey.choose :=
        isValidCol_unique (isValidCol_of_eqOn_oneCertSet hex.choose_spec hyx) hey.choose_spec
      have hset_eq : oneCertSet x hex.choose = oneCertSet y hey.choose := by
        rw [← hj_eq]
        have hcell : ∀ i : Fin m, ∀ idx ∈ cellBitSet m i hex.choose, y idx = x idx :=
          fun i idx hidx =>
            hyx idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
        unfold oneCertSet
        congr 1
        refine Finset.image_congr fun i _ => ?_
        rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
      funext idx
      by_cases hidx : idx ∈ oneCertSet x hex.choose
      · have hidx' : idx ∈ oneCertSet y hey.choose := hset_eq ▸ hidx
        simp [restrict, hidx, hidx', hyx idx hidx]
      · have hidx' : idx ∉ oneCertSet y hey.choose := hset_eq ▸ hidx
        simp [restrict, hidx, hidx']

/-- Every `0`-input column `j` with `¬ IsValidCol x j` is refuted by a bit set of size at most
`2 * cellBits m`. -/
private theorem exists_col_refutation {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1))
    (hnv : ¬ IsValidCol x j) :
    ∃ T : Finset (Fin (pointerBits m)), T.card ≤ 2 * cellBits m ∧
      ∀ y : BitString (pointerBits m), (∀ idx ∈ T, y idx = x idx) → ¬ IsValidCol y j := by
  classical
  have hpos := cellBits_pos m
  by_cases h1 : ∀ i : Fin m, cellVal x i j = true
  · by_cases h2 : ∀ i : Fin m, cellColPtr x i j ≠ j
    · by_cases h3 : Function.Injective (fun i : Fin m => cellColPtr x i j)
      · have h4 : ∃ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = true := by
          by_contra! hall
          exact hnv ⟨h1, h2, h3, fun i => Bool.eq_false_iff.2 (hall i)⟩
        obtain ⟨i, hi⟩ := h4
        refine ⟨cellBitSet m i j ∪ {valBit m (cellRowPtr x i j) (cellColPtr x i j)}, ?_,
          fun y hy hyj => ?_⟩
        · have hle := (Finset.card_union_le (cellBitSet m i j)
              {valBit m (cellRowPtr x i j) (cellColPtr x i j)}).trans
            (Nat.add_le_add_left (Finset.card_singleton _).le _)
          rw [card_cellBitSet] at hle; omega
        · have hcell : ∀ idx ∈ cellBitSet m i j, y idx = x idx :=
            fun idx hidx => hy idx (Finset.mem_union_left _ hidx)
          have hfalse := hyj.pointed_false i
          rw [cellRowPtr_eq_of_eqOn_cellBitSet hcell,
            cellColPtr_eq_of_eqOn_cellBitSet hcell] at hfalse
          have hv : cellVal y (cellRowPtr x i j) (cellColPtr x i j) =
              cellVal x (cellRowPtr x i j) (cellColPtr x i j) :=
            hy _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          exact Bool.noConfusion ((hv.symm.trans hfalse).symm.trans hi)
      · obtain ⟨i₁, i₂, heq, hne⟩ : ∃ i₁ i₂, cellColPtr x i₁ j = cellColPtr x i₂ j ∧ i₁ ≠ i₂ := by
          simpa [Function.Injective] using h3
        refine ⟨cellBitSet m i₁ j ∪ cellBitSet m i₂ j, ?_, fun y hy hyj => ?_⟩
        · have hle := Finset.card_union_le (cellBitSet m i₁ j) (cellBitSet m i₂ j)
          rw [card_cellBitSet, card_cellBitSet] at hle; omega
        · have hc₁ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_left _ hidx))
          have hc₂ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_right _ hidx))
          exact hne (hyj.colPtr_inj (hc₁.trans (heq.trans hc₂.symm)))
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      refine ⟨cellBitSet m i j, by rw [card_cellBitSet]; omega, fun y hy hyj =>
        hyj.colPtr_ne i ((cellColPtr_eq_of_eqOn_cellBitSet hy).trans hi)⟩
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    refine ⟨{valBit m i j}, by simp; omega, fun y hy hyj => ?_⟩
    have hv : cellVal y i j = cellVal x i j := hy _ (Finset.mem_singleton_self _)
    exact hi (hv.symm.trans (hyj.all_true i))

/-- **Near-linear certificate complexity upper bound**: for every `m : ℕ`,
`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m = O(m log m)`. -/
theorem certificateComplexity_pointerFn_le (m : ℕ) :
    certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m := by
  classical
  refine Finset.sup_le fun x _ => ?_
  by_cases hval : pointerFn m x = true
  · obtain ⟨jstar, hjstar⟩ := (pointerFn_eq_true_iff x).1 hval
    have hcert : IsCertificate (pointerFn m) x (oneCertSet x jstar) := fun y hy => by
      rw [hval, pointerFn_eq_true_iff]
      exact ⟨jstar, isValidCol_of_eqOn_oneCertSet hjstar hy⟩
    have hpos := cellBits_pos m
    have hcard := card_oneCertSet_le x jstar
    have hle := certificateComplexityAt_le hcert
    nlinarith
  · have hfalse : pointerFn m x = false := Bool.eq_false_iff.2 hval
    have hnv : ∀ j : Fin (m + 1), ¬ IsValidCol x j := (pointerFn_eq_false_iff x).1 hfalse
    choose T hTcard hTref using fun j => exists_col_refutation x j (hnv j)
    have hcert : IsCertificate (pointerFn m) x (Finset.univ.biUnion T) := fun y hy => by
      rw [hfalse, pointerFn_eq_false_iff]
      intro j
      exact hTref j y fun idx hidx =>
        hy idx (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hidx⟩)
    refine (certificateComplexityAt_le hcert).trans ?_
    calc (Finset.univ.biUnion T).card
        ≤ ∑ j : Fin (m + 1), (T j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (m + 1), (2 * cellBits m) := Finset.sum_le_sum fun j _ => hTcard j
      _ = 2 * (m + 1) * cellBits m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-! ### Tight polylogarithmic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations -/

/-- For `m ≥ 1`, `cellBits m` is bounded by `3 * (Nat.log 2 D(pointerFn m) + 1)`. -/
private theorem cellBits_le_three_mul_log_complexity {m : ℕ} (hm : 1 ≤ m) :
    cellBits m ≤ 3 * (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) := by
  have hD := le_complexity_pointerFn m
  have hm1_le_D : m + 1 ≤ DecisionTree.complexity (pointerFn m) := by
    have : 2 * (m + 1) ≤ m * (m + 3) := by nlinarith
    omega
  have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  have h2 : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) (m + 1)).le
  have h3 : Nat.log 2 (m + 1) ≤ Nat.log 2 (DecisionTree.complexity (pointerFn m)) :=
    Nat.log_mono_right hm1_le_D
  unfold cellBits
  omega

/-- For all `m : ℕ`, `m * m ≤ 2 * D(pointerFn m)`. -/
private theorem sq_le_two_mul_complexity_pointerFn (m : ℕ) :
    m * m ≤ 2 * DecisionTree.complexity (pointerFn m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hD := le_complexity_pointerFn m
    have hm3 : m * (m + 3) = m * m + 3 * m := by ring
    omega

/-- Squaring a bound `x ≤ k * m * (Nat.log 2 D + 1)` with `m * m ≤ 2 * D`. -/
private theorem sq_le_of_le_mul_log {x m D : ℕ} (k : ℕ)
    (hx : x ≤ k * m * (Nat.log 2 D + 1)) (hsq : m * m ≤ 2 * D) :
    x ^ 2 ≤ 2 * k ^ 2 * D * (Nat.log 2 D + 1) ^ 2 :=
  calc x ^ 2
      ≤ (k * m * (Nat.log 2 D + 1)) ^ 2 := Nat.pow_le_pow_left hx 2
    _ = k ^ 2 * (m * m) * (Nat.log 2 D + 1) ^ 2 := by ring
    _ ≤ k ^ 2 * (2 * D) * (Nat.log 2 D + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k ^ 2) hsq)
    _ = 2 * k ^ 2 * D * (Nat.log 2 D + 1) ^ 2 := by ring

/-- **Polylogarithmic quadratic separation between deterministic query complexity and unambiguous
1-certificate complexity** ([GoosPitassiWatson2018], Theorem 5;
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2): for every `m : ℕ`,
`UP₁(pointerFn m)² ≤ 32 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`,
i.e., `D(pointerFn m) = Ω̃(UP₁(pointerFn m)²)`. -/
theorem unambiguousCertificateComplexityFor_pointerFn_sq_le (m : ℕ) :
    unambiguousCertificateComplexityFor (pointerFn m) true ^ 2 ≤
      32 * DecisionTree.complexity (pointerFn m) *
        (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hup := unambiguousCertificateComplexityFor_pointerFn_true_le 0
    simp only [zero_mul, add_zero, Nat.le_zero] at hup
    simp [hup]
  · have hcb := cellBits_le_three_mul_log_complexity hm
    have h := unambiguousCertificateComplexityFor_pointerFn_true_le m
    exact sq_le_of_le_mul_log 4 (by nlinarith) (sq_le_two_mul_complexity_pointerFn m)

/-- **Polylogarithmic quadratic separation between deterministic query complexity and two-sided
certificate complexity**: for every `m : ℕ`,
`C(pointerFn m)² ≤ 288 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`,
i.e., `D(pointerFn m) = Ω̃(C(pointerFn m)²)`. -/
theorem certificateComplexity_pointerFn_sq_le (m : ℕ) :
    certificateComplexity (pointerFn m) ^ 2 ≤
      288 * DecisionTree.complexity (pointerFn m) *
        (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc : certificateComplexity (pointerFn 0) = 0 := Nat.eq_zero_of_le_zero
      (by simpa [pointerBits] using certificateComplexity_le_card (pointerFn 0))
    simp [hc]
  · have hcb := cellBits_le_three_mul_log_complexity hm
    have h := certificateComplexity_pointerFn_le m
    exact sq_le_of_le_mul_log 12 (by nlinarith) (sq_le_two_mul_complexity_pointerFn m)

/-- Any sequence `X m` satisfying `X m ^ 2 ≤ 288 * D m * (Nat.log 2 (D m) + 1) ^ 2` with
`D m → ∞` eventually satisfies `(X m : ℝ) < (D m : ℝ) ^ α` for every `α > 1 / 2`. -/
private theorem eventually_lt_rpow_of_sq_le_mul_log_sq {X D : ℕ → ℕ}
    (hX : ∀ m, X m ^ 2 ≤ 288 * D m * (Nat.log 2 (D m) + 1) ^ 2)
    (hD_top : Filter.Tendsto D Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (X m : ℝ) < (D m : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  set ε : ℝ := α₀ - 1 / 2
  have hε : 0 < ε := by simp only [ε, α₀]; linarith [lt_min hα (by norm_num : (1 / 2 : ℝ) < 1)]
  have hlim := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 60)))
  filter_upwards [hD_top.eventually_ge_atTop (max 16 (Nat.ceil M))] with m hm
  have hd16 : 16 ≤ D m := (le_max_left 16 (Nat.ceil M)).trans hm
  have hdM : M ≤ (D m : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right 16 (Nat.ceil M)).trans hm)
  have hd_pos : (0 : ℝ) < (D m : ℝ) := by cast_linarith [hd16]
  have hlog_mul : 60 * Real.log (D m : ℝ) < (D m : ℝ) ^ ε := by
    have hbd := hM (D m : ℝ) hdM
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hd_pos _)] at hbd
    linarith
  have hlog2 : (Nat.log 2 (D m) : ℝ) ≤ 2 * Real.log (D m : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (D m) ≤ (D m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : D m ≠ 0)
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle
    have : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (D m : ℝ) := by
    have hle := Real.log_le_log (Real.exp_pos 1)
      (by cast_linarith [hd16, Real.exp_one_lt_d9] : Real.exp 1 ≤ (D m : ℝ))
    rwa [Real.log_exp] at hle
  have hfac : (Nat.log 2 (D m) + 1 : ℝ) < (D m : ℝ) ^ ε / 20 := by linarith
  have hX_sq : (X m : ℝ) ^ 2 ≤ 288 * (D m : ℝ) * (Nat.log 2 (D m) + 1 : ℝ) ^ 2 := by
    exact_mod_cast hX m
  have hpow_eq : (D m : ℝ) * ((D m : ℝ) ^ ε) ^ 2 = ((D m : ℝ) ^ α₀) ^ 2 := by
    rw [← Real.rpow_natCast ((D m : ℝ) ^ ε) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
      ← Real.rpow_one_add' hd_pos.le (by positivity : (1 : ℝ) + ε * 2 ≠ 0),
      ← Real.rpow_natCast ((D m : ℝ) ^ α₀) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    congr 1; simp only [ε]; ring
  have hα_le : (D m : ℝ) ^ α₀ ≤ (D m : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by cast_linarith [hd16]) (min_le_left α 1)
  have hlt_sq : (X m : ℝ) ^ 2 < ((D m : ℝ) ^ α) ^ 2 := by
    have h1 : 288 * (Nat.log 2 (D m) + 1 : ℝ) ^ 2 < ((D m : ℝ) ^ ε) ^ 2 := by nlinarith
    have h2 : (X m : ℝ) ^ 2 < ((D m : ℝ) ^ α₀) ^ 2 := by nlinarith
    have h3 : ((D m : ℝ) ^ α₀) ^ 2 ≤ ((D m : ℝ) ^ α) ^ 2 := by
      nlinarith [Real.rpow_pos_of_pos hd_pos α₀]
    linarith
  nlinarith [Real.rpow_pos_of_pos hd_pos α]

/-- Deterministic query complexity of `pointerFn m` tends to `∞` as `m → ∞`. -/
private theorem tendsto_complexity_pointerFn :
    Filter.Tendsto (fun m => DecisionTree.complexity (pointerFn m)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m => by
    dsimp only [id]
    have hD := le_complexity_pointerFn m
    have : 2 * m ≤ m * (m + 3) := by nlinarith
    omega) Filter.tendsto_id

/-- **Asymptotic quadratic separation between deterministic query complexity and unambiguous
1-certificate complexity** ([GoosPitassiWatson2018], Theorem 5;
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2): for every exponent `α > 1 / 2`,
eventually `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow {α : ℝ}
    (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (unambiguousCertificateComplexityFor (pointerFn m) true : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
  eventually_lt_rpow_of_sq_le_mul_log_sq
    (fun m => (unambiguousCertificateComplexityFor_pointerFn_sq_le m).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    tendsto_complexity_pointerFn hα

/-- **Asymptotic quadratic separation between deterministic query complexity and two-sided
certificate complexity**: for every exponent `α > 1 / 2`, eventually
`(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_certificateComplexity_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (certificateComplexity (pointerFn m) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
  eventually_lt_rpow_of_sq_le_mul_log_sq
    certificateComplexity_pointerFn_sq_le tendsto_complexity_pointerFn hα

end Cslib.QueryComplexity
