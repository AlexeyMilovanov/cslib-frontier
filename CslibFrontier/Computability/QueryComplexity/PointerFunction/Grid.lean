/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Cslib.Computability.QueryComplexity.Measures
import Mathlib.Order.Lattice.Nat

/-!
# Unambiguous Certificate Complexity and Pointer-Function Grid Model

This module introduces unambiguous `b`-certificate complexity
(`unambiguousCertificateComplexityFor`, `UP_b(f)`) and defines the `m × (m + 1)` direct-pointer
Boolean function `pointerFn m` together with its bit-level grid layout, decoders, synthetic grid
constructors, and valid-column uniqueness (`isValidCol_unique`) [GoosPitassiWatson2018]
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017].

## Main definitions

* `Cslib.QueryComplexity.IsUnambiguousCertificateCover`,
  `Cslib.QueryComplexity.unambiguousCertificateComplexityFor`: unambiguous `b`-certificate covers
  (subcube partitions of `f⁻¹(b)`) and unambiguous `b`-certificate complexity `UP_b(f)`.
* `Cslib.QueryComplexity.cellBits`, `Cslib.QueryComplexity.pointerBits`,
  `Cslib.QueryComplexity.pointerIndexEquiv`, `Cslib.QueryComplexity.valBit`: bit-level layout of
  the `m × (m + 1)` pointer grid.
* `Cslib.QueryComplexity.cellVal`, `Cslib.QueryComplexity.cellRowPtr`,
  `Cslib.QueryComplexity.cellColPtr`: cell value and little-endian pointer decoders.
* `Cslib.QueryComplexity.IsValidCol`, `Cslib.QueryComplexity.pointerFn`: the direct-pointer grid
  Boolean function.

## Main results

* `Cslib.QueryComplexity.certificateComplexityAt_le_unambiguousCertificateComplexityFor`:
  `C(f, x) ≤ UP_{f x}(f)`.
* `Cslib.QueryComplexity.isValidCol_unique`: at most one column can be valid on any input.

## References

* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString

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
@[expose] def cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Finset (Fin (pointerBits m)) :=
  Finset.univ.image fun b : Fin (cellBits m) => pointerIndexEquiv m ((i, j), b)

/-- The grid cell owning input bit `idx`. -/
private def cellOfBit (m : ℕ) (idx : Fin (pointerBits m)) : Fin m × Fin (m + 1) :=
  ((pointerIndexEquiv m).symm idx).1

/-- Each cell occupies exactly `cellBits m` input bits. -/
theorem card_cellBitSet (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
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

/-- Agreement on `cellBitSet m i j` determines `cellVal`. -/
theorem cellVal_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellVal x i j = cellVal y i j :=
  h _ (valBit_mem_cellBitSet m i j)

/-- Agreement on `cellBitSet m i j` determines `cellRowPtr`. -/
theorem cellRowPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellRowPtr x i j = cellRowPtr y i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

/-- Agreement on `cellBitSet m i j` determines `cellColPtr`. -/
theorem cellColPtr_eq_of_eqOn_cellBitSet {m : ℕ} {x y : BitString (pointerBits m)}
    {i : Fin m} {j : Fin (m + 1)} (h : ∀ idx ∈ cellBitSet m i j, x idx = y idx) :
    cellColPtr x i j = cellColPtr y i j := by
  apply Fin.ext
  dsimp only [cellColPtr]
  congr 3
  funext t
  exact h _ (mem_cellBitSet_iff.2 (by simp [cellOfBit]))

/-- Encode a cell `(b, r, c)` into its `cellBits m` bits using `BitString.indexBits`. -/
@[expose] def encodeCell {m : ℕ} (b : Bool) (r : Fin m) (c : Fin (m + 1)) :
    Fin (cellBits m) → Bool := fun off =>
  if h0 : off.val = 0 then b
  else if h : off.val < 1 + Nat.clog 2 m then
    BitString.indexBits r ⟨off.val - 1, by omega⟩
  else
    BitString.indexBits c ⟨off.val - (1 + Nat.clog 2 m), by
      have := off.isLt; unfold cellBits at this; omega⟩

/-- Build a full input `BitString (pointerBits m)` from grid functions `(v, r, c)`. -/
def mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1)) :
    BitString (pointerBits m) := fun idx =>
  let ((i, j), off) := (pointerIndexEquiv m).symm idx
  encodeCell (v i j) (r i j) (c i j) off

/-- Bit-level evaluation of `mkGridInput v r c` at cell `(i, j)` and bit offset `off`. -/
@[simp] theorem mkGridInput_apply {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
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

/-- Value bit decoded from `mkGridInput v r c` at cell `(i, j)` equals `v i j`. -/
@[simp] theorem cellVal_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellVal (mkGridInput v r c) i j = v i j := by
  simp [cellVal, encodeCell]

/-- Row pointer decoded from `mkGridInput v r c` at cell `(i, j)` equals `r i j`. -/
@[simp] theorem cellRowPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
    (r : Fin m → Fin (m + 1) → Fin m) (c : Fin m → Fin (m + 1) → Fin (m + 1))
    (i : Fin m) (j : Fin (m + 1)) :
    cellRowPtr (mkGridInput v r c) i j = r i j := by
  apply Fin.ext
  dsimp only [cellRowPtr]
  simp only [mkGridInput_apply, encodeCell_rowBit, BitString.indexBits,
    Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (r i j).isLt]

/-- Column pointer decoded from `mkGridInput v r c` at cell `(i, j)` equals `c i j`. -/
@[simp] theorem cellColPtr_mkGridInput {m : ℕ} (v : Fin m → Fin (m + 1) → Bool)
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

end Cslib.QueryComplexity
