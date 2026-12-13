/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.Basic
public import CslibFrontier.Crypto.Protocols.Ligero.Soundness
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Full Linear/Copy/Quadratic Masked Ligero `PublicCoinIOP`, Blinding Masks, and Extraction

Constructs the concrete 2-round `PublicCoinIOP` (`ligeroPublicCoinIOP`) for Reed–Solomon-encoded
witness matrices checked against full Ligero constraint systems `LigeroFullStmt`:
* `nLin` cross-row linear/copy constraints `verTarget (∑ row, A c row * V row) = b c`;
* `nQuad` quadratic-triple constraints `∀ s : Fin w, slotEval s (V zRow - V xRow * V yRow) = 0`;
* `3 * rRep` explicit blinding rows `(uLdt, uDot, uQuad)` per commitment;
* strict `Fin n ↪ Fin (2 ^ d)` column queries supporting non-power-of-two block lengths `n ≤ 2 ^ d`
  without opening Merkle padding leaves in `[n, 2 ^ d)`.

**Relation to existing library modules:** `CslibFrontier/Crypto/Protocols/PolynomialCommitment/`
(`LigeroBatchIOP.lean`, `LigeroEvalIOP.lean`) formalizes unmasked linear/bilinear and univariate
polynomial evaluation IOPs on `2 ^ d` columns. This module complements them under `#643` by adding
quadratic-triple constraints, explicit zero-knowledge blinding masks `(uLdt, uDot, uQuad)` with
completeness over arbitrary valid masks (`ligeroPublicCoinIOP_complete_of_masks`), and strict
non-power-of-two padding-leaf rejection (`ligeroPublicCoinIOP_queries_no_padding`).

**Scope note:** `ligeroPublicCoinIOP` models verifier column sampling with replacement (`Fin t →
Fin n`, matching `LigeroEvalIOP.lean`), and `ValidLigeroMasks` proves honest completeness for
arbitrary valid blinding rows; zero-knowledge simulation (distributional hiding of the opened
columns) is not proved in this file.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.LigeroFullStmt`: cross-row linear/copy and quadratic-triple Ligero
  constraint system.
* `Cslib.Crypto.Protocols.Ligero.ligeroFullRel`: witness satisfaction relation for
  `LigeroFullStmt`.
* `Cslib.Crypto.Protocols.Ligero.LigeroBlinding`, `ValidLigeroMasks`: explicit `3 * rRep` blinding
  rows `(uLdt, uDot, uQuad)` and honest mask-validity conditions.
* `Cslib.Crypto.Protocols.Ligero.LigeroColSym`, `LigeroRespSym`, `LigeroOracleSym`: symbol types
  for Round 0 (columns with 3 blinding masks) and Round 1 (`pLdt`, `pDot`, `pQuad`).
* `Cslib.Crypto.Protocols.Ligero.LigeroRepChal`, `LigeroChal`: public-coin challenges
  `(cLdt, cDot, cQuad)` and `t` shared extension column indices.
* `Cslib.Crypto.Protocols.Ligero.ligeroExtractFromTable`, `ligeroIopExtract`: computable
  straight-line witness extractor decoding Round 0 via `Cslib.Code.berlekampWelchEval` within the
  Reed–Solomon unique-decoding radius.
* `Cslib.Crypto.Protocols.Ligero.ligeroRespValid`, `ligeroColCheck`, `ligeroPublicCoinIOP`:
  concrete 2-round `PublicCoinIOP` with strict `Fin n ↪ Fin (2 ^ d)` queries.

## Main results

* `Cslib.Crypto.Protocols.Ligero.ligeroExtractFromTable_mem_reedSolomon`,
  `Cslib.Crypto.Protocols.Ligero.ligeroExtractFromTable_eq_of_agreement`: unconditional
  Reed–Solomon membership and unique UDR decoding from Round 0.
* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_queries_no_padding`: every Round-0 query lies
  in `[0, n)`.
* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_complete_of_masks`,
  `ligeroPublicCoinIOP_complete`: perfect completeness over arbitrary valid blinding masks.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2,
  pp. 2092–2094.
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF
open scoped ENNReal

section LigeroIopDef

/-- Public Ligero constraint system combining `nLin` cross-row linear/copy constraints `(A, b)`
across `m` witness rows, `nQuad` quadratic triples `(xRow, yRow, zRow)` enforced on all `w` message
slots via `slotEval`, and the aggregate linear target functional `verTarget = ∑ s, slotEval s`. -/
structure LigeroFullStmt (F : Type) [Field F] (m nLin nQuad w n k : ℕ) (α : Fin n → F) where
  /-- Public cross-row constraint matrix `A c row ∈ RS[α, k]`. -/
  A : Fin nLin → Fin m → Fin n → F
  /-- Proof that every constraint row lies in `RS[α, k]`. -/
  hA : ∀ c row, A c row ∈ reedSolomon α k
  /-- Claimed linear/copy target values `b c`. -/
  b : Fin nLin → F
  /-- Left factor witness-row index for each quadratic triple. -/
  xRow : Fin nQuad → Fin m
  /-- Right factor witness-row index for each quadratic triple. -/
  yRow : Fin nQuad → Fin m
  /-- Product witness-row index for each quadratic triple. -/
  zRow : Fin nQuad → Fin m
  /-- Public `F`-linear slot-evaluation functionals on the `w` witness slots. -/
  slotEval : Fin w → (Fin n → F) →ₗ[F] F

/-- Aggregate linear target functional summing all `w` message slots. -/
@[expose] def LigeroFullStmt.verTarget {F : Type} [Field F] {m nLin nQuad w n k : ℕ}
    {α : Fin n → F} (x : LigeroFullStmt F m nLin nQuad w n k α) : (Fin n → F) →ₗ[F] F :=
  ∑ s : Fin w, x.slotEval s

/-- Full Ligero witness satisfaction relation: every witness row lies in `RS[α, k]`, satisfies
every cross-row linear/copy constraint `verTarget (∑ row, A c row * V row) = b c`, and satisfies
every quadratic triple `slotEval s (V (zRow q) - V (xRow q) * V (yRow q)) = 0` on all `w` slots. -/
@[expose] def ligeroFullRel {F : Type} [Field F] {m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α) (V : Fin m → Fin n → F) : Prop :=
  (∀ row : Fin m, V row ∈ reedSolomon α k) ∧
  (∀ c : Fin nLin, x.verTarget (fun i => ∑ row : Fin m, x.A c row i * V row i) = x.b c) ∧
  (∀ q : Fin nQuad, ∀ s : Fin w,
    x.slotEval s (fun i => V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i) = 0)

/-- Full `3 * rRep` blinding rows `(uLdt, uDot, uQuad)` committed by an honest Ligero prover. -/
structure LigeroBlinding (F : Type) (n rRep : ℕ) where
  /-- LDT blinding rows `uLdt r ∈ RS[α, k]`. -/
  uLdt : Fin rRep → Fin n → F
  /-- Linear/copy blinding rows `uDot r ∈ RS[α, 2*k - 1]` with zero slot sum. -/
  uDot : Fin rRep → Fin n → F
  /-- Quadratic blinding rows `uQuad r ∈ RS[α, 2*k - 1]` vanishing on all `w` slots. -/
  uQuad : Fin rRep → Fin n → F

/-- Zero blinding rows (unblinded default instance of `LigeroBlinding`). -/
@[expose] def zeroBlinding (F : Type) [Zero F] (n rRep : ℕ) : LigeroBlinding F n rRep :=
  { uLdt := fun _ _ => 0, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }

/-- Validity condition for honest `3 * rRep` Ligero blinding rows `masks`. -/
@[expose] def ValidLigeroMasks {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ}
    {α : Fin n → F} (x : LigeroFullStmt F m nLin nQuad w n k α)
    (masks : LigeroBlinding F n rRep) : Prop :=
  (∀ r : Fin rRep, masks.uLdt r ∈ reedSolomon α k) ∧
  (∀ r : Fin rRep, masks.uDot r ∈ reedSolomon α (2 * k - 1) ∧ x.verTarget (masks.uDot r) = 0) ∧
  (∀ r : Fin rRep, masks.uQuad r ∈ reedSolomon α (2 * k - 1) ∧
    ∀ s : Fin w, x.slotEval s (masks.uQuad r) = 0)

/-- The zero blinding rows are always valid masks. -/
theorem validLigeroMasks_zero {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ}
    {α : Fin n → F} (x : LigeroFullStmt F m nLin nQuad w n k α) :
    ValidLigeroMasks x (zeroBlinding F n rRep) :=
  ⟨fun _ => Submodule.zero_mem _,
   fun _ => ⟨Submodule.zero_mem _, map_zero _⟩,
   fun _ => ⟨Submodule.zero_mem _, fun _ => map_zero _⟩⟩

/-- Column symbol committed in Round 0: `rRep` LDT blinding entries, `rRep` dot blinding entries,
`rRep` quadratic blinding entries, and `m` witness entries at one extension column. -/
structure LigeroColSym (F : Type) (m rRep : ℕ) where
  /-- Per-repetition LDT blinding entries `uLdt r i`. -/
  uLdt : Fin rRep → F
  /-- Per-repetition linear/copy blinding entries `uDot r i`. -/
  uDot : Fin rRep → F
  /-- Per-repetition quadratic blinding entries `uQuad r i`. -/
  uQuad : Fin rRep → F
  /-- Witness column entries `U row i`. -/
  uWit : Fin m → F
  deriving DecidableEq

/-- `Fintype` instance for `LigeroColSym`. -/
instance instFintypeLigeroColSym {F : Type} [Fintype F] {m rRep : ℕ} :
    Fintype (LigeroColSym F m rRep) :=
  Fintype.ofEquiv (((Fin rRep → F) × (Fin rRep → F)) × ((Fin rRep → F) × (Fin m → F)))
    { toFun := fun | ((a, b), (c, d)) => ⟨a, b, c, d⟩
      invFun := fun s => ((s.uLdt, s.uDot), (s.uQuad, s.uWit))
      left_inv := fun | ((_, _), (_, _)) => rfl
      right_inv := fun _ => rfl }

/-- Response symbol sent after affine batching challenges: claimed LDT (`< k`), linear/copy dot
(`< 2*k - 1`), and quadratic (`< 2*k - 1`) codewords for each repetition. -/
structure LigeroRespSym (F : Type) (n rRep : ℕ) where
  /-- Claimed LDT codeword for each repetition. -/
  pLdt : Fin rRep → Fin n → F
  /-- Claimed linear/copy dot codeword for each repetition. -/
  pDot : Fin rRep → Fin n → F
  /-- Claimed quadratic-triple codeword for each repetition. -/
  pQuad : Fin rRep → Fin n → F
  deriving DecidableEq

/-- `Fintype` instance for `LigeroRespSym`. -/
instance instFintypeLigeroRespSym {F : Type} [Fintype F] {n rRep : ℕ} :
    Fintype (LigeroRespSym F n rRep) :=
  Fintype.ofEquiv (((Fin rRep → Fin n → F) × (Fin rRep → Fin n → F)) × (Fin rRep → Fin n → F))
    { toFun := fun | ((a, b), c) => ⟨a, b, c⟩
      invFun := fun s => ((s.pLdt, s.pDot), s.pQuad)
      left_inv := fun | ((_, _), _) => rfl
      right_inv := fun _ => rfl }

/-- Unified oracle symbol alphabet for the 2-round `PublicCoinIOP`. -/
abbrev LigeroOracleSym (F : Type) (m n rRep : ℕ) : Type :=
  LigeroColSym F m rRep ⊕ LigeroRespSym F n rRep

/-- Single-repetition public-coin challenge triple `(cLdt, cDot, cQuad)`. -/
structure LigeroRepChal (F : Type) (m nLin nQuad : ℕ) where
  /-- LDT affine row combination weights. -/
  cLdt : Fin m → F
  /-- Linear/copy constraint batching weights. -/
  cDot : Fin nLin → F
  /-- Quadratic-triple batching weights. -/
  cQuad : Fin nQuad → F
  deriving DecidableEq

/-- `Fintype` instance for `LigeroRepChal`. -/
instance instFintypeLigeroRepChal {F : Type} [Fintype F] {m nLin nQuad : ℕ} :
    Fintype (LigeroRepChal F m nLin nQuad) :=
  Fintype.ofEquiv (((Fin m → F) × (Fin nLin → F)) × (Fin nQuad → F))
    { toFun := fun ((a, b), c) => ⟨a, b, c⟩
      invFun := fun c => ((c.cLdt, c.cDot), c.cQuad)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `LigeroRepChal`. -/
instance instNonemptyLigeroRepChal {F : Type} [Nonempty F] {m nLin nQuad : ℕ} :
    Nonempty (LigeroRepChal F m nLin nQuad) :=
  ⟨⟨fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F,
    fun _ => Classical.arbitrary F⟩⟩

/-- Marginal probability on `(c.cLdt, c.cDot)` under uniform `LigeroRepChal`. -/
theorem toOuterMeasure_repChal_ldtDot {F : Type} [Fintype F] [Nonempty F] {m nLin nQuad : ℕ}
    (S : Set ((Fin m → F) × (Fin nLin → F))) :
    (uniformOfFintype (LigeroRepChal F m nLin nQuad)).toOuterMeasure
        {c | (c.cLdt, c.cDot) ∈ S} =
      (uniformOfFintype ((Fin m → F) × (Fin nLin → F))).toOuterMeasure S :=
  let e : LigeroRepChal F m nLin nQuad ≃ ((Fin m → F) × (Fin nLin → F)) × (Fin nQuad → F) :=
    { toFun := fun c => ((c.cLdt, c.cDot), c.cQuad)
      invFun := fun ((a, b), c) => ⟨a, b, c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Marginal probability on `(c.cLdt, c.cQuad)` under uniform `LigeroRepChal`. -/
theorem toOuterMeasure_repChal_ldtQuad {F : Type} [Fintype F] [Nonempty F] {m nLin nQuad : ℕ}
    (S : Set ((Fin m → F) × (Fin nQuad → F))) :
    (uniformOfFintype (LigeroRepChal F m nLin nQuad)).toOuterMeasure
        {c | (c.cLdt, c.cQuad) ∈ S} =
      (uniformOfFintype ((Fin m → F) × (Fin nQuad → F))).toOuterMeasure S :=
  let e : LigeroRepChal F m nLin nQuad ≃ ((Fin m → F) × (Fin nQuad → F)) × (Fin nLin → F) :=
    { toFun := fun c => ((c.cLdt, c.cQuad), c.cDot)
      invFun := fun ((a, c), b) => ⟨a, b, c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Marginal probability on `c.cLdt` under uniform `LigeroRepChal`. -/
theorem toOuterMeasure_repChal_ldt {F : Type} [Fintype F] [Nonempty F] {m nLin nQuad : ℕ}
    (S : Set (Fin m → F)) :
    (uniformOfFintype (LigeroRepChal F m nLin nQuad)).toOuterMeasure {c | c.cLdt ∈ S} =
      (uniformOfFintype (Fin m → F)).toOuterMeasure S :=
  let e : LigeroRepChal F m nLin nQuad ≃ (Fin m → F) × ((Fin nLin → F) × (Fin nQuad → F)) :=
    { toFun := fun c => (c.cLdt, (c.cDot, c.cQuad))
      invFun := fun (a, (b, c)) => ⟨a, b, c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Unified public-coin challenge type for the 2-round `PublicCoinIOP`. -/
abbrev LigeroChal (F : Type) (m nLin nQuad n rRep t : ℕ) : Type :=
  (Fin rRep → LigeroRepChal F m nLin nQuad) × (Fin t → Fin n)

/-- Extract the column entry from a Round-0 oracle table `π₀` at `i : Fin n`. -/
@[expose] def colOfTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (hnd : n ≤ 2 ^ d) (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (i : Fin n) :
    LigeroColSym F m rRep :=
  match π₀ ⟨i.val, lt_of_lt_of_le i.isLt hnd⟩ with
  | Sum.inl c => c
  | Sum.inr _ =>
      { uLdt := fun _ => 0, uDot := fun _ => 0, uQuad := fun _ => 0, uWit := fun _ => 0 }

/-- Extract the witness matrix `U : Fin m → Fin n → F` from Round-0 table `π₀`. -/
@[expose] def witOfTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (hnd : n ≤ 2 ^ d) (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) :
    Fin m → Fin n → F :=
  fun row i => (colOfTable hnd π₀ i).uWit row

/-- Extract the `r`-th LDT blinding row `uLdt r : Fin n → F` from Round-0 table `π₀`. -/
@[expose] def uLdtOfTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (hnd : n ≤ 2 ^ d) (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep) :
    Fin n → F :=
  fun i => (colOfTable hnd π₀ i).uLdt r

/-- Extract the `r`-th linear/copy blinding row `uDot r : Fin n → F` from Round-0 table `π₀`. -/
@[expose] def uDotOfTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (hnd : n ≤ 2 ^ d) (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep) :
    Fin n → F :=
  fun i => (colOfTable hnd π₀ i).uDot r

/-- Extract the `r`-th quadratic blinding row `uQuad r : Fin n → F` from Round-0 table `π₀`. -/
@[expose] def uQuadOfTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (hnd : n ≤ 2 ^ d) (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep) :
    Fin n → F :=
  fun i => (colOfTable hnd π₀ i).uQuad r

/-- Computable straight-line UDR witness extractor operating solely on a Round-0 commitment table
`π₀` via `Cslib.Code.berlekampWelchEval` (choice-free). -/
@[expose] def ligeroExtractFromTable {F : Type} [Field F] [DecidableEq F]
    {m n d rRep : ℕ} (α : Fin n → F) (k : ℕ) (hnd : n ≤ 2 ^ d) (e : ℕ)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) : Fin m → Fin n → F :=
  fun row => (berlekampWelchEval α e k (witOfTable hnd π₀ row)).getD (fun _ => 0)

/-- Computable straight-line witness extractor for 2-round `ligeroPublicCoinIOP`. -/
@[expose] def ligeroIopExtract {F : Type} [Field F] [DecidableEq F]
    {m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (_x : LigeroFullStmt F m nLin nQuad w n k α)
    (oracles : Fin 2 → OracleTable d (LigeroOracleSym F m n rRep)) :
    Fin m → Fin n → F :=
  ligeroExtractFromTable α k hnd e (oracles 0)

/-- Every row extracted by `ligeroExtractFromTable` unconditionally belongs to
`reedSolomon α k`. -/
theorem ligeroExtractFromTable_mem_reedSolomon {F : Type} [Field F] [DecidableEq F]
    {m n d rRep : ℕ} (α : Fin n → F) (k : ℕ) (hnd : n ≤ 2 ^ d) (e : ℕ)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (j : Fin m) :
    ligeroExtractFromTable α k hnd e π₀ j ∈ reedSolomon α k := by
  dsimp only [ligeroExtractFromTable]
  cases h : berlekampWelchEval α e k (witOfTable hnd π₀ j) with
  | none => exact Submodule.zero_mem _
  | some c => exact (berlekampWelchEval_mem_reedSolomon h).1

/-- Unique decoding property of `ligeroExtractFromTable`: if `witOfTable hnd π₀` agrees with
`RS[α, k]` codewords `V` on `D'` (`n - e ≤ D'.card`, `2 * e + k ≤ n`), then
`ligeroExtractFromTable` recovers `V` exactly. -/
theorem ligeroExtractFromTable_eq_of_agreement {F : Type} [Field F] [DecidableEq F]
    {m n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    {V : Fin m → Fin n → F} {D' : Finset (Fin n)}
    (hD' : n - e ≤ D'.card) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ D', ∀ j, witOfTable hnd π₀ j i = V j i) :
    ligeroExtractFromTable α k hnd e π₀ = V := by
  funext j
  have hdist : hammingDist (witOfTable hnd π₀ j) (V j) ≤ e := by
    have hsum := card_filter_eq_add_hammingDist (witOfTable hnd π₀ j) (V j)
    rw [Fintype.card_fin] at hsum
    have hle := Finset.card_le_card (show D' ⊆ Finset.univ.filter
        fun i => witOfTable hnd π₀ j i = V j i from
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hagree i hi j⟩)
    omega
  dsimp only [ligeroExtractFromTable]
  rw [berlekampWelchEval_eq_some_of_mem_reedSolomon hα he (hV j) hdist, Option.getD_some]

/-- Degree and slot-target validity predicate checked on a Ligero response `resp`. -/
@[expose] def ligeroRespValid {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) (resp : LigeroRespSym F n rRep) : Prop :=
  ∀ r : Fin rRep,
    resp.pLdt r ∈ reedSolomon α k ∧
    resp.pDot r ∈ reedSolomon α (2 * k - 1) ∧
    resp.pQuad r ∈ reedSolomon α (2 * k - 1) ∧
    x.verTarget (resp.pDot r) = ∑ c : Fin nLin, (cRep r).cDot c * x.b c ∧
    ∀ s : Fin w, x.slotEval s (resp.pQuad r) = 0

/-- Per-column consistency check between response `resp` and column `col` at `i : Fin n`. -/
@[expose] def ligeroColCheck {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) (resp : LigeroRespSym F n rRep)
    (col : LigeroColSym F m rRep) (i : Fin n) : Prop :=
  ∀ r : Fin rRep,
    resp.pLdt r i = col.uLdt r + ∑ row : Fin m, (cRep r).cLdt row * col.uWit row ∧
    resp.pDot r i = col.uDot r +
      ∑ c : Fin nLin, (cRep r).cDot c * (∑ row : Fin m, x.A c row i * col.uWit row) ∧
    resp.pQuad r i = col.uQuad r +
      ∑ q : Fin nQuad, (cRep r).cQuad q *
        (col.uWit (x.zRow q) - col.uWit (x.xRow q) * col.uWit (x.yRow q))

/-- Honest Round-0 column oracle for witness `w` and explicit blinding masks `masks`. -/
@[expose] def ligeroHonestColTable {F : Type} [Zero F] {m n rRep d : ℕ}
    (w : Fin m → Fin n → F) (masks : LigeroBlinding F n rRep) :
    OracleTable d (LigeroOracleSym F m n rRep) :=
  fun idx =>
    if h : idx.val < n then
      let colIdx : Fin n := ⟨idx.val, h⟩
      Sum.inl
        { uLdt := fun r => masks.uLdt r colIdx
          uDot := fun r => masks.uDot r colIdx
          uQuad := fun r => masks.uQuad r colIdx
          uWit := fun row => w row colIdx }
    else
      Sum.inl { uLdt := fun _ => 0, uDot := fun _ => 0, uQuad := fun _ => 0, uWit := fun _ => 0 }

/-- Honest Ligero response `(pLdt, pDot, pQuad)` for witness `V`, masks `masks`, and challenges
`cRep`. -/
@[expose] def ligeroHonestResp {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (masks : LigeroBlinding F n rRep)
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) : LigeroRespSym F n rRep :=
  { pLdt := fun r => affineComb (masks.uLdt r) V (cRep r).cLdt
    pDot := fun r i => masks.uDot r i +
      ∑ c : Fin nLin, (cRep r).cDot c * (∑ row : Fin m, x.A c row i * V row i)
    pQuad := fun r i => masks.uQuad r i +
      ∑ q : Fin nQuad, (cRep r).cQuad q *
        (V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i) }

/-- Each cross-row linear/copy combination `∑ row, A c row * V row` of `RS[α, k]` witness rows
lies in `RS[α, 2 * k - 1]`. -/
theorem linRowSum_mem_reedSolomon {F : Type} [Field F] {m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α) {V : Fin m → Fin n → F}
    (hVrs : ∀ row, V row ∈ reedSolomon α k) (c : Fin nLin) :
    (fun i => ∑ row : Fin m, x.A c row i * V row i) ∈ reedSolomon α (2 * k - 1) := by
  have hrow : (fun i => ∑ row : Fin m, x.A c row i * V row i) =
      ∑ row : Fin m, (fun i => x.A c row i * V row i) := by
    ext i
    simp only [Finset.sum_apply]
  exact hrow ▸ Submodule.sum_mem _ fun row _ => by
    simpa only [← two_mul] using mul_mem_reedSolomon (x.hA c row) (hVrs row)

/-- Each quadratic triple difference `V (zRow q) - V (xRow q) * V (yRow q)` of `RS[α, k]` witness
rows lies in `RS[α, 2 * k - 1]`. -/
theorem quadDiff_mem_reedSolomon {F : Type} [Field F] {m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α) {V : Fin m → Fin n → F}
    (hVrs : ∀ row, V row ∈ reedSolomon α k) (q : Fin nQuad) :
    (fun i => V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i) ∈ reedSolomon α (2 * k - 1) :=
  Submodule.sub_mem _ (reedSolomon_mono (by omega) (hVrs (x.zRow q))) (by
    simpa only [← two_mul] using mul_mem_reedSolomon (hVrs (x.xRow q)) (hVrs (x.yRow q)))

/-- Honest `ligeroHonestResp` satisfies `ligeroRespValid` for any valid witness `V` and arbitrary
valid blinding masks `masks`. -/
theorem ligeroHonestResp_valid {F : Type} [Field F] {m nLin nQuad w n k rRep : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    {V : Fin m → Fin n → F} {masks : LigeroBlinding F n rRep}
    (hV : ligeroFullRel x V) (hmasks : ValidLigeroMasks x masks)
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) :
    ligeroRespValid x cRep (ligeroHonestResp x V masks cRep) := by
  rcases hV with ⟨hVrs, hVlin, hVquad⟩
  rcases hmasks with ⟨hmLdt, hmDot, hmQuad⟩
  intro r
  have hDotEq : (ligeroHonestResp x V masks cRep).pDot r =
      masks.uDot r + ∑ c : Fin nLin, (cRep r).cDot c •
        (fun i => ∑ row : Fin m, x.A c row i * V row i) := by
    ext i
    simp only [ligeroHonestResp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hQuadEq : (ligeroHonestResp x V masks cRep).pQuad r =
      masks.uQuad r + ∑ q : Fin nQuad, (cRep r).cQuad q •
        (fun i => V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i) := by
    ext i
    simp only [ligeroHonestResp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨Submodule.add_mem _ (hmLdt r)
      (Submodule.sum_mem _ fun row _ => Submodule.smul_mem _ _ (hVrs row)), ?_, ?_, ?_, ?_⟩
  · rw [hDotEq]
    exact Submodule.add_mem _ (hmDot r).1
      (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (linRowSum_mem_reedSolomon x hVrs c))
  · rw [hQuadEq]
    exact Submodule.add_mem _ (hmQuad r).1
      (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (quadDiff_mem_reedSolomon x hVrs q))
  · rw [hDotEq, map_add, (hmDot r).2, zero_add, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, hVlin c]
  · intro s
    rw [hQuadEq, map_add, (hmQuad r).2 s, zero_add, map_sum]
    exact Finset.sum_eq_zero fun q _ => by rw [map_smul, smul_eq_mul, hVquad q s, mul_zero]

/-- **Concrete 2-Round Full Ligero `PublicCoinIOP`** parameterized by explicit blinding masks
`masks` (with strict `Fin n ↪ Fin (2 ^ d)` column queries, never opening padding leaves). -/
@[expose] noncomputable def ligeroPublicCoinIOP {F : Type} [Field F]
    {m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    PublicCoinIOP 2 d (LigeroFullStmt F m nLin nQuad w n k α) (Fin m → Fin n → F)
      (LigeroOracleSym F m n rRep) (LigeroChal F m nLin nQuad n rRep t) where
  proveRound j x wit prev :=
    match j with
    | ⟨0, _⟩ => ligeroHonestColTable wit masks
    | ⟨1, _⟩ => fun _ => Sum.inr (ligeroHonestResp x wit masks (prev ⟨0, Nat.zero_lt_one⟩).1)
  queries _ chals :=
    (1, ⟨0, Nat.two_pow_pos d⟩) ::
      List.ofFn fun q : Fin t =>
        (0, ⟨((chals 1).2 q).val, lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩)
  decide x chals ans :=
    match ans with
    | [] => false
    | Sum.inl _ :: _ => false
    | Sum.inr resp :: colSyms =>
      let cRep := (chals 0).1
      let qIdx := (chals 1).2
      @decide (ligeroRespValid x cRep resp) (Classical.propDecidable _) &&
        @decide (colSyms.length = t ∧ ∀ q : Fin t,
          match colSyms[q.val]? with
          | some (Sum.inl col) => ligeroColCheck x cRep resp col (qIdx q)
          | _ => False) (Classical.propDecidable _)

/-- **Merkle padding-leaf rejection**: every Round-0 query issued by `ligeroPublicCoinIOP`
has leaf index strictly less than `n` (never accessing any padding leaf in `[n, 2 ^ d)`). -/
theorem ligeroPublicCoinIOP_queries_no_padding {F : Type} [Field F]
    {m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (chals : Fin 2 → LigeroChal F m nLin nQuad n rRep t)
    {idx : Fin (2 ^ d)}
    (hmem : (0, idx) ∈ (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad)
      (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks).queries x chals) :
    idx.val < n := by
  simp only [ligeroPublicCoinIOP, List.mem_cons, Prod.mk.injEq, List.mem_ofFn] at hmem
  rcases hmem with ⟨hzero, _⟩ | ⟨q, hq⟩
  · exact absurd hzero (by decide)
  · rw [← hq.2]
    exact ((chals 1).2 q).isLt

/-- **Perfect blinded completeness** of `ligeroPublicCoinIOP`: holds for **any** valid blinding
masks `masks` satisfying `ValidLigeroMasks x masks` (not restricted to zero masks). -/
theorem ligeroPublicCoinIOP_complete_of_masks {F : Type} [Field F]
    {m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : LigeroFullStmt F m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (hV : ligeroFullRel x V) (hmasks : ValidLigeroMasks x masks)
    (chals : Fin 2 → LigeroChal F m nLin nQuad n rRep t) :
    iopVerify (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks) x chals
      (iopProverOracles (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w)
        (k := k) (rRep := rRep) (t := t) α hnd masks) x V chals) = true := by
  simp only [iopVerify, iopAnswers, ligeroPublicCoinIOP, List.map_cons, List.map_ofFn,
    iopProverOracles, prefixChallenges, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨ligeroHonestResp_valid x hV hmasks _, List.length_ofFn, fun q => ?_⟩
  simp only [List.getElem?_ofFn, q.isLt, ↓reduceDIte, Function.comp_apply, ligeroHonestColTable,
    ((chals 1).2 q).isLt, ligeroColCheck, ligeroHonestResp, Fin.zero_eta, Fin.eta]
  intro r
  refine ⟨?_, trivial, trivial⟩
  simp only [affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- **Perfect `IOPCompleteness`** of `ligeroPublicCoinIOP` with zero blinding masks. -/
theorem ligeroPublicCoinIOP_complete {F : Type} [Field F]
    {m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d) :
    IOPCompleteness (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd (zeroBlinding F n rRep)) ligeroFullRel :=
  fun x V hV chals =>
    ligeroPublicCoinIOP_complete_of_masks α hnd _ x V hV (validLigeroMasks_zero x) chals

-- Non-trivial witness over any field `F` (`n = 2 ≤ 2 ^ 2`, `k = 1`, `e = 0`) with a nonzero valid
-- LDT blinding mask, honest blinded IOP acceptance, and exact straight-line UDR extraction.
private example {F : Type} [Field F] [DecidableEq F]
    (chals : Fin 2 → LigeroChal F 2 1 1 2 1 2) :
    let α : Fin 2 → F := ![0, 1]
    let h1 : (fun _ : Fin 2 => (1 : F)) ∈ reedSolomon α 1 :=
      mem_reedSolomon.mpr ⟨Polynomial.C 1, lt_of_le_of_lt Polynomial.degree_C_le (by decide),
        funext fun _ => Polynomial.eval_C⟩
    let x : LigeroFullStmt F 2 1 1 1 2 1 α :=
      { A := fun _ _ _ => 1, hA := fun _ _ => h1, b := fun _ => 1 + 1,
        xRow := fun _ => 0, yRow := fun _ => 0, zRow := fun _ => 1,
        slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
    let V : Fin 2 → Fin 2 → F := fun _ _ => 1
    let masks : LigeroBlinding F 2 1 :=
      { uLdt := fun _ _ => 1, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }
    let hnd : 2 ≤ 2 ^ 2 := by decide
    let iop := ligeroPublicCoinIOP (m := 2) (nLin := 1) (nQuad := 1) (w := 1) (k := 1) (rRep := 1)
      (t := 2) α hnd masks
    masks.uLdt 0 0 ≠ (zeroBlinding F 2 1).uLdt 0 0 ∧
      iopVerify iop x chals (iopProverOracles iop x V chals) = true ∧
      ligeroExtractFromTable α 1 hnd 0 (ligeroHonestColTable V masks) = V := by
  let α : Fin 2 → F := ![0, 1]
  have hα : Function.Injective α := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij zero_ne_one
    · exact absurd hij.symm zero_ne_one
    · rfl
  have h1 : (fun _ : Fin 2 => (1 : F)) ∈ reedSolomon α 1 :=
    mem_reedSolomon.mpr ⟨Polynomial.C 1, lt_of_le_of_lt Polynomial.degree_C_le (by decide),
      funext fun _ => Polynomial.eval_C⟩
  let x : LigeroFullStmt F 2 1 1 1 2 1 α :=
    { A := fun _ _ _ => 1, hA := fun _ _ => h1, b := fun _ => 1 + 1,
      xRow := fun _ => 0, yRow := fun _ => 0, zRow := fun _ => 1,
      slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
  let V : Fin 2 → Fin 2 → F := fun _ _ => 1
  let masks : LigeroBlinding F 2 1 :=
    { uLdt := fun _ _ => 1, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }
  have hnd : 2 ≤ 2 ^ 2 := by decide
  have hV : ligeroFullRel x V := ⟨fun _ => h1,
    fun c => by
      fin_cases c
      simp only [x, V, LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.proj_apply, Fin.sum_univ_two, mul_one],
    fun q s => by
      fin_cases q
      fin_cases s
      simp only [x, V, LinearMap.proj_apply, mul_one, sub_self]⟩
  have hmasks : ValidLigeroMasks x masks :=
    ⟨fun _ => h1, fun _ => ⟨Submodule.zero_mem _, map_zero _⟩,
      fun _ => ⟨Submodule.zero_mem _, fun _ => map_zero _⟩⟩
  refine ⟨one_ne_zero, ligeroPublicCoinIOP_complete_of_masks α hnd masks x V hV hmasks chals, ?_⟩
  refine ligeroExtractFromTable_eq_of_agreement hα (by decide : 2 * 0 + 1 ≤ 2) hnd _
    (D' := Finset.univ) (by decide) (fun _ => h1) fun i _ j => ?_
  simp only [witOfTable, colOfTable, ligeroHonestColTable, i.isLt, ↓reduceDIte]

end LigeroIopDef

end Cslib.Crypto.Protocols.Ligero
