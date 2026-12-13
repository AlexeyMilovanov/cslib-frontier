/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# A compressed database with typed values on qubit wires

Each address `x` has a finite nonempty value type and an injection into bit strings of length
`w`. Compression uses the uniform state on the values of that type, even when some strings do
not encode values. A flag separates the empty cell from every valid encoding.

`typedQueryGate` XORs the encoded value into the answer register. An unmapped address leaves
the answer unchanged. For a classical read, `typedReadGate` writes to fresh scratch wires.
Measuring and decoding these wires gives a value of the requested type. The gates extend
the abstract database operations of [Zhandry2019] by the identity off the encoding image.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix

open scoped Kronecker

section Layout

variable {W : Type*} {w : ℕ}

/-- **The layout of a typed register** `Option W ↪ (Fin (w + 1) → Bool)`, for an encoding
`e : W ↪ (Fin w → Bool)` of the values: `⊥` is `|0…0⟩`, and `some v` is the flag `1` followed by
`e v`. It is the bit layout `regEmbed w` after `Option.map e`. -/
@[expose]
def typedRegEmbed (e : W ↪ (Fin w → Bool)) : Option W ↪ (Fin (w + 1) → Bool) :=
  (Function.Embedding.optionMap e).trans (regEmbed w)

@[simp] theorem typedRegEmbed_none (e : W ↪ (Fin w → Bool)) :
    typedRegEmbed e none = fun _ => false :=
  rfl

theorem typedRegEmbed_some (e : W ↪ (Fin w → Bool)) (v : W) :
    typedRegEmbed e (some v) = regEmbed w (some (e v)) :=
  rfl

/-- The decoding of a value: the left inverse of the encoding, a fixed value off its range. -/
noncomputable def typedDecode [Nonempty W] (e : W ↪ (Fin w → Bool)) (h : Fin w → Bool) : W :=
  Function.invFun e h

@[simp] theorem typedDecode_apply [Nonempty W] (e : W ↪ (Fin w → Bool)) (v : W) :
    typedDecode e (e v) = v :=
  Function.leftInverse_invFun e.injective v

end Layout

section DB

variable {X : Type*} {V : X → Type*} {w : ℕ}

/-- **The layout of a typed database**, one typed register layout per address: `|X| (w + 1)`
wires. -/
@[expose]
def typedDbEmbed (enc : (x : X) → V x ↪ (Fin w → Bool)) : Database V ↪ DenseWires X w :=
  Function.Embedding.piCongrRight fun x => typedRegEmbed (enc x)

@[simp] theorem typedDbEmbed_apply (enc : (x : X) → V x ↪ (Fin w → Bool)) (b : Database V)
    (x : X) : typedDbEmbed enc b x = typedRegEmbed (enc x) (b x) :=
  rfl

variable (D Ctrl : Type*)

/-- The typed database layout, next to a control `Ctrl` and a device `D` that are not touched. -/
@[expose]
def typedCtrlDbEmbed (enc : (x : X) → V x ↪ (Fin w → Bool)) :
    Ctrl × (D × Database V) ↪ Ctrl × (D × DenseWires X w) :=
  (Function.Embedding.refl Ctrl).prodMap
    ((Function.Embedding.refl D).prodMap (typedDbEmbed enc))

@[simp] theorem typedCtrlDbEmbed_apply (enc : (x : X) → V x ↪ (Fin w → Bool))
    (b : Ctrl × (D × Database V)) :
    typedCtrlDbEmbed D Ctrl enc b = (b.1, queryDevice b, typedDbEmbed enc (queryDatabase b)) :=
  rfl

end DB

section Query

variable (R : Type*) [Fintype R] [DecidableEq R] {w : ℕ}

/-- The controlled operator of the typed XOR oracle on the device `(Fin w → Bool) × R`: the value
`some v` XORs `e v` into the `w` output wires, and `⊥` does nothing. -/
@[expose]
noncomputable def typedXorCtrl {W : Type*} (e : W ↪ (Fin w → Bool)) (o : Option W) :
    Matrix ((Fin w → Bool) × R) ((Fin w → Bool) × R) ℂ :=
  o.elim 1 fun v => xorMat (e v) ⊗ₖ (1 : Matrix R R ℂ)

theorem typedXorCtrl_mem_unitaryGroup {W : Type*} (e : W ↪ (Fin w → Bool)) (o : Option W) :
    typedXorCtrl R e o ∈ unitaryGroup ((Fin w → Bool) × R) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact kronecker_mem_unitary (xorMat_mem_unitaryGroup (e v)) (one_mem _)

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]
  (enc : (x : X) → V x ↪ (Fin w → Bool))

/-- **The typed XOR compressed query** on `Ctrl × (Dev × Database V)`, with
`Dev = (Fin w → Bool) × R` the output wires and every other non-database wire: `query addr C C₀`
with `C c x = typedXorCtrl R (enc x)` and `C₀ c = 1`. -/
@[expose]
noncomputable def typedXorQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin w → Bool) × R) × Database V))
      (Ctrl × (((Fin w → Bool) × R) × Database V)) ℂ :=
  query addr (fun _ x => typedXorCtrl R (enc x)) fun _ => 1

/-- **The typed query on wires**: the typed XOR compressed query on the valid wires, the identity
as soon as one register is not in the range of the layout. -/
@[expose]
noncomputable def typedDenseQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin w → Bool) × R) × DenseWires X w))
      (Ctrl × (((Fin w → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp (typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc) (typedXorQuery R enc addr)

variable [∀ x, Nonempty (V x)]

theorem typedXorQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    typedXorQuery R enc addr ∈ unitaryGroup (Ctrl × (((Fin w → Bool) × R) × Database V)) ℂ :=
  query_mem_unitaryGroup addr (fun _ x o => typedXorCtrl_mem_unitaryGroup R (enc x) o)
    fun _ => one_mem _

theorem typedDenseQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    typedDenseQuery R enc addr ∈
      unitaryGroup (Ctrl × (((Fin w → Bool) × R) × DenseWires X w)) ℂ :=
  embedOp_mem_unitaryGroup (typedXorQuery_mem_unitaryGroup R enc addr)

end Query

section Gate

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {a w : ℕ}

/-- **The typed query gate** on the `a + w + |X| (w + 1)` wires of the address, the output and the
database, in the wire order of `queryWiresEquiv`. -/
@[expose]
noncomputable def typedQueryGate (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) : Gate (a + w + Fintype.card X * (w + 1)) :=
  ⟨(typedDenseQuery Unit enc addr).submatrix (queryWiresEquiv X a w) (queryWiresEquiv X a w),
    submatrix_equiv_mem_unitary.mpr (typedDenseQuery_mem_unitaryGroup Unit enc addr)⟩

/-- The typed query gate's matrix is the typed dense query under `queryWiresEquiv`. -/
theorem typedQueryGate_coe (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) :
    (typedQueryGate enc addr : Matrix _ _ ℂ) =
      (typedDenseQuery Unit enc addr).submatrix (queryWiresEquiv X a w) (queryWiresEquiv X a w) :=
  rfl

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [∀ x, Nonempty (V x)] in
/-- **The answers of a typed table** `T` to the address strings: the encoding `enc x (T x)` when
`addr s = some x`, and `0` when there is no address. Its XOR oracle gate is the table's query. -/
@[expose]
def typedTableAnswer (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : (Fin a → Bool) → Option X)
    (T : (x : X) → V x) : (Fin a → Bool) → Fin w → Bool :=
  fun s => match addr s with
    | some x => enc x (T x)
    | none => fun _ => false

end Gate

section Read

variable {W : Type*} {w : ℕ} (e : W ↪ (Fin w → Bool))

/-- The controlled operator of a typed read on `w` scratch wires: the value `some v` XORs `e v`
into the scratch, and `⊥` writes nothing. -/
@[expose]
noncomputable def typedScratchXor (o : Option W) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  o.elim 1 fun v => xorMat (e v)

theorem typedScratchXor_mem_unitaryGroup (o : Option W) :
    typedScratchXor e o ∈ unitaryGroup (Fin w → Bool) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact xorMat_mem_unitaryGroup (e v)

/-- The typed read embedding: `w` scratch wires untouched, next to one typed register. -/
@[expose]
def typedReadEmbed : (Fin w → Bool) × Option W ↪ (Fin w → Bool) × (Fin (w + 1) → Bool) :=
  (Function.Embedding.refl _).prodMap (typedRegEmbed e)

variable [Fintype W] [DecidableEq W]

/-- **The typed read gate's operator** on the `w` scratch wires and the `w + 1` wires of one
register: the compressed query of the register into the scratch, the identity off the layout. -/
@[expose]
noncomputable def typedReadReg :
    Matrix ((Fin w → Bool) × (Fin (w + 1) → Bool)) ((Fin w → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp (typedReadEmbed e) (compressedQuery W (typedScratchXor e))

variable [Nonempty W]

theorem typedReadReg_mem_unitaryGroup :
    typedReadReg e ∈ unitaryGroup ((Fin w → Bool) × (Fin (w + 1) → Bool)) ℂ :=
  embedOp_mem_unitaryGroup (compressedQuery_mem_unitaryGroup (typedScratchXor_mem_unitaryGroup e))

/-- **The typed read gate** on the `w + (w + 1)` wires of the scratch and one register, in the
order of `readWiresEquiv`. -/
@[expose]
noncomputable def typedReadGate : Gate (w + (w + 1)) :=
  ⟨(typedReadReg e).submatrix (readWiresEquiv w) (readWiresEquiv w),
    submatrix_equiv_mem_unitary.mpr (typedReadReg_mem_unitaryGroup e)⟩

/-- The typed read gate's matrix is `typedReadReg` under `readWiresEquiv`. -/
theorem typedReadGate_coe :
    (typedReadGate e : Matrix _ _ ℂ) =
      (typedReadReg e).submatrix (readWiresEquiv w) (readWiresEquiv w) :=
  rfl

end Read

end Cslib.Quantum.CompressedOracle
