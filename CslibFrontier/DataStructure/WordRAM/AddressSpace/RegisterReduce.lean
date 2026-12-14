/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StateTransition
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits

/-!
# Deterministic 2-register reduction for three-address-space data structures

This module lifts the generic `r`-to-`2` memory-parking compiler from
`CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce` to three-address-space code
bundles (`DSCode`) and deterministic certificates (`StateTransitionImpl`), uniformly over
`resizeMode : ResizeMode`. The `r` virtual registers are parked in cells `[0, r)` of the persistent
`.state` bank and cleared to `0` at the end of every initialization and operation call, so every
subsequent call starts with zeroed virtual registers and `.input`/`.output` banks (including their
cell widths and encoders/decoders) remain completely unchanged.

For `.full` resizable `.state` banks, `reduceDSCodeGrow` and `reduceStateTransitionGrow` prepend
`growZeroPrefix` to `initCode`, allocating the `r` zeroed prefix cells on entry and restoring the
source `initFrontier` (whether `0` or positive) at additive initialization cost `growZeroCost r`.
All constructions apply uniformly for every `r : ℕ`, including `r = 0`, whenever `B` simulates
`exactAdditive`, every operation of `B` has arity at most `2`, and `w ≤ stateWidth`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.HasZeroPrefix`: invariant asserting that
  a `.state` bank begins with `r` allocated zeroed cells.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.prependStore`: prepends `r` zeroed cells
  onto the `.state` bank of a three-address-space store.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCode`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCodeGrow`: `r`-to-`2` structured
  code reductions, parameterized by `resizeMode` and with entry prefix growth for `.full`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceStateTransition`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceStateTransitionGrow`: computable
  `r`-to-`2` deterministic `StateTransitionImpl` reductions adding `r` to resting and peak `.state`
  bounds, scaling potentials and step costs by `dilation`, and adding `clearCost r` per call.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.HasZeroPrefix.prependBank_dropBank`:
  right-inverse reconstruction of a zero-prefixed bank from `dropBank r`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCodeGrow_not_readsWidth`:
  neither code reduction introduces CPU-register-width reads.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.AddressSpace.RegisterReduce
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure (StateTransitionSpec)

universe u v z

/-! ## Zero-prefix layout and three-address-space helpers -/

/-- `b` has at least `r` allocated cells and holds `0` throughout the parked prefix `[0, r)`. -/
@[expose] def HasZeroPrefix (r : ℕ) (b : WordRAM.AddressSpace) : Prop :=
  r ≤ b.frontier ∧ ∀ a < r, b.mem a = 0

/-- Prepend `r` zeroed parked-register cells onto the `.state` bank of `st`, leaving `.input` and
`.output` unchanged. -/
@[expose] def prependStore (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    AddressSpaceStore ThreeAddressSpacePort :=
  Function.update st .state (prependBank (fun _ : Fin r => 0) (st .state))

/-- Prepending `r` zeros to any bank establishes `HasZeroPrefix r`. -/
theorem hasZeroPrefix_prependBank_zero (r : ℕ) (b : WordRAM.AddressSpace) :
    HasZeroPrefix r (prependBank (fun _ : Fin r => 0) b) :=
  ⟨Nat.le_add_left r b.frontier, fun a ha => prependMem_lt (fun _ : Fin r => 0) b.mem ⟨a, ha⟩⟩

/-- Prepending `r` zeros reconstructs a bank satisfying `HasZeroPrefix r` from `dropBank r b`. -/
theorem HasZeroPrefix.prependBank_dropBank {r : ℕ} {b : WordRAM.AddressSpace}
    (h : HasZeroPrefix r b) : prependBank (fun _ : Fin r => 0) (dropBank r b) = b := by
  refine WordRAM.AddressSpace.ext rfl (Nat.sub_add_cancel h.1) (funext fun a => ?_)
  dsimp only [prependBank, prependMem, dropBank]
  split_ifs with ha
  · exact (h.2 a ha).symm
  · exact congrArg b.mem (Nat.sub_add_cancel (Nat.le_of_not_lt ha))

/-- A bank with `HasZeroPrefix r` is bounded whenever `dropBank r b` is bounded. -/
theorem HasZeroPrefix.bounded {r : ℕ} {b : WordRAM.AddressSpace}
    (h : HasZeroPrefix r b) (hb : (dropBank r b).Bounded) : b.Bounded :=
  h.prependBank_dropBank ▸ prependBank_bounded (fun _ => fits_zero _) hb

/-- Prepending `r` zeros to a zero-filled bank increases its frontier by `r`. -/
theorem prependBank_zeroAddressSpace (r width frontier : ℕ) :
    prependBank (fun _ : Fin r => 0) (zeroAddressSpace width frontier) =
      zeroAddressSpace width (frontier + r) :=
  WordRAM.AddressSpace.ext rfl rfl
    (funext fun _ => by simp [prependBank, prependMem, zeroAddressSpace])

/-- `prependStore` acts solely on the `.state` argument of `callStore`. -/
theorem prependStore_callStore (r : ℕ) (state input : WordRAM.AddressSpace)
    (outWidth outLen : ℕ) :
    prependStore r (callStore state input outWidth outLen) =
      callStore (prependBank (fun _ : Fin r => 0) state) input outWidth outLen := by
  funext p
  cases p <;> simp [prependStore, callStore, threeAddressSpaceStore, packDSStore]

/-- Embedding a zero-register initial state matches `Data.init` on `prependStore`. -/
theorem emb_init_eq (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    emb .state (Data.init (r := r) st) = Data.init (prependStore r st) :=
  Data.ext (funext fun j => by fin_cases j <;> rfl) rfl

/-- Shifting a `threeAddressSpacePeak` at `.state` adds `r` only to its `.state` component. -/
theorem shiftPeak_threeAddressSpacePeak (r statePeak inLen outLen : ℕ) :
    shiftPeak r .state (threeAddressSpacePeak statePeak inLen outLen) =
      threeAddressSpacePeak (statePeak + r) inLen outLen := by
  funext p
  cases p <;> simp [shiftPeak, threeAddressSpacePeak]

/-- Growing `.state` by `r` zeroed cells from an initial zero-filled `callStore` yields the
`initFrontier + r` zero-filled `callStore` with peaks bounded by its final frontiers. -/
theorem growZeroPrefix_callStore_execPeak {B : Basis}
    {r w stateWidth initFrontier outWidth initOutLen : ℕ}
    (initInput : WordRAM.AddressSpace) (hfit : Fits w (initFrontier + r)) :
    let st₀ := callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen
    let st₁ :=
      callStore (zeroAddressSpace stateWidth (initFrontier + r)) initInput outWidth initOutLen
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := B) w
      (growZeroPrefix .state rfl r) (.init st₀)
      (fun u pk => u = .init st₁ ∧ ∀ p, pk p ≤ (st₁ p).frontier) (growZeroCost r) := by
  intro st₀ st₁
  have hst : prependStore r st₀ = st₁ := by
    simp only [st₀, st₁, prependStore_callStore, prependBank_zeroAddressSpace]
  refine (growZeroPrefix_init_execPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (r := r)
    .state rfl (st := st₀) (fun _ => rfl) hfit).mono (fun _ _ ⟨hu, hp⟩ => ?_) le_rfl
  refine ⟨hu.trans ((emb_init_eq r st₀).trans (congrArg AddressSpace.Data.init hst)), fun p => ?_⟩
  rw [hp, ← hst]
  cases p <;> simp [shiftPeak, prependStore, prependBank]

/-! ## Structured code reduction -/

/-- Compile both `initCode` and `opCode` of `P` to `2` CPU registers by parking the `r` virtual
registers in cells `[0, r)` of `.state` and clearing them to `0` on exit. -/
@[expose] def reduceDSCode {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (P : DSCode resizeMode B r) : DSCode resizeMode B 2 where
  initCode := compileWithClear .state rfl φ P.initCode
  opCode := compileWithClear .state rfl φ P.opCode

/-- `reduceDSCode` does not introduce CPU-register-width reads. -/
theorem reduceDSCode_not_readsWidth {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) {P : DSCode resizeMode B r} (h : ¬P.ReadsWidth) :
    ¬(reduceDSCode φ P).ReadsWidth := by
  rintro (hi | ho)
  · exact compileWithClear_not_readsWidth ThreeAddressSpacePort.state rfl φ
      (fun h' => h (.inl h')) hi
  · exact compileWithClear_not_readsWidth ThreeAddressSpacePort.state rfl φ
      (fun h' => h (.inr h')) ho

/-- Variant of `reduceDSCode` for `.full` resizable `.state` banks that prepends `growZeroPrefix`
to `initCode`, keeping `opCode` definitionally equal to `(reduceDSCode φ P).opCode`. -/
@[expose] def reduceDSCodeGrow {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (P : DSCode .full B r) : DSCode .full B 2 where
  initCode := .seq (growZeroPrefix .state rfl r) (reduceDSCode φ P).initCode
  opCode := (reduceDSCode φ P).opCode

/-- `reduceDSCodeGrow` does not introduce CPU-register-width reads. -/
theorem reduceDSCodeGrow_not_readsWidth {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) {P : DSCode .full B r} (h : ¬P.ReadsWidth) :
    ¬(reduceDSCodeGrow φ P).ReadsWidth := by
  have hr := reduceDSCode_not_readsWidth φ h
  rintro (hi | ho)
  · rcases (Code.readsWidth_seq _ _).mp hi with hg | hc
    · exact growZeroPrefix_not_readsWidth ThreeAddressSpacePort.state rfl r hg
    · exact hr (.inl hc)
  · exact hr (.inr ho)

/-! ## Deterministic `StateTransitionImpl` reduction -/

private theorem compileWithClear_call_execPeak {resizeMode : ResizeMode} {B : Basis}
    {r w L n outWidth outLen : ℕ} (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {st inp : WordRAM.AddressSpace} {y : Data ThreeAddressSpacePort r}
    (hfit : Fits w (L + r)) (hwid : w ≤ st.width)
    (hc : CodeExecPeak w c (.init (callStore st inp outWidth outLen))
      (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak L inp.frontier outLen p) n) :
    CodeExecPeak w (compileWithClear .state rfl φ c)
      (.init (callStore (prependBank (fun _ : Fin r => 0) st) inp outWidth outLen))
      (fun z peak => z = embCleared .state y ∧
        ∀ p, peak p ≤ threeAddressSpacePeak (L + r) inp.frontier outLen p)
      (dilation * n + clearCost r) := by
  have h := compileWithClear_execPeak .state rfl φ hArity hfit
    (fun _ => fits_zero w) hwid hc (fun _ _ hp => hp.2 .state)
  rw [emb_init_eq, prependStore_callStore] at h
  refine h.mono (fun _ _ ⟨_, pk, ⟨hy, hpk⟩, hz, hpk'⟩ => ⟨hy ▸ hz, fun p => ?_⟩) le_rfl
  rw [hpk', ← shiftPeak_threeAddressSpacePeak]
  exact shiftPeak_mono hpk p

/-- Reduce a deterministic `StateTransitionImpl` from `r` CPU registers to `2`, uniformly over
`resizeMode`. Shifts `spaceBound`, `peakSpaceBound`, `initFrontier`, and `initPeak` by `+ r`,
scales `initPotential` and `potential` by `dilation`, sets `initTime := dilation * C.initTime +
clearCost r` and `charge s o := dilation * C.charge s o + clearCost r`, and preserves all `.input`
and `.output` fields (and their cell widths) verbatim. -/
@[expose] def reduceStateTransition {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (reduceDSCode φ P) D w stateWidth s₀ where
  spaceBound s := C.spaceBound s + r
  peakSpaceBound s o := C.peakSpaceBound s o + r
  initFrontier := C.initFrontier + r
  initPeak := C.initPeak + r
  initTime := dilation * C.initTime + clearCost r
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + clearCost r
  rep s st' := HasZeroPrefix r st' ∧ C.rep s (dropBank r st')
  potential st' := dilation * C.potential (dropBank r st')
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  encodeOp_bounded := C.encodeOp_bounded
  bounded := fun ⟨hzp, hrep⟩ => ⟨hzp.bounded (C.bounded hrep).1, (C.bounded hrep).2⟩
  frontier_le := fun ⟨_, hrep⟩ => Nat.sub_le_iff_le_add.mp (C.frontier_le hrep)
  init_exec hfit := by
    obtain ⟨y, he, hrep, hpot⟩ := C.init_exec (by fits)
    have he' := compileWithClear_call_execPeak φ hArity hfit hwid he
    rw [prependBank_zeroAddressSpace] at he'
    refine ⟨embCleared .state y, he', ⟨?_, ?_⟩, ?_⟩
    · simpa [embCleared, emb, AddressSpace.Data.init] using
        hasZeroPrefix_prependBank_zero r (y.addressSpaces .state)
    · simpa [embCleared, emb, AddressSpace.Data.init] using hrep
    · simpa [embCleared, emb, AddressSpace.Data.init] using Nat.mul_le_mul_left dilation hpot
  step_exec o hr hv hfit := by
    obtain ⟨hzp, hrep⟩ := hr
    obtain ⟨y, s', a, n, he, hstep, hdec, hrep', hpot⟩ := C.step_exec o hrep hv (by fits)
    have he' := compileWithClear_call_execPeak φ hArity hfit ((C.bounded hrep).2.symm ▸ hwid) he
    rw [hzp.prependBank_dropBank] at he'
    refine ⟨embCleared .state y, s', a, dilation * n + clearCost r, he', hstep, ?_, ⟨?_, ?_⟩, ?_⟩
    · simpa [embCleared, emb, embWith_ne, AddressSpace.Data.init] using hdec
    · simpa [embCleared, emb, AddressSpace.Data.init] using
        hasZeroPrefix_prependBank_zero r (y.addressSpaces .state)
    · simpa [embCleared, emb, AddressSpace.Data.init] using hrep'
    · simp only [embCleared, emb, embWith_park, dropBank_prependBank, AddressSpace.Data.init]
      have hm := Nat.mul_le_mul_left dilation hpot
      rw [Nat.mul_add, Nat.mul_add] at hm
      omega

/-- Variant of `reduceStateTransition` for `.full` resizable `.state` banks that allocates the `r`
zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier` at
initialization time `growZeroCost r + (dilation * C.initTime + clearCost r)`. -/
@[expose] def reduceStateTransitionGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (reduceDSCodeGrow φ P) D w stateWidth s₀ :=
  let R := reduceStateTransition φ hArity hwid C
  { R with
    initFrontier := C.initFrontier
    initTime := growZeroCost r + (dilation * C.initTime + clearCost r)
    init_exec hfit := by
      obtain ⟨y, he, hrep, hpot⟩ := R.init_exec hfit
      obtain ⟨_, _, ⟨_, hpk⟩, hle⟩ := he.init_le_peak.exists_post
      have hfr : C.initFrontier + r ≤ R.initPeak := (hle .state).trans (hpk .state)
      exact ⟨y, CodeExecPeak.seq_eq_le
        (growZeroPrefix_callStore_execPeak C.initInput (by fits)) he, hrep, hpot⟩ }

end Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

end
