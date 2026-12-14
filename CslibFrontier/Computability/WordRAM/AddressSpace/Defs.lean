/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Basis
public import CslibFrontier.Computability.WordRAM.MapOp
public import CslibFrontier.Computability.WordRAM.AddressSpace

/-!
# Decoupled address-space-based word-RAM CPU

This module defines a flat word-RAM instruction set and semantics whose storage is an indexed family
of independent `Cslib.WordRAM.AddressSpace` banks governed by a capability signature
`Cslib.WordRAM.AddressSpaceSig`. CPU parameters (`Cslib.WordRAM.AddressSpace.CPUModel`, bundling
operation basis, register word width, and register count) are separated from address space cell
widths and frontiers.

Operations fault on out-of-bounds indices, undefined basis operations, empty-address-space shrinks,
and any register load, store, frontier query, or width query whose value does not fit the
destination word width. Growth (`Instr.grow`) is verified demonically by
`Cslib.WordRAM.AddressSpace.DemonicHaltsPeak`, requiring success for every word fitting the grown
address space's cell width whenever the incremented frontier fits the CPU word width. Random
sampling (`Instr.rand`) has no deterministic or demonic transition and faults under `stepWith`.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.CPUModel`: bundle of operation basis, CPU register word width, and
  register count.
* `Cslib.WordRAM.AddressSpace.Op`, `Cslib.WordRAM.AddressSpace.Instr`,
  `Cslib.WordRAM.AddressSpace.Program`: flat data instructions, control instructions, and programs
  gated by an `AddressSpaceSig`.
* `Cslib.WordRAM.AddressSpace.Data`, `Cslib.WordRAM.AddressSpace.Data.Bounded`: register-file and
  address-space-store state and word-width boundedness.
* `Cslib.WordRAM.AddressSpace.State`, `Cslib.WordRAM.AddressSpace.Outcome`: program counter paired
  with `Data` and single-step outcomes.
* `Cslib.WordRAM.AddressSpace.Op.eval`, `Cslib.WordRAM.AddressSpace.stepWith`: faulting
  data-instruction evaluator and single-step transition function parameterized by adversarial fill
  words for `Instr.grow`.
* `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak`, `Cslib.WordRAM.AddressSpace.DemonicHalts`: big-step
  inductive demonic halting relation charging one step per executed instruction (including `halt`)
  and tracking per-address-space peak frontiers.
* `Cslib.WordRAM.AddressSpace.Instr.IsGrowFree`, `Cslib.WordRAM.AddressSpace.Program.IsGrowFree`:
  syntactic absence predicates for `Instr.grow`.
* `Cslib.WordRAM.AddressSpace.Op.ReadsWidth`, `Cslib.WordRAM.AddressSpace.Instr.ReadsWidth`,
  `Cslib.WordRAM.AddressSpace.Program.ReadsWidth`: syntactic CPU-register-width read predicates
  with decidability instances.
* `Cslib.WordRAM.AddressSpace.Op.mapPort`: reindex address space ports of a data instruction along a
  port map backed by pointwise capability inclusion.
* `Cslib.WordRAM.AddressSpace.Op.weaken`, `Cslib.WordRAM.AddressSpace.Instr.weaken`,
  `Cslib.WordRAM.AddressSpace.Program.weaken`: capability weakening along pointwise `≤` on
  `AddressSpaceSig`.
* `Cslib.WordRAM.AddressSpace.Op.mapSimulates`, `Cslib.WordRAM.AddressSpace.Instr.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Program.mapSimulates`: translation of basis operations along
  `Basis.Simulates`.

## Main results

* `Cslib.WordRAM.AddressSpace.Op.eval_bounded`, `Cslib.WordRAM.AddressSpace.Op.eval_regs_fits`,
  `Cslib.WordRAM.AddressSpace.Op.eval_width_eq`,
  `Cslib.WordRAM.AddressSpace.Op.eval_readOnly_eq`,
  `Cslib.WordRAM.AddressSpace.Op.eval_frontier_le`,
  `Cslib.WordRAM.AddressSpace.Op.eval_le_frontier_of_not_canShrink`,
  `Cslib.WordRAM.AddressSpace.Op.eval_mono_width`: invariant preservation, capability bounds, and
  CPU-register-width monotonicity for `Op.eval`.
* `Cslib.WordRAM.AddressSpace.Op.eval_mapSimulates_of_some`,
  `Cslib.WordRAM.AddressSpace.Op.eval_mapSimulates_ofHom`: preservation of defined evaluations along
  `Basis.Simulates` and exact invariance along `Basis.Hom`.
* `Cslib.WordRAM.AddressSpace.Op.readsWidth_of_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Instr.readsWidth_of_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Program.readsWidth_of_mapSimulates`: basis simulations do not
  introduce CPU-register-width reads.
* `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.mono`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.exists_post`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.strengthen`: postcondition/budget monotonicity,
  postcondition non-vacuity, and inductive invariant strengthening.
* `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.bounded`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.width_eq`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.readOnly_eq`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.frontier_le_of_not_canGrow`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.le_frontier_of_not_canShrink`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.le_peak`: preservation of boundedness, cell widths,
  read-only address spaces, frontier direction limits, and endpoint dominance by peak frontiers.
* `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.weaken`,
  `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.mapSimulates`: zero-overhead transport of demonic
  halting along pointwise `≤` on `AddressSpaceSig` and `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.DemonicHaltsPeak.stepWith_cases`,
  `Cslib.WordRAM.AddressSpace.stepWith_bounded`, `Cslib.WordRAM.AddressSpace.stepWith_congr_fill`:
  single-step unfolding of `DemonicHaltsPeak` against `stepWith`, boundedness preservation, and fill
  independence on grow-free programs.
-/

public section

namespace Cslib.WordRAM.AddressSpace

/-! ## CPU model and instructions -/

/-- Decoupled CPU parameters independent of address space signatures, cell widths, and frontiers. -/
structure CPUModel where
  /-- Operation basis evaluated by `Op.alu`. -/
  basis : Basis
  /-- Bit-width of each CPU register. -/
  wordWidth : ℕ
  /-- Number of CPU registers. -/
  regs : ℕ

/-- Flat data instructions over address space signature `σ`, operation basis `B`, and `r` registers.
-/
inductive Op {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) where
  /-- Load the literal `v` into register `d`, faulting if `v` does not fit the CPU width. -/
  | const (d : Fin r) (v : ℕ)
  /-- Copy register `s` into register `d`. -/
  | copy (d s : Fin r)
  /-- Apply basis operation `f` to `args` and store the result in register `d`. -/
  | alu (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r)
  /-- Load cell `regs a` of address space `t` into register `d`, checking bounds and CPU width. -/
  | load (d : Fin r) (t : ι) (a : Fin r)
  /-- Store register `s` into cell `regs a` of writable address space `t`, checking bounds and
  address space width. -/
  | store (t : ι) (ht : (σ t).canWrite = true) (a s : Fin r)
  /-- Pop the last cell from shrinkable address space `t`, faulting when the address space is empty.
  -/
  | shrink (t : ι) (ht : (σ t).canShrink = true)
  /-- Write the allocated frontier of address space `t` into register `d`, checking CPU width. -/
  | addressSpaceLen (d : Fin r) (t : ι)
  /-- Write the cell width of address space `t` into register `d`, checking CPU width. -/
  | addressSpaceWidth (d : Fin r) (t : ι)

/-- Flat instructions over address space signature `σ`, operation basis `B`, and `r` registers. -/
inductive Instr {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) where
  /-- Execute data instruction `o` and advance the program counter by `1`. -/
  | op (o : Op σ B r)
  /-- Append one uninitialized fitting cell to growable address space `t` and write its index (the
  old frontier) into register `d`, faulting if `frontier + 1` does not fit the CPU width. -/
  | grow (d : Fin r) (t : ι) (ht : (σ t).canGrow = true)
  /-- Unconditionally jump to instruction index `target`. -/
  | jump (target : ℕ)
  /-- Jump to `target` if register condition `c` holds, otherwise advance by `1`. -/
  | branch (c : Cond r) (target : ℕ)
  /-- Halt execution, exposing the current `AddressSpaceStore` as the observable output. -/
  | halt
  /-- Sample uniformly into `dst` bounded by the value in register `src` under randomized
  semantics; faults under deterministic and demonic execution. -/
  | rand (dst src : Fin r)

/-- A flat address-space-machine program indexed by the program counter. -/
abbrev Program {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) := List (Instr σ B r)

/-! ## Machine data, states, and outcomes -/

/-- Register file paired with an indexed store of word address spaces. -/
@[ext]
structure Data (ι : Type*) (r : ℕ) where
  /-- Contents of the CPU registers. -/
  regs : Fin r → ℕ
  /-- Indexed family of word address spaces. -/
  addressSpaces : AddressSpaceStore ι

namespace Data

variable {ι : Type*} {r : ℕ}

/-- Initial machine data with all registers cleared to `0` and address space store `addressSpaces`.
-/
@[expose] def init (addressSpaces : AddressSpaceStore ι) : Data ι r :=
  ⟨fun _ => 0, addressSpaces⟩

/-- Replace register `i` with `v`, leaving all address spaces unchanged. -/
@[expose] def set (x : Data ι r) (i : Fin r) (v : ℕ) : Data ι r :=
  ⟨Function.update x.regs i v, x.addressSpaces⟩

/-- Updating a register replaces the register file via `Function.update`. -/
theorem set_regs (x : Data ι r) (i : Fin r) (v : ℕ) :
    (x.set i v).regs = Function.update x.regs i v := rfl

/-- Updating a register leaves all address spaces unchanged. -/
theorem set_addressSpaces (x : Data ι r) (i : Fin r) (v : ℕ) :
    (x.set i v).addressSpaces = x.addressSpaces := rfl

/-- Replace address space `t` with `addressSpace`, leaving all registers and other address spaces
unchanged. -/
@[expose] def setAddressSpace [DecidableEq ι] (x : Data ι r) (t : ι)
    (addressSpace : AddressSpace) : Data ι r :=
  ⟨x.regs, Function.update x.addressSpaces t addressSpace⟩

/-- Store `v` into register `i` if it fits in `w` bits, and return `none` otherwise. -/
@[expose] def put (w : ℕ) (x : Data ι r) (i : Fin r) (v : ℕ) : Option (Data ι r) :=
  if Fits w v then some (x.set i v) else none

/-- Machine data is bounded at CPU width `w` when every register fits in `w` bits and every address
space in `addressSpaces` satisfies `AddressSpace.Bounded`. -/
@[expose] def Bounded (w : ℕ) (x : Data ι r) : Prop :=
  (∀ i, Fits w (x.regs i)) ∧ x.addressSpaces.Bounded

/-- `put` succeeds iff `v` fits in `w` bits and yields `x.set i v`. -/
theorem put_eq_some {w : ℕ} {x y : Data ι r} {i : Fin r} {v : ℕ} :
    x.put w i v = some y ↔ Fits w v ∧ x.set i v = y := by
  simp [put]

/-- Initializing machine data from a bounded address space store produces bounded data at any CPU
width. -/
theorem bounded_init (w : ℕ) {addressSpaces : AddressSpaceStore ι} (ht : addressSpaces.Bounded) :
    (init (r := r) addressSpaces).Bounded w :=
  ⟨fun _ => fits_zero w, ht⟩

/-- Setting a register to a `w`-fitting word preserves `Data.Bounded w`. -/
theorem Bounded.set {w : ℕ} {x : Data ι r} (hx : x.Bounded w) {i : Fin r} {v : ℕ}
    (hv : Fits w v) : (x.set i v).Bounded w :=
  ⟨fun j => by by_cases hji : j = i <;> simp [Data.set, hji, hv, hx.1 j], hx.2⟩

/-- Replacing port `t` with a bounded address space preserves `Data.Bounded w`. -/
theorem Bounded.setAddressSpace [DecidableEq ι] {w : ℕ} {x : Data ι r} (hx : x.Bounded w)
    {t : ι} {bank : AddressSpace} (hb : bank.Bounded) :
    (x.setAddressSpace t bank).Bounded w :=
  ⟨hx.1, fun i => by by_cases hit : i = t <;> simp [Data.setAddressSpace, hit, hb, hx.2 i]⟩

end Data

/-- Execution state consisting of a program counter and machine data. -/
@[ext]
structure State (ι : Type*) (r : ℕ) where
  /-- Index of the next instruction to fetch. -/
  pc : ℕ
  /-- Current registers and address spaces. -/
  data : Data ι r

/-- Initial execution state starting at instruction `0` with zeroed registers and `addressSpaces`.
-/
@[expose] def State.init {ι : Type*} {r : ℕ} (addressSpaces : AddressSpaceStore ι) : State ι r :=
  ⟨0, .init addressSpaces⟩

/-- Outcome of executing a single instruction under `stepWith`. -/
inductive Outcome (ι : Type*) (r : ℕ) where
  /-- Continue execution from state `s`. -/
  | next (s : State ι r)
  /-- Terminate normally with final address space store `addressSpaces`. -/
  | halt (addressSpaces : AddressSpaceStore ι)
  /-- Abort execution due to a fault. -/
  | fault

/-! ## Operational semantics -/

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-- Evaluate a single data instruction at CPU register width `w`, returning `none` on fault. -/
@[expose] def Op.eval [DecidableEq ι] (w : ℕ) : Op σ B r → Data ι r → Option (Data ι r)
  | .const d v, x => x.put w d v
  | .copy d s, x => some (x.set d (x.regs s))
  | .alu f d args, x => (B.interp w f (x.regs ∘ args)).bind (x.put w d)
  | .load d t a, x => ((x.addressSpaces t).read? (x.regs a)).bind (x.put w d)
  | .store t _ a s, x =>
      ((x.addressSpaces t).write? (x.regs a) (x.regs s)).map (x.setAddressSpace t)
  | .shrink t _, x => (x.addressSpaces t).pop?.map (x.setAddressSpace t)
  | .addressSpaceLen d t, x => x.put w d (x.addressSpaces t).frontier
  | .addressSpaceWidth d t, x => x.put w d (x.addressSpaces t).width

private theorem bounded_put {w : ℕ} {x y : Data ι r} (hx : x.Bounded w) {i : Fin r} {v : ℕ}
    (h : x.put w i v = some y) : y.Bounded w := by
  obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
  exact hx.set hv

private theorem eval_addressSpace_step [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) :
    y.addressSpaces t = x.addressSpaces t ∨
      ((σ t).canWrite = true ∧ ∃ a v, (x.addressSpaces t).write? a v = some (y.addressSpaces t)) ∨
      ((σ t).canShrink = true ∧ (x.addressSpaces t).pop? = some (y.addressSpaces t)) := by
  cases o with
  | const d v | addressSpaceLen d t' | addressSpaceWidth d t' =>
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp h
    exact Or.inl rfl
  | copy d s =>
    cases h
    exact Or.inl rfl
  | alu | load =>
    obtain ⟨v, -, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp hput
    exact Or.inl rfl
  | store t' ht' a s =>
    obtain ⟨bank, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases eq_or_ne t t' with rfl | hne
    · exact Or.inr (Or.inl ⟨ht', x.regs a, x.regs s, by simpa [Data.setAddressSpace] using hw⟩)
    · exact Or.inl (by simp [Data.setAddressSpace, Function.update_of_ne hne])
  | shrink t' ht' =>
    obtain ⟨bank, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases eq_or_ne t t' with rfl | hne
    · exact Or.inr (Or.inr ⟨ht', by simpa [Data.setAddressSpace] using hp⟩)
    · exact Or.inl (by simp [Data.setAddressSpace, Function.update_of_ne hne])

/-- A successful `Op.eval` preserves `Data.Bounded w`. -/
theorem Op.eval_bounded [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (hx : x.Bounded w) (h : o.eval w x = some y) : y.Bounded w := by
  cases o with
  | const | addressSpaceLen | addressSpaceWidth => exact bounded_put hx h
  | copy d s =>
    cases h
    exact hx.set (hx.1 s)
  | alu | load =>
    obtain ⟨_, -, hput⟩ := Option.bind_eq_some_iff.mp h
    exact bounded_put hx hput
  | store t _ a s =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hx.setAddressSpace ((hx.2 t).write? hw)
  | shrink t _ =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hx.setAddressSpace ((hx.2 t).pop? hp)

/-- A successful `Op.eval` preserves `w`-bit fitting of every CPU register. -/
theorem Op.eval_regs_fits [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (hx : ∀ i, Fits w (x.regs i)) (h : o.eval w x = some y) : ∀ i, Fits w (y.regs i) := by
  have hset {d : Fin r} {v : ℕ} (hv : Fits w v) (i : Fin r) : Fits w ((x.set d v).regs i) := by
    by_cases hi : i = d <;> simp [Data.set, hi, hv, hx i]
  cases o with
  | const | addressSpaceLen | addressSpaceWidth =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    exact hset hv
  | copy _ s =>
    cases h
    exact hset (hx s)
  | alu | load =>
    obtain ⟨_, -, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    exact hset hv
  | store | shrink =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hx

/-- `Op.eval` preserves the cell width of every address space. -/
theorem Op.eval_width_eq [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) : (y.addressSpaces t).width = (x.addressSpaces t).width := by
  rcases eval_addressSpace_step h t with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := AddressSpace.write?_eq_some.mp hw
    rw [← hw']
  · obtain ⟨-, hp'⟩ := AddressSpace.pop?_eq_some.mp hp
    rw [← hp']

/-- `Op.eval` leaves every read-only address space unchanged. -/
theorem Op.eval_readOnly_eq [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) {t : ι} (hro : (σ t).canWrite = false) :
    y.addressSpaces t = x.addressSpaces t := by
  rcases eval_addressSpace_step h t with heq | ⟨hw, -⟩ | ⟨hs, -⟩
  · exact heq
  · exact absurd hw (by simp [hro])
  · exact absurd (AddressSpaceMode.canWrite_of_canShrink hs) (by simp [hro])

/-- No data instruction increases any address space's frontier. -/
theorem Op.eval_frontier_le [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    (h : o.eval w x = some y) (t : ι) :
    (y.addressSpaces t).frontier ≤ (x.addressSpaces t).frontier := by
  rcases eval_addressSpace_step h t with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := AddressSpace.write?_eq_some.mp hw
    rw [← hw']
  · obtain ⟨-, hp'⟩ := AddressSpace.pop?_eq_some.mp hp
    rw [← hp']
    exact Nat.sub_le _ _

/-- `Op.eval` never shrinks an address space whose mode disallows shrinking. -/
theorem Op.eval_le_frontier_of_not_canShrink [DecidableEq ι] {w : ℕ} {o : Op σ B r}
    {x y : Data ι r} (h : o.eval w x = some y) {t : ι} (hns : (σ t).canShrink = false) :
    (x.addressSpaces t).frontier ≤ (y.addressSpaces t).frontier := by
  rcases eval_addressSpace_step h t with heq | ⟨-, _, _, hw⟩ | ⟨hs, -⟩
  · rw [heq]
  · obtain ⟨-, -, hw'⟩ := AddressSpace.write?_eq_some.mp hw
    rw [← hw']
  · exact absurd hs (by simp [hns])

/-- Execute one instruction of `p` at CPU width `w`, initializing a cell allocated by `Instr.grow`
on address space `t` with `fill t % 2 ^ width`. -/
@[expose] def stepWith [DecidableEq ι] (w : ℕ) (fill : ι → ℕ)
    (p : Program σ B r) (s : State ι r) : Outcome ι r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval w s.data with
    | some x => .next ⟨s.pc + 1, x⟩
    | none => .fault
  | some (.grow d t _) =>
    let bank := s.data.addressSpaces t
    if Fits w (bank.frontier + 1) then
      let v := fill t % 2 ^ bank.width
      let t' : AddressSpace :=
        ⟨bank.width, bank.frontier + 1, Function.update bank.mem bank.frontier v⟩
      .next ⟨s.pc + 1, (s.data.setAddressSpace t t').set d bank.frontier⟩
    else
      .fault
  | some (.jump target) => .next ⟨target, s.data⟩
  | some (.branch c target) =>
    .next ⟨if c.Holds ⟨s.data.regs, fun _ => 0⟩ then target else s.pc + 1, s.data⟩
  | some .halt => .halt s.data.addressSpaces
  | some (.rand _ _) => .fault

/-- Big-step demonic halting with per-address-space peak frontier tracking. Every executed
instruction, including `halt`, consumes `1` step from `bound`. On `Instr.grow`, the incremented
frontier must fit in `w` bits and execution must succeed for every fitting fill word `v`. -/
inductive DemonicHaltsPeak [DecidableEq ι] (w : ℕ) (p : Program σ B r) :
    State ι r → (AddressSpaceStore ι → (ι → ℕ) → Prop) → ℕ → Prop where
  /-- Halt within any nonzero step budget `bound + 1`, recording each address space's current
  frontier as its peak. -/
  | halt {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some .halt →
      post s.data.addressSpaces (fun t => (s.data.addressSpaces t).frontier) →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Execute data instruction `o` and fold the pre-step frontiers into the peak function. -/
  | op {s : State ι r} {o : Op σ B r} {x : Data ι r}
      {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.op o) →
      o.eval w s.data = some x →
      DemonicHaltsPeak w p ⟨s.pc + 1, x⟩
        (fun fin peak => post fin (fun t => max (s.data.addressSpaces t).frontier (peak t))) bound →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Grow address space `t` by one cell, branching universally over every fitting initial value
  `v`. -/
  | grow {s : State ι r} {d : Fin r} {t : ι} {ht : (σ t).canGrow = true}
      {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.grow d t ht) →
      Fits w ((s.data.addressSpaces t).frontier + 1) →
      (∀ v t', (s.data.addressSpaces t).push? v = some t' →
        DemonicHaltsPeak w p
          ⟨s.pc + 1, (s.data.setAddressSpace t t').set d (s.data.addressSpaces t).frontier⟩
          (fun fin peak =>
            post fin (fun i => max (s.data.addressSpaces i).frontier (peak i))) bound) →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Jump unconditionally to `target`. -/
  | jump {s : State ι r} {target : ℕ}
      {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.jump target) →
      DemonicHaltsPeak w p ⟨target, s.data⟩ post bound →
      DemonicHaltsPeak w p s post (bound + 1)
  /-- Branch to `target` when `c` holds of the current registers, otherwise step to `s.pc + 1`. -/
  | branch {s : State ι r} {c : Cond r} {target : ℕ}
      {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
      p[s.pc]? = some (.branch c target) →
      DemonicHaltsPeak w p
        ⟨if c.Holds ⟨s.data.regs, fun _ => 0⟩ then target else s.pc + 1, s.data⟩
        post bound →
      DemonicHaltsPeak w p s post (bound + 1)

/-- Big-step demonic halting ignoring the per-address-space peak frontier trace. -/
abbrev DemonicHalts [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (post : AddressSpaceStore ι → Prop) (bound : ℕ) : Prop :=
  DemonicHaltsPeak w p s (fun fin _ => post fin) bound

/-! ## Syntactic predicates and program translations -/

/-- An instruction is `grow`-free when it is not `Instr.grow`. -/
@[expose] def Instr.IsGrowFree : Instr σ B r → Prop
  | .grow .. => False
  | _ => True

/-- Decidability of `Instr.IsGrowFree`. -/
instance (i : Instr σ B r) : Decidable i.IsGrowFree :=
  match i with
  | .grow .. => isFalse id
  | .op _ | .jump _ | .branch _ _ | .halt | .rand _ _ => isTrue trivial

/-- A program is `grow`-free when none of its instructions is `Instr.grow`. -/
@[expose] def Program.IsGrowFree (p : Program σ B r) : Prop :=
  ∀ i ∈ p, i.IsGrowFree

/-- Decidability of `Program.IsGrowFree`. -/
instance (p : Program σ B r) : Decidable p.IsGrowFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsGrowFree))

/-- The data instruction reads the CPU register width `w` by applying a basis operation marked with
`Basis.ReadsWidth`. `Op.addressSpaceWidth d t` reads the address space's own `width` rather than
the CPU register width `w`, so it does not count as reading `w` when the store is fixed. An
embedding coupling a bank's `width` to `w` must account for it if emitting `addressSpaceWidth`. -/
@[expose] def Op.ReadsWidth : Op σ B r → Prop
  | .alu f _ _ => B.ReadsWidth f
  | _ => False

/-- Decidability of `Op.ReadsWidth`. -/
instance : DecidablePred (Op.ReadsWidth (σ := σ) (B := B) (r := r)) := fun o =>
  match o with
  | .alu f _ _ => inferInstanceAs (Decidable (B.ReadsWidth f))
  | .const .. | .copy .. | .load .. | .store .. | .shrink ..
  | .addressSpaceLen .. | .addressSpaceWidth .. => isFalse id

/-- The instruction reads the CPU register width `w`. -/
@[expose] def Instr.ReadsWidth : Instr σ B r → Prop
  | .op o => o.ReadsWidth
  | _ => False

/-- Decidability of `Instr.ReadsWidth`. -/
instance : DecidablePred (Instr.ReadsWidth (σ := σ) (B := B) (r := r)) := fun i =>
  match i with
  | .op o => inferInstanceAs (Decidable o.ReadsWidth)
  | .grow .. | .jump .. | .branch .. | .halt | .rand .. => isFalse id

/-- A program reads the CPU register width `w` if one of its instructions does. -/
@[expose] def Program.ReadsWidth (p : Program σ B r) : Prop :=
  ∃ i ∈ p, i.ReadsWidth

/-- Decidability of `Program.ReadsWidth`. -/
instance (p : Program σ B r) : Decidable p.ReadsWidth :=
  inferInstanceAs (Decidable (∃ i ∈ p, i.ReadsWidth))

/-- A successful evaluation of a data instruction that does not read the CPU register width gives
the same result at any larger width `w' ≥ w` with the address space store fixed (including
`Op.addressSpaceWidth`, which only checks `Fits w` on the bank's fixed cell width; tracking issue
`#13293`). -/
theorem Op.eval_mono_width [DecidableEq ι] {w w' : ℕ} {o : Op σ B r} {x y : Data ι r}
    (ho : ¬o.ReadsWidth) (h : o.eval w x = some y) (hw : w ≤ w') :
    o.eval w' x = some y := by
  cases o with
  | const | addressSpaceLen | addressSpaceWidth =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    exact Data.put_eq_some.mpr ⟨hv.mono hw, rfl⟩
  | alu f d args =>
    obtain ⟨v, hf, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    rw [Op.eval, B.interp_mono_of_not_readsWidth f ho hw hf hv, Option.bind_some]
    exact Data.put_eq_some.mpr ⟨hv.mono hw, rfl⟩
  | load d t a =>
    obtain ⟨v, hread, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    rw [Op.eval, hread, Option.bind_some]
    exact Data.put_eq_some.mpr ⟨hv.mono hw, rfl⟩
  | copy | store | shrink => exact h

/-- Reindex the address space ports referenced by a data instruction along `f`. -/
@[expose] def Op.mapPort {ι₁ : Type*} {ι₂ : Type*}
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
    (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) : Op σ₁ B r → Op σ₂ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu fn d args => .alu fn d args
  | .load d t a => .load d (f t) a
  | .store t ht a s =>
    let ⟨hwrite, _, _⟩ := hle t
    .store (f t) (hwrite ht) a s
  | .shrink t ht =>
    let ⟨_, _, hshrink⟩ := hle t
    .shrink (f t) (hshrink ht)
  | .addressSpaceLen d t => .addressSpaceLen d (f t)
  | .addressSpaceWidth d t => .addressSpaceWidth d (f t)

/-- Coerce a data instruction along a pointwise inclusion of address space capabilities. -/
@[expose] def Op.weaken (hσ : σ₁ ≤ σ₂) (o : Op σ₁ B r) : Op σ₂ B r :=
  o.mapPort id hσ

/-- Coerce an instruction along a pointwise inclusion of address space capabilities. -/
@[expose] def Instr.weaken (hσ : σ₁ ≤ σ₂) : Instr σ₁ B r → Instr σ₂ B r
  | .op o => .op (o.weaken hσ)
  | .grow d t ht =>
    let ⟨_, hgrow, _⟩ := hσ t
    .grow d t (hgrow ht)
  | .jump target => .jump target
  | .branch c target => .branch c target
  | .halt => .halt
  | .rand dst src => .rand dst src

/-- Coerce every instruction of a program along a pointwise inclusion of address space capabilities.
-/
@[expose] def Program.weaken (hσ : σ₁ ≤ σ₂) (p : Program σ₁ B r) : Program σ₂ B r :=
  p.map (Instr.weaken hσ)

/-- Weakening a data instruction's address space signature does not change `Op.eval`. -/
@[simp]
theorem Op.eval_weaken [DecidableEq ι] (hσ : σ₁ ≤ σ₂) (w : ℕ) (o : Op σ₁ B r) (x : Data ι r) :
    (o.weaken hσ).eval w x = o.eval w x := by
  cases o <;> rfl

/-- Translate the basis operation symbol inside a data instruction along a basis simulation `φ`. -/
@[expose] def Op.mapSimulates (φ : B.Simulates B') : Op σ B r → Op σ B' r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu (φ.map f) d fun a => args (Fin.cast (φ.arity_map f) a)
  | .load d t a => .load d t a
  | .store t ht a s => .store t ht a s
  | .shrink t ht => .shrink t ht
  | .addressSpaceLen d t => .addressSpaceLen d t
  | .addressSpaceWidth d t => .addressSpaceWidth d t

/-- Translate an instruction's basis operations along a basis simulation `φ`. -/
@[expose] def Instr.mapSimulates (φ : B.Simulates B') : Instr σ B r → Instr σ B' r
  | .op o => .op (o.mapSimulates φ)
  | .grow d t ht => .grow d t ht
  | .jump target => .jump target
  | .branch c target => .branch c target
  | .halt => .halt
  | .rand dst src => .rand dst src

/-- Translate every instruction of a program along a basis simulation `φ`. -/
@[expose] def Program.mapSimulates (φ : B.Simulates B') (p : Program σ B r) : Program σ B' r :=
  p.map (Instr.mapSimulates φ)

/-- Translating a program along a basis simulation preserves its length. -/
@[simp]
theorem Program.length_mapSimulates (φ : B.Simulates B') (p : Program σ B r) :
    (p.mapSimulates φ).length = p.length :=
  List.length_map _

/-- A successful evaluation of a data instruction is preserved under `Op.mapSimulates`. -/
theorem Op.eval_mapSimulates_of_some [DecidableEq ι] {w : ℕ} (φ : B.Simulates B')
    {o : Op σ B r} {x y : Data ι r} (h : o.eval w x = some y) :
    (o.mapSimulates φ).eval w x = some y := by
  cases o with
  | alu f d args =>
    obtain ⟨v, hv, hput⟩ := Option.bind_eq_some_iff.mp h
    have hv' : B'.interp w (φ.map f)
        (x.regs ∘ fun a => args (Fin.cast (φ.arity_map f) a)) = some v :=
      φ.eval_some w f (x.regs ∘ args) hv
    rw [Op.mapSimulates, Op.eval, hv', Option.bind_some]
    exact hput
  | const | copy | load | store | shrink | addressSpaceLen | addressSpaceWidth => exact h

/-- Translating a data instruction along a basis homomorphism preserves `Op.eval`, including faults.
-/
@[simp]
theorem Op.eval_mapSimulates_ofHom [DecidableEq ι] (φ : B.Hom B') (w : ℕ) (o : Op σ B r)
    (x : Data ι r) : (o.mapSimulates (.ofHom φ)).eval w x = o.eval w x := by
  cases o with
  | alu f d args =>
    exact congrArg (·.bind (x.put w d)) (φ.interp_map w f (x.regs ∘ args))
  | const | copy | load | store | shrink | addressSpaceLen | addressSpaceWidth => rfl

/-- A data instruction translated along a simulation reads the CPU word width only if the original
instruction does. -/
theorem Op.readsWidth_of_mapSimulates (φ : B.Simulates B') {o : Op σ B r}
    (h : (o.mapSimulates φ).ReadsWidth) : o.ReadsWidth := by
  cases o with
  | alu f _ _ => exact φ.readsWidth_of_map f h
  | const | copy | load | store | shrink | addressSpaceLen | addressSpaceWidth => exact h

/-- An instruction translated along a simulation reads the CPU word width only if the original
instruction does. -/
theorem Instr.readsWidth_of_mapSimulates (φ : B.Simulates B') {i : Instr σ B r}
    (h : (i.mapSimulates φ).ReadsWidth) : i.ReadsWidth := by
  cases i with
  | op o => exact Op.readsWidth_of_mapSimulates φ h
  | grow | jump | branch | halt | rand => exact h

/-- A program translated along a simulation reads the CPU word width only if the original program
does. -/
theorem Program.readsWidth_of_mapSimulates (φ : B.Simulates B') {p : Program σ B r}
    (h : (p.mapSimulates φ).ReadsWidth) : p.ReadsWidth := by
  obtain ⟨i, hi, hr⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact ⟨j, hj, Instr.readsWidth_of_mapSimulates φ hr⟩

/-! ## Core execution theorems -/

/-- Weaken the postcondition and enlarge the step bound of a `DemonicHaltsPeak` derivation. -/
theorem DemonicHaltsPeak.mono [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post₁ post₂ : AddressSpaceStore ι → (ι → ℕ) → Prop} {b₁ b₂ : ℕ}
    (h : DemonicHaltsPeak w p s post₁ b₁)
    (hpost : ∀ fin peak, post₁ fin peak → post₂ fin peak) (hb : b₁ ≤ b₂) :
    DemonicHaltsPeak w p s post₂ b₂ := by
  induction h generalizing post₂ b₂ with
  | halt hpc hp =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .halt hpc (hpost _ _ hp)
  | op hpc heval _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .op hpc heval (ih (fun _ _ hp => hpost _ _ hp) (Nat.le_of_succ_le_succ hb))
  | grow hpc hfit _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ =>
      exact .grow hpc hfit fun v t' hpush =>
        ih v t' hpush (fun _ _ hp => hpost _ _ hp) (Nat.le_of_succ_le_succ hb)
  | jump hpc _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .jump hpc (ih hpost (Nat.le_of_succ_le_succ hb))
  | branch hpc _ ih =>
    cases b₂ with
    | zero => cases hb
    | succ b₂ => exact .branch hpc (ih hpost (Nat.le_of_succ_le_succ hb))

/-- Every `DemonicHaltsPeak` derivation admits at least one final store and peak profile satisfying
`post` (instantiating every `grow` step with fill word `0`). -/
theorem DemonicHaltsPeak.exists_post [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    ∃ fin peak, post fin peak := by
  induction h with
  | halt _ hp => exact ⟨_, _, hp⟩
  | op _ _ _ ih =>
    obtain ⟨fin, _, hp⟩ := ih
    exact ⟨fin, _, hp⟩
  | jump _ _ ih | branch _ _ ih => exact ih
  | grow _ _ _ ih =>
    obtain ⟨fin, _, hp⟩ := ih 0 _ (AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩)
    exact ⟨fin, _, hp⟩

/-- Conjoin any backward-preserved invariant `inv` onto the postcondition of `DemonicHaltsPeak`. -/
theorem DemonicHaltsPeak.strengthen [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    {inv : Data ι r → AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hhalt : ∀ x, inv x x.addressSpaces (fun t => (x.addressSpaces t).frontier))
    (hop : ∀ {o : Op σ B r} {x y fin peak}, o.eval w x = some y →
      inv y fin peak → inv x fin (fun t => max (x.addressSpaces t).frontier (peak t)))
    (hgrow : ∀ {d : Fin r} {t : ι} {x : Data ι r} {v : ℕ} {t' : AddressSpace} {fin peak},
      (σ t).canGrow = true →
      Fits w ((x.addressSpaces t).frontier + 1) →
      (x.addressSpaces t).push? v = some t' →
      inv ((x.setAddressSpace t t').set d (x.addressSpaces t).frontier) fin peak →
      inv x fin (fun i => max (x.addressSpaces i).frontier (peak i)))
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s (fun fin peak => post fin peak ∧ inv s.data fin peak) bound := by
  induction h with
  | halt hpc hp => exact .halt hpc ⟨hp, hhalt _⟩
  | op hpc heval _ ih =>
    exact .op hpc heval (ih.mono (fun _ _ ⟨hp, hi⟩ => ⟨hp, hop heval hi⟩) le_rfl)
  | @grow _ _ _ ht _ _ hpc hfit _ ih =>
    exact .grow hpc hfit fun v t' hpush =>
      (ih v t' hpush).mono (fun _ _ ⟨hp, hi⟩ => ⟨hp, hgrow ht hfit hpush hi⟩) le_rfl
  | jump hpc _ ih => exact .jump hpc ih
  | branch hpc _ ih => exact .branch hpc ih

/-- Starting from a bounded address space store, demonic halting ends in a bounded address space
store. -/
theorem DemonicHaltsPeak.bounded [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (ht : s.data.addressSpaces.Bounded) (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s (fun fin peak => post fin peak ∧ fin.Bounded) bound := by
  refine (h.strengthen (inv := fun x fin _ => x.addressSpaces.Bounded → fin.Bounded)
    (fun _ hbt => hbt) (fun heval ih hbt => ih fun i => ?_)
    (fun {_ t _ _ _ _ _} _ _ hpush ih hbt => ih fun i => ?_)).mono
    (fun _ _ ⟨hp, hi⟩ => ⟨hp, hi ht⟩) le_rfl
  · rcases eval_addressSpace_step heval i with heq | ⟨-, _, _, hw⟩ | ⟨-, hp⟩
    · exact heq ▸ hbt i
    · exact (hbt i).write? hw
    · exact (hbt i).pop? hp
  · rcases eq_or_ne i t with rfl | hit
    · simpa [Data.set, Data.setAddressSpace] using (hbt i).push? hpush
    · simpa [Data.set, Data.setAddressSpace, Function.update_of_ne hit] using hbt i

/-- Every address space retains its initial cell width across a halting execution. -/
theorem DemonicHaltsPeak.width_eq [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧ ∀ t, (fin t).width = (s.data.addressSpaces t).width)
      bound := by
  refine h.strengthen (inv := fun x fin _ => ∀ t, (fin t).width = (x.addressSpaces t).width)
    (fun _ _ => rfl) (fun heval ih t => (ih t).trans (Op.eval_width_eq heval t))
    (fun {d t x v t' _ _} _ _ hpush ih i => ?_)
  rcases eq_or_ne i t with rfl | hit
  · obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
    simpa [Data.set, Data.setAddressSpace] using ih i
  · simpa [Data.set, Data.setAddressSpace, Function.update_of_ne hit] using ih i

/-- Every read-only address space is untouched across a halting execution. -/
theorem DemonicHaltsPeak.readOnly_eq [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧ ∀ t, (σ t).canWrite = false → fin t = s.data.addressSpaces t)
      bound := by
  refine h.strengthen
    (inv := fun x fin _ => ∀ t, (σ t).canWrite = false → fin t = x.addressSpaces t)
    (fun _ _ _ => rfl)
    (fun heval ih t hro => (ih t hro).trans (Op.eval_readOnly_eq heval hro))
    (fun {d t x v t' _ _} ht _ _ ih i hro => ?_)
  rcases eq_or_ne i t with rfl | hit
  · exact absurd (AddressSpaceMode.canWrite_of_canGrow ht) (by simp [hro])
  · simpa [Data.set, Data.setAddressSpace, Function.update_of_ne hit] using ih i hro

/-- Every address space lacking grow permission ends with frontier at most its initial frontier and
keeps its initial frontier as its peak across a halting execution. -/
theorem DemonicHaltsPeak.frontier_le_of_not_canGrow [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (σ t).canGrow = false →
          (fin t).frontier ≤ (s.data.addressSpaces t).frontier ∧
            peak t = (s.data.addressSpaces t).frontier)
      bound := by
  refine h.strengthen
    (inv := fun x fin peak => ∀ t, (σ t).canGrow = false →
      (fin t).frontier ≤ (x.addressSpaces t).frontier ∧ peak t = (x.addressSpaces t).frontier)
    (fun _ _ _ => ⟨le_rfl, rfl⟩)
    (fun heval ih t hng =>
      let hle := Op.eval_frontier_le heval t
      let ⟨hfin, hpeak⟩ := ih t hng
      ⟨hfin.trans hle, Nat.max_eq_left (hpeak.le.trans hle)⟩)
    (fun {d t x v t' _ _} ht _ _ ih i hng => ?_)
  rcases eq_or_ne i t with rfl | hit
  · exact absurd ht (by simp [hng])
  · obtain ⟨hfin, hpeak⟩ := ih i hng
    simp only [Data.set, Data.setAddressSpace, Function.update_of_ne hit] at hfin hpeak
    exact ⟨hfin, Nat.max_eq_left hpeak.le⟩

/-- No address space lacking shrink permission ends with a smaller frontier than it started with. -/
theorem DemonicHaltsPeak.le_frontier_of_not_canShrink [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (σ t).canShrink = false → (s.data.addressSpaces t).frontier ≤ (fin t).frontier)
      bound := by
  refine h.strengthen
    (inv := fun x fin _ =>
      ∀ t, (σ t).canShrink = false → (x.addressSpaces t).frontier ≤ (fin t).frontier)
    (fun _ _ _ => le_rfl)
    (fun heval ih t hns => (Op.eval_le_frontier_of_not_canShrink heval hns).trans (ih t hns))
    (fun {d t x v t' _ _} _ _ hpush ih i hns => ?_)
  rcases eq_or_ne i t with rfl | hit
  · obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
    exact (Nat.le_succ _).trans (by simpa [Data.set, Data.setAddressSpace] using ih i hns)
  · simpa [Data.set, Data.setAddressSpace, Function.update_of_ne hit] using ih i hns

/-- Each address space's recorded peak frontier bounds both its initial frontier and its halting
frontier. -/
theorem DemonicHaltsPeak.le_peak [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w p s
      (fun fin peak => post fin peak ∧
        ∀ t, (s.data.addressSpaces t).frontier ≤ peak t ∧ (fin t).frontier ≤ peak t) bound :=
  h.strengthen
    (inv := fun x fin peak =>
      ∀ t, (x.addressSpaces t).frontier ≤ peak t ∧ (fin t).frontier ≤ peak t)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ ih t => ⟨Nat.le_max_left _ _, (ih t).2.trans (Nat.le_max_right _ _)⟩)
    (fun _ _ _ ih i => ⟨Nat.le_max_left _ _, (ih i).2.trans (Nat.le_max_right _ _)⟩)

/-- Taking pointwise maxima of recorded peak frontiers with the initial state's frontiers does not
change `DemonicHaltsPeak`. -/
theorem DemonicHaltsPeak.max_init_frontier_iff [DecidableEq ι] {w pc : ℕ} {p : Program σ B r}
    {x : Data ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ} :
    DemonicHaltsPeak w p ⟨pc, x⟩
      (fun fin peak => post fin (fun t => max (x.addressSpaces t).frontier (peak t))) bound ↔
    DemonicHaltsPeak w p ⟨pc, x⟩ post bound := by
  have hEq {peak : ι → ℕ} (hle : ∀ t, (x.addressSpaces t).frontier ≤ peak t) :
      (fun t => max (x.addressSpaces t).frontier (peak t)) = peak :=
    funext fun t => Nat.max_eq_right (hle t)
  exact ⟨fun h => h.le_peak.mono (fun _ _ ⟨hp, hle⟩ => hEq (fun t => (hle t).1) ▸ hp) le_rfl,
    fun h => h.le_peak.mono (fun _ _ ⟨hp, hle⟩ => (hEq (fun t => (hle t).1)).symm ▸ hp) le_rfl⟩

/-- Weakening a program's address space signature preserves `DemonicHaltsPeak` with zero step
overhead. -/
theorem DemonicHaltsPeak.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (hσ : σ₁ ≤ σ₂) (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w (p.weaken hσ) s post bound := by
  induction h with
  | halt hpc hp => exact .halt (by simp [Program.weaken, hpc, Instr.weaken]) hp
  | @op _ o _ _ _ hpc heval _ ih =>
    exact .op (o := o.weaken hσ) (by simp [Program.weaken, hpc, Instr.weaken])
      (by simpa using heval) ih
  | @grow _ _ t ht _ _ hpc hfit _ ih =>
    let ⟨_, hgrow, _⟩ := hσ t
    exact .grow (ht := hgrow ht) (by simp [Program.weaken, hpc, Instr.weaken]) hfit ih
  | jump hpc _ ih => exact .jump (by simp [Program.weaken, hpc, Instr.weaken]) ih
  | branch hpc _ ih => exact .branch (by simp [Program.weaken, hpc, Instr.weaken]) ih

/-- Translating a program along a basis simulation preserves `DemonicHaltsPeak` with zero step
overhead. -/
theorem DemonicHaltsPeak.mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (φ : B.Simulates B') (h : DemonicHaltsPeak w p s post bound) :
    DemonicHaltsPeak w (p.mapSimulates φ) s post bound := by
  induction h with
  | halt hpc hp => exact .halt (by simp [Program.mapSimulates, hpc, Instr.mapSimulates]) hp
  | @op _ o _ _ _ hpc heval _ ih =>
    exact .op (o := o.mapSimulates φ) (by simp [Program.mapSimulates, hpc, Instr.mapSimulates])
      (Op.eval_mapSimulates_of_some φ heval) ih
  | @grow _ _ _ ht _ _ hpc hfit _ ih =>
    exact .grow (ht := ht) (by simp [Program.mapSimulates, hpc, Instr.mapSimulates]) hfit ih
  | jump hpc _ ih => exact .jump (by simp [Program.mapSimulates, hpc, Instr.mapSimulates]) ih
  | branch hpc _ ih => exact .branch (by simp [Program.mapSimulates, hpc, Instr.mapSimulates]) ih

/-- Unfold one step of `DemonicHaltsPeak` against `stepWith` for any fill function `fill`. -/
theorem DemonicHaltsPeak.stepWith_cases [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop} {bound : ℕ}
    (h : DemonicHaltsPeak w p s post (bound + 1)) (fill : ι → ℕ) :
    (stepWith w fill p s = .halt s.data.addressSpaces ∧
      post s.data.addressSpaces (fun t => (s.data.addressSpaces t).frontier)) ∨
    ∃ s', stepWith w fill p s = .next s' ∧
      DemonicHaltsPeak w p s'
        (fun fin peak =>
          post fin (fun t => max (s.data.addressSpaces t).frontier (peak t))) bound := by
  cases h with
  | halt hpc hp => exact Or.inl ⟨by simp [stepWith, hpc], hp⟩
  | op hpc heval hnext => exact Or.inr ⟨_, by simp [stepWith, hpc, heval], hnext⟩
  | @grow _ d t _ _ _ hpc hfit hnext =>
    let bank := s.data.addressSpaces t
    let v := fill t % 2 ^ bank.width
    let t' : AddressSpace :=
      ⟨bank.width, bank.frontier + 1, Function.update bank.mem bank.frontier v⟩
    have hpush : bank.push? v = some t' :=
      AddressSpace.push?_eq_some.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
    exact Or.inr ⟨_, by simp [stepWith, hpc, hfit, bank, v, t'], hnext v t' hpush⟩
  | jump hpc hnext | branch hpc hnext =>
    exact Or.inr ⟨_, by simp [stepWith, hpc], DemonicHaltsPeak.max_init_frontier_iff.mpr hnext⟩

/-- A continuing `stepWith` transition preserves `Data.Bounded w`. -/
theorem stepWith_bounded [DecidableEq ι] {w : ℕ} {fill : ι → ℕ} {p : Program σ B r}
    {s s' : State ι r} (hx : s.data.Bounded w) (h : stepWith w fill p s = .next s') :
    s'.data.Bounded w := by
  unfold stepWith at h
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    rw [hpc] at h
    cases instr with
    | op o =>
      dsimp only at h
      cases heval : o.eval w s.data with
      | none => simp [heval] at h
      | some x =>
        rw [heval] at h
        cases h
        exact Op.eval_bounded hx heval
    | grow d t ht =>
      dsimp only at h
      split at h
      · rename_i hfit
        cases h
        exact (hx.setAddressSpace ((hx.2 t).push?
          (AddressSpace.push?_eq_some.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩))).set
          (hfit.of_le (Nat.le_succ _))
      · cases h
    | jump _ | branch _ _ =>
      cases h
      exact hx
    | halt | rand _ _ => cases h

/-- On a grow-free program, `stepWith` is independent of the adversarial fill function. -/
theorem stepWith_congr_fill [DecidableEq ι] {w : ℕ} (fill₁ fill₂ : ι → ℕ)
    {p : Program σ B r} (hg : p.IsGrowFree) (s : State ι r) :
    stepWith w fill₁ p s = stepWith w fill₂ p s := by
  unfold stepWith
  cases hpc : p[s.pc]? with
  | none => rfl
  | some instr =>
    cases instr with
    | grow => exact (hg _ (List.mem_of_getElem? hpc)).elim
    | op _ | jump _ | branch _ _ | halt | rand _ _ => rfl

end Cslib.WordRAM.AddressSpace

end
