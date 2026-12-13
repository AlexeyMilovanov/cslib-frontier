/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Rename
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Realization.Basic

/-!
# Lifting bounded structured word-RAM programs into address-space word RAMs

This module lifts single-memory structured `Cslib.WordRAM.Code` and its deterministic
frontier-bounded executions (`ExecBoundedExact`, `ExecBounded`, register-only `ExecWithin`, and
`Realization.Realizes.SpecBounded`) onto any writable port `t` of a decoupled multi-address-space
signature `σ : AddressSpaceSig ι`. The lifted program runs with identical step counts, leaves
address-space widths, frontiers, and every port `i ≠ t` untouched, and records the entry frontiers
as exact `CodeExecPeak` peaks.

All definitions parameterized by `ι` are universe-polymorphic (`ι : Type*`), and this module stays
independent of randomized execution imports.

## Main definitions

* `Cslib.WordRAM.AddressSpace.singleResizableSig`: single-port fully resizable signature over
  `Unit`.
* `Cslib.WordRAM.AddressSpace.liftSingleOp`: lift a `Cslib.WordRAM.Op` onto a writable port `t`.
* `Cslib.WordRAM.AddressSpace.Code.ofCode`: lift structured `Cslib.WordRAM.Code` onto a writable
  port `t` via `Cslib.Program.Code.map`.
* `Cslib.WordRAM.AddressSpace.Data.toWordRAMData`,
  `Cslib.WordRAM.AddressSpace.Data.embedWordRAM`: project port `t` and registers to
  `Cslib.WordRAM.Data` and write a flat post-state back while preserving widths, frontiers, and
  other ports.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.size_ofCode`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_ofCode`,
  `Cslib.WordRAM.AddressSpace.Code.mapSimulates_ofCode`,
  `Cslib.WordRAM.AddressSpace.Code.rename_ofCode`,
  `Cslib.WordRAM.AddressSpace.Code.mapPort_ofCode`: syntax invariants and functoriality of
  `Code.ofCode`.
* `Cslib.WordRAM.AddressSpace.Data.bounded_embedWordRAM_iff`: sharp characterization of boundedness
  after `Data.embedWordRAM`.
* `Cslib.WordRAM.AddressSpace.liftSingleOp_eval`,
  `Cslib.WordRAM.AddressSpace.eval_fits_of_boundedAccess`: single-op bounded evaluation bridge and
  fit-invariant preservation below `L`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execBoundedExact`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execBounded`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execWithin_regOnly`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_realizesBounded`: zero-overhead deterministic lifting
  into `CodeExecPeak` with exact initial frontier peaks.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.DataStructure

variable {ι : Type*} {σ : AddressSpaceSig ι} {B B' : Basis} {r r' : ℕ}

/-! ## Single-port signature and code lifting -/

/-- Single-address-space fully resizable read-write capability signature indexed by `Unit`. -/
@[expose] def singleResizableSig : AddressSpaceSig Unit := fun _ => .readWrite .full

/-- Lift a single-memory `Cslib.WordRAM.Op` onto a writable address space `t` of signature `σ`. -/
@[expose] def liftSingleOp {ι : Type*} {σ : AddressSpaceSig ι} (t : ι)
    (ht : (σ t).canWrite = true) : WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d t a
  | .store a s => .store t ht a s

namespace Code

/-- Lift a structured single-memory `Cslib.WordRAM.Code` onto a writable port `t` of signature `σ`,
mapping data instructions via `liftSingleOp`, `rand` to `Atom.rand`, and control flow unchanged. -/
@[expose] def ofCode {ι : Type*} {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canWrite = true)
    (c : WordRAM.Code B r) : Code σ B r :=
  c.map (fun
    | .inl o => .op (liftSingleOp t ht o)
    | .inr (dst, src) => .rand dst src) id

/-- Lifting structured code onto port `t` preserves its assembled instruction count. -/
@[simp] theorem size_ofCode (t : ι) (ht : (σ t).canWrite = true) (c : WordRAM.Code B r) :
    (ofCode t ht c).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- Lifted structured code reads the CPU word width iff the source `WordRAM.Code` does. -/
@[simp] theorem readsWidth_ofCode (t : ι) (ht : (σ t).canWrite = true) (c : WordRAM.Code B r) :
    (ofCode t ht c).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | op o =>
    cases o <;> simp [ofCode, Cslib.Program.Code.map, liftSingleOp, ReadsWidth, Atom.ReadsWidth,
      Op.ReadsWidth, WordRAM.Code.ReadsWidth, WordRAM.Op.ReadsWidth]
  | _ =>
    simp_all [ofCode, Cslib.Program.Code.map, ReadsWidth, Atom.ReadsWidth,
      WordRAM.Code.ReadsWidth, or_and_right, exists_or]

/-- Basis-simulation translation commutes with `Code.ofCode`. -/
theorem mapSimulates_ofCode (φ : B.Simulates B') (t : ι) (ht : (σ t).canWrite = true)
    (c : WordRAM.Code B r) :
    (ofCode t ht c).mapSimulates φ = ofCode t ht (c.mapSimulates φ) := by
  induction c with
  | op o => cases o <;> rfl
  | _ => simp_all [ofCode, mapSimulates, WordRAM.Code.mapSimulates, Cslib.Program.Code.map,
      Atom.mapSimulates]

/-- Register renaming commutes with `Code.ofCode`. -/
theorem rename_ofCode (f : Fin r → Fin r') (t : ι) (ht : (σ t).canWrite = true)
    (c : WordRAM.Code B r) :
    (ofCode t ht c).rename f = ofCode t ht (c.rename f) := by
  induction c with
  | op o => cases o <;> rfl
  | _ => simp_all [ofCode, rename, WordRAM.Code.rename, GenericOp.rename, Cslib.Program.Code.map,
      Atom.rename]

/-- Port reindexing shifts the target port of `Code.ofCode` along `f`. -/
theorem mapPort_ofCode {ι₁ ι₂ : Type*} {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
    (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) (t : ι₁) (ht : (σ₁ t).canWrite = true)
    (c : WordRAM.Code B r) :
    (ofCode t ht c).mapPort f hle = ofCode (f t) ((hle t).1 ht) c := by
  induction c with
  | op o => cases o <;> rfl
  | _ => simp_all [ofCode, mapPort, Cslib.Program.Code.map, Atom.mapPort]

end Code

/-! ## Flat-data projection and embedding -/

namespace Data

/-- Project `x : Data ι r` to single-memory `WordRAM.Data r` by exposing port `t`'s backing map. -/
@[expose] def toWordRAMData (t : ι) (x : Data ι r) : WordRAM.Data r :=
  ⟨x.regs, (x.addressSpaces t).mem⟩

/-- Write flat post-state `y : WordRAM.Data r` back into `x` at port `t`, replacing registers and
`t`'s backing map while preserving `t`'s width and frontier and every port `i ≠ t`. -/
@[expose] def embedWordRAM [DecidableEq ι] (t : ι) (x : Data ι r) (y : WordRAM.Data r) :
    Data ι r :=
  Data.setAddressSpace ⟨y.regs, x.addressSpaces⟩ t
    ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier, y.mem⟩

/-- Embedding `y` overwrites the register file with `y.regs`. -/
@[simp] theorem embedWordRAM_regs [DecidableEq ι] (t : ι) (x : Data ι r) (y : WordRAM.Data r) :
    (x.embedWordRAM t y).regs = y.regs := rfl

/-- Embedding `y` at port `t` replaces port `t`'s memory while keeping its width and frontier. -/
@[simp] theorem embedWordRAM_addressSpaces_self [DecidableEq ι] (t : ι) (x : Data ι r)
    (y : WordRAM.Data r) :
    (x.embedWordRAM t y).addressSpaces t =
      ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier, y.mem⟩ := by
  simp [embedWordRAM, setAddressSpace]

/-- Embedding `y` at port `t` leaves every other port `i ≠ t` unchanged. -/
theorem embedWordRAM_addressSpaces_ne [DecidableEq ι] {t i : ι} (hne : i ≠ t) (x : Data ι r)
    (y : WordRAM.Data r) :
    (x.embedWordRAM t y).addressSpaces i = x.addressSpaces i := by
  simp [embedWordRAM, setAddressSpace, Function.update_of_ne hne]

/-- Embedding preserves the cell width of every port. -/
@[simp] theorem embedWordRAM_width [DecidableEq ι] (t : ι) (x : Data ι r) (y : WordRAM.Data r)
    (i : ι) : ((x.embedWordRAM t y).addressSpaces i).width = (x.addressSpaces i).width := by
  rcases eq_or_ne i t with rfl | hne
  · simp
  · rw [embedWordRAM_addressSpaces_ne hne]

/-- Embedding preserves the frontier of every port. -/
@[simp] theorem embedWordRAM_frontier [DecidableEq ι] (t : ι) (x : Data ι r) (y : WordRAM.Data r)
    (i : ι) : ((x.embedWordRAM t y).addressSpaces i).frontier = (x.addressSpaces i).frontier := by
  rcases eq_or_ne i t with rfl | hne
  · simp
  · rw [embedWordRAM_addressSpaces_ne hne]

/-- Projecting port `t` after embedding `y` at `t` recovers `y`. -/
@[simp] theorem toWordRAMData_embedWordRAM [DecidableEq ι] (t : ι) (x : Data ι r)
    (y : WordRAM.Data r) : (x.embedWordRAM t y).toWordRAMData t = y := by
  cases y
  simp [toWordRAMData]

/-- Embedding the projection of `x` at `t` back into `x` is the identity. -/
@[simp] theorem embedWordRAM_toWordRAMData [DecidableEq ι] (t : ι) (x : Data ι r) :
    x.embedWordRAM t (x.toWordRAMData t) = x := by
  refine Data.ext rfl (funext fun i => ?_)
  rcases eq_or_ne i t with rfl | hne
  · simp [toWordRAMData]
  · exact embedWordRAM_addressSpaces_ne hne x _

/-- A second embedding at the same port `t` overwrites the first. -/
@[simp] theorem embedWordRAM_embedWordRAM [DecidableEq ι] (t : ι) (x : Data ι r)
    (y₁ y₂ : WordRAM.Data r) :
    (x.embedWordRAM t y₁).embedWordRAM t y₂ = x.embedWordRAM t y₂ := by
  refine Data.ext rfl (funext fun i => ?_)
  rcases eq_or_ne i t with rfl | hne
  · simp
  · simp [embedWordRAM_addressSpaces_ne hne]

/-- Register updates commute with `embedWordRAM`. -/
theorem embedWordRAM_set [DecidableEq ι] (t : ι) (x : Data ι r) (y : WordRAM.Data r)
    (d : Fin r) (v : ℕ) :
    x.embedWordRAM t (y.set d v) = (x.embedWordRAM t y).set d v := rfl

/-- `x.embedWordRAM t` is injective since `toWordRAMData t` is a left inverse. -/
theorem embedWordRAM_injective [DecidableEq ι] (t : ι) (x : Data ι r) :
    Function.Injective (x.embedWordRAM t) :=
  Function.LeftInverse.injective (toWordRAMData_embedWordRAM t x)

/-- Projecting a bounded state at a port of width at most `w` yields bounded flat data. -/
theorem Bounded.toWordRAMData {w : ℕ} {t : ι} {x : Data ι r} (hx : x.Bounded w)
    (hw : (x.addressSpaces t).width ≤ w) : (x.toWordRAMData t).Bounded w :=
  ⟨hx.1, fun a => ((hx.2 t).mem_fits a).mono hw⟩

/-- Embedding `y` into `x` at port `t` is bounded iff `y`'s registers fit `w` bits, every other
port `i ≠ t` of `x` is bounded, and `y.mem` fits `t`'s width below `t`'s frontier and is zero at and
above it. -/
theorem bounded_embedWordRAM_iff [DecidableEq ι] {w : ℕ} {t : ι} {x : Data ι r}
    {y : WordRAM.Data r} :
    (x.embedWordRAM t y).Bounded w ↔
      (∀ i, Fits w (y.regs i)) ∧
        (∀ i, i ≠ t → (x.addressSpaces i).Bounded) ∧
        (∀ a < (x.addressSpaces t).frontier, Fits (x.addressSpaces t).width (y.mem a)) ∧
        ∀ a, (x.addressSpaces t).frontier ≤ a → y.mem a = 0 := by
  constructor
  · intro ⟨hregs, hst⟩
    have ht : ((x.embedWordRAM t y).addressSpaces t).Bounded := hst t
    rw [embedWordRAM_addressSpaces_self] at ht
    exact ⟨hregs, fun i hi => embedWordRAM_addressSpaces_ne hi x y ▸ hst i, ht.1, ht.2⟩
  · rintro ⟨hregs, hother, hmem, hzero⟩
    refine ⟨hregs, fun i => ?_⟩
    rcases eq_or_ne i t with rfl | hi
    · rw [embedWordRAM_addressSpaces_self]
      exact ⟨hmem, hzero⟩
    · rw [embedWordRAM_addressSpaces_ne hi]
      exact hother i hi

end Data

/-! ## Single-op bridge and fit propagation -/

/-- A successful `L`-bounded evaluation of a flat data instruction preserves `w`-bit fits on all
registers and on memory below `L`. -/
theorem eval_fits_of_boundedAccess {w L : ℕ} {o : WordRAM.Op B r} {u y : WordRAM.Data r}
    (hregs : ∀ i, Fits w (u.regs i)) (hmem : ∀ a < L, Fits w (u.mem a))
    (hb : o.BoundedAccess L u) (he : o.eval w u = some y) :
    (∀ i, Fits w (y.regs i)) ∧ ∀ a < L, Fits w (y.mem a) := by
  have hset {d : Fin r} {v : ℕ} (hv : Fits w v) :
      (∀ i, Fits w ((u.set d v).regs i)) ∧ ∀ a < L, Fits w ((u.set d v).mem a) := by
    refine ⟨fun i => ?_, hmem⟩
    rcases eq_or_ne i d with rfl | hid
    · simpa using hv
    · simpa [Function.update_of_ne hid] using hregs i
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp he
    exact hset hv
  | copy d s =>
    cases he
    exact hset (hregs s)
  | alu f d args =>
    obtain ⟨_, _, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
    exact hset hv
  | load d a =>
    cases he
    exact hset (hmem _ hb)
  | store a s =>
    cases he
    refine ⟨hregs, fun b hbL => ?_⟩
    rcases eq_or_ne b (u.regs a) with rfl | hne
    · simpa using hregs s
    · simpa [Function.update_of_ne hne] using hmem b hbL

/-- Bridge a successful `L`-bounded flat data step on `x.toWordRAMData t` to `liftSingleOp` on `x`
when port `t` has width at least `w`, frontier at least `L`, and fitting registers and `< L`
cells. -/
theorem liftSingleOp_eval [DecidableEq ι] {w L : ℕ} {t : ι} {ht : (σ t).canWrite = true}
    {o : WordRAM.Op B r} {x : Data ι r} {y : WordRAM.Data r}
    (hw : w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (hb : o.BoundedAccess L (x.toWordRAMData t))
    (he : o.eval w (x.toWordRAMData t) = some y) :
    (liftSingleOp t ht o).eval w x = some (x.embedWordRAM t y) := by
  have hset (d : Fin r) (v : ℕ) : x.set d v = x.embedWordRAM t ((x.toWordRAMData t).set d v) := by
    rw [Data.embedWordRAM_set, Data.embedWordRAM_toWordRAMData]
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp he
    exact Data.put_eq_some.mpr ⟨hv, hset d v⟩
  | copy d s =>
    cases he
    exact congrArg some (hset d (x.regs s))
  | alu f d args =>
    obtain ⟨v, hinterp, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
    exact Option.bind_eq_some_iff.mpr ⟨v, hinterp, Data.put_eq_some.mpr ⟨hv, hset d v⟩⟩
  | load d a =>
    cases he
    have ha : x.regs a < (x.addressSpaces t).frontier := lt_of_lt_of_le hb hL
    refine Option.bind_eq_some_iff.mpr ⟨(x.addressSpaces t).mem (x.regs a),
      by simp [AddressSpace.read?, ha], Data.put_eq_some.mpr ⟨hmem _ hb, hset d _⟩⟩
  | store a s =>
    cases he
    have ha : x.regs a < (x.addressSpaces t).frontier := lt_of_lt_of_le hb hL
    have hs : Fits (x.addressSpaces t).width (x.regs s) := (hregs s).mono hw
    simp [liftSingleOp, Op.eval, AddressSpace.write?, ha, hs, Data.embedWordRAM,
      Data.toWordRAMData]

/-! ## Lifting deterministic executions into `CodeExecPeak` -/

/-- Lift an exact frontier-bounded execution of `c` on port `t` into `CodeExecPeak` on
`Code.ofCode t ht c` with exact initial per-port frontiers as peaks and `embedWordRAM` post-state.
-/
theorem CodeExecPeak.of_execBoundedExact [DecidableEq ι] {w L n : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {y : WordRAM.Data r}
    (hw : w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecBoundedExact w L c (x.toWordRAMData t) y n) :
    CodeExecPeak w (Code.ofCode t ht c) x
      (fun z peak => z = x.embedWordRAM t y ∧ ∀ i, peak i = (x.addressSpaces i).frontier) n := by
  let P (x₀ : Data ι r) (y₀ : WordRAM.Data r) (z : Data ι r) (peak : ι → ℕ) : Prop :=
    z = x₀.embedWordRAM t y₀ ∧ (∀ i, peak i = (x₀.addressSpaces i).frontier) ∧
      (∀ i, Fits w (z.regs i)) ∧ ∀ a < L, Fits w ((z.addressSpaces t).mem a)
  have hrefl (x₀ : Data ι r) (hr : ∀ i, Fits w (x₀.regs i))
      (hm : ∀ a < L, Fits w ((x₀.addressSpaces t).mem a)) :
      P x₀ (x₀.toWordRAMData t) x₀ (fun i => (x₀.addressSpaces i).frontier) :=
    ⟨(Data.embedWordRAM_toWordRAMData t x₀).symm, fun _ => rfl, hr, hm⟩
  have join {x₀ : Data ι r} {y₁ y₂ : WordRAM.Data r} {c₂ : Code σ B r} {n₂ : ℕ}
      (hw₀ : w ≤ (x₀.addressSpaces t).width) (hL₀ : L ≤ (x₀.addressSpaces t).frontier)
      (ih₂ : ∀ {x' : Data ι r}, w ≤ (x'.addressSpaces t).width →
        L ≤ (x'.addressSpaces t).frontier → (∀ i, Fits w (x'.regs i)) →
        (∀ a < L, Fits w ((x'.addressSpaces t).mem a)) →
        x'.toWordRAMData t = y₁ → CodeExecPeak w c₂ x' (P x' y₂) n₂) :
      ∀ z₁ pk₁, P x₀ y₁ z₁ pk₁ →
        CodeExecPeak w c₂ z₁ (fun z₂ pk₂ => P x₀ y₂ z₂ (fun i => max (pk₁ i) (pk₂ i))) n₂ := by
    rintro _ _ ⟨rfl, hpk₁, hrz, hmz⟩
    exact (ih₂ (by simp [hw₀]) (by simp [hL₀]) hrz hmz (Data.toWordRAMData_embedWordRAM t x₀ y₁)
      ).mono (fun _ _ ⟨hz₂, hpk₂, hr₂, hm₂⟩ =>
        ⟨by simpa using hz₂, fun i => by simp [hpk₁ i, hpk₂ i], hr₂, hm₂⟩) le_rfl
  suffices hsuff : CodeExecPeak w (Code.ofCode t ht c) x (P x y) n from
    hsuff.mono (fun _ _ ⟨hz, hp, _⟩ => ⟨hz, hp⟩) le_rfl
  generalize hx₀ : x.toWordRAMData t = u at h
  induction h generalizing x with subst hx₀
  | skip => exact .skip (hrefl _ hregs hmem)
  | op hb he =>
    obtain ⟨hr', hm'⟩ := eval_fits_of_boundedAccess hregs hmem hb he
    exact .op (liftSingleOp_eval hw hL hregs hmem hb he)
      ⟨rfl, fun _ => rfl, hr', fun a ha => by simpa using hm' a ha⟩
  | seq _ _ ih₁ ih₂ =>
    exact .seq (ih₁ hw hL hregs hmem rfl) (join hw hL @ih₂)
  | branch_pos hc _ ih =>
    exact .branch_pos ((cond_holds_congr_mem _ _ _).mpr hc) (ih hw hL hregs hmem rfl)
  | branch_neg hc _ ih =>
    exact .branch_neg (mt (cond_holds_congr_mem _ _ _).mp hc) (ih hw hL hregs hmem rfl)
  | loop_exit hc =>
    exact .loop_exit (mt (cond_holds_congr_mem _ _ _).mp hc) (hrefl _ hregs hmem)
  | loop_iter hc _ _ ihb ihl =>
    exact .loop_iter ((cond_holds_congr_mem _ _ _).mpr hc) (ihb hw hL hregs hmem rfl)
      (join hw hL @ihl)
  | loopUntil_exit hc =>
    exact .loopUntil_exit ((cond_holds_congr_mem _ _ _).mpr hc) (hrefl _ hregs hmem)
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .loopUntil_iter (mt (cond_holds_congr_mem _ _ _).mp hc) (ihb hw hL hregs hmem rfl)
      (join hw hL @ihl)

/-- Bounded-time wrapper lifting `ExecBounded` into `CodeExecPeak` on `Code.ofCode t ht c`. -/
theorem CodeExecPeak.of_execBounded [DecidableEq ι] {w L T : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {y : WordRAM.Data r}
    (hw : w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecBounded w L c (x.toWordRAMData t) y T) :
    CodeExecPeak w (Code.ofCode t ht c) x
      (fun z peak => z = x.embedWordRAM t y ∧ ∀ i, peak i = (x.addressSpaces i).frontier) T :=
  let ⟨_, hn, hex⟩ := h
  (of_execBoundedExact ht hw hL hregs hmem hex).mono (fun _ _ hp => hp) hn

/-- Lift any register-only `ExecWithin` execution on `x.toWordRAMData t` into `CodeExecPeak` on
`Code.ofCode t ht c`, requiring no width or fit assumptions on address spaces since `c` never loads
or stores. -/
theorem CodeExecPeak.of_execWithin_regOnly [DecidableEq ι] {w T : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {y : WordRAM.Data r}
    (hc : IsRegOnlyCode c) (h : ExecWithin w c (x.toWordRAMData t) y T) :
    CodeExecPeak w (Code.ofCode t ht c) x
      (fun z peak => z = x.embedWordRAM t y ∧ ∀ i, peak i = (x.addressSpaces i).frontier) T := by
  obtain ⟨n, hn, hex⟩ := ExecBounded.of_execWithin_regOnly (L := 0) hc h
  have hex' : Cslib.Program.Exec (instructionSet w σ B r) (Code.ofCode t ht c)
      (x.embedWordRAM t (x.toWordRAMData t)) (x.embedWordRAM t y) n := by
    refine Cslib.Program.Exec.map (I := boundedInstructionSet w 0 B r)
      (J := instructionSet w σ B r) (state := x.embedWordRAM t) ?_
      (fun cd u => cond_holds_congr_mem cd u.regs u.mem) hex
    rintro (o | _) u v huv
    · obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp huv
      cases o with
      | const d val =>
        obtain ⟨hfit, rfl⟩ := WordRAM.Data.put_eq_some.mp he
        exact Data.put_eq_some.mpr ⟨hfit, rfl⟩
      | copy d s =>
        cases he
        rfl
      | alu f d args =>
        obtain ⟨val, hinterp, hfit, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
        exact Option.bind_eq_some_iff.mpr ⟨val, hinterp, Data.put_eq_some.mpr ⟨hfit, rfl⟩⟩
      | load | store => exact absurd hb (Nat.not_lt_zero _)
    · cases huv
  rw [Data.embedWordRAM_toWordRAMData] at hex'
  exact (of_program_exec hex').mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, congrFun hp⟩) hn

/-- Bridge a frontier-bounded `Realizes.SpecBounded` emitter directly into `CodeExecPeak` on any
writable port `t` of width at least `w` whose hardware frontier bounds the post-execution logical
frontier. -/
theorem CodeExecPeak.of_realizesBounded [DecidableEq ι] {w k l n C : ℕ} {δ α : Type}
    {t : ι} (ht : (σ t).canWrite = true)
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    {emit : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) → WordRAM.Code B r}
    (hspec : Realization.Realizes.SpecBounded B p input output safe work n C emit)
    (frontier : Fin r) (src : Fin k → Fin r) (tmp : Fin (l + n + 1) → Fin r)
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    (hf : ∀ j, tmp j ≠ frontier) (hs : ∀ i, src i ≠ frontier)
    (d : δ) {x : Data ι r} (hw : w ≤ (x.addressSpaces t).width)
    (hx : (x.toWordRAMData t).Bounded w)
    (hin : x.regs ∘ src = input d)
    (hsafe : safe w d (Realization.memoryState frontier (x.toWordRAMData t)))
    (hv : (Memory.spec w).ValidHistory
      (Realization.memoryState frontier (x.toWordRAMData t))
      ((Memory.spec w).clientHistory
        (Realization.memoryState frontier (x.toWordRAMData t)) (p d)))
    (hnoalloc : ((Memory.spec w).clientState
      (Realization.memoryState frontier (x.toWordRAMData t)) (p d)).frontier ≤
        (x.addressSpaces t).frontier) :
    ∃ y : WordRAM.Data r,
      CodeExecPeak w (Code.ofCode t ht (emit frontier src tmp)) x
        (fun z peak => z = x.embedWordRAM t y ∧ ∀ i, peak i = (x.addressSpaces i).frontier)
        (C * (Realization.memoryCost (p d)
          (Realization.memoryState frontier (x.toWordRAMData t)) +
          work d (Realization.memoryState frontier (x.toWordRAMData t)) + 1)) ∧
      Realization.memoryState frontier y =
        (Memory.spec w).clientState
          (Realization.memoryState frontier (x.toWordRAMData t)) (p d) ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (n + 1) i)) =
        output ((Memory.spec w).clientResult
          (Realization.memoryState frontier (x.toWordRAMData t)) (p d)) i) ∧
      ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨_, hrun⟩ := hspec frontier src tmp hi hd hf hs
  obtain ⟨y, hy, hm, hout, hframe⟩ := hrun w d (x.toWordRAMData t) hx hin hsafe hv
  exact ⟨y, of_execBounded ht hw
    (hm ▸ hnoalloc : (Realization.memoryState frontier y).frontier ≤ (x.addressSpaces t).frontier)
    hx.1 (fun a _ => hx.2 a) hy, hm, hout, hframe⟩

end Cslib.WordRAM.AddressSpace

end
