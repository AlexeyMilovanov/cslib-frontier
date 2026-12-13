/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Constant-factor register-count reduction for the word RAM

Compiles any `r`-register word-RAM program over a basis `B` of maximum operation arity at most `2`
that simulates `exactAdditive` (covering `Basis.additive`, `Basis.arithmetic`, `Basis.standard`,
and `Basis.exact`) down to `3` physical registers (`r0`, `r1`, `rBase`).

Memory is transformed via `FourRussians.shiftAddr` and `FourRussians.memInsert` around a single
dividing address `base` cached in `rBase`:
* addresses `a < base` remain in place;
* virtual register `j : Fin r` is parked at `base + off + j.val` inside `[base, base + slots)`
  (with `off = 0, slots = r` for standalone programs, leaving room for a temporary slot at `base`
  when `off = 1, slots = r + 1` in data-structure wrappers);
* addresses `a ≥ base` are shifted to `a + slots`.

For standalone programs starting from `State.init input`, `initBase` sets `base = input.length + 1`
in `6` instructions without scanning the input, so sublinear-time bounds are preserved up to the
uniform constant factor `dilation = 14`. Clearing `r0` and `r1` after each compiled step makes the
state embedding `emb` a deterministic injection `Data r → Data 3`. This module provides the shared
layout, structured and flat compilers, and deterministic simulation theorems.

Structured bounds (`compileCode_execBoundedExact`, `compileCode_execBounded`, and
`reduceCode_execBounded`) carry the explicit target access bound `targetBound base slots L` (which
equals `L + slots` when `base ≤ L`, via `targetBound_eq_add_of_le`). Flat `reduceProgram_executes*`
and `reduceCode_executes*` wrap the repository's unbounded `Executes` predicate and therefore
certify source-headroom discharge, time dilation, and output preservation.

Optional `subWidth = true` runs the compiled program at word width `w + 1`, emulating any
`ReadsWidth` operation returning `w` by subtracting `1` (assuming `WidthSuccSpec B w` for abstract
bases), which discharges all memory-address headroom conditions on unrestricted runs whenever
`r < 2 ^ w`. At the original width `w`, `FitsLayout.of_bitSpace` discharges headroom for contiguous
`S`-word memory (`S * w ≤ 2 ^ w`) once `2 ≤ w` and `2 * slots < 2 ^ w`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.exactAdditive`: sub-basis of `Basis.exact` containing addition and
  non-underflowing subtraction, with simulations into `additive`, `arithmetic`, `standard`, and
  `exact`.
* `Cslib.WordRAM.RegisterReduce.dilation`: uniform per-step and code-size overhead factor (`14`).
* `Cslib.WordRAM.RegisterReduce.emb`, `Cslib.WordRAM.RegisterReduce.decode`: injective `3`-register
  memory-parked embedding and its left inverse.
* `Cslib.WordRAM.RegisterReduce.FitsLayout`: word-fit and headroom conditions for `[base, base +
  slots)` and shifted addresses below `L`, with `FitsLayout.of_bitSpace` and
  `FitsLayout.of_succWidth`.
* `Cslib.WordRAM.RegisterReduce.compileCode`, `Cslib.WordRAM.RegisterReduce.reduceCode`:
  structured `Code B r → Code B 3` compiler and standalone `State.init` wrapper.
* `Cslib.WordRAM.RegisterReduce.compileProgram`, `Cslib.WordRAM.RegisterReduce.reduceProgram`:
  direct per-instruction flat `Program B r → Program B 3` compiler (with dilation independent of
  program length) and standalone wrapper.

## Main results

* `Cslib.WordRAM.RegisterReduce.compileCode_size_le`,
  `Cslib.WordRAM.RegisterReduce.compileProgramAt_length_le`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_length_le`: linear code-size bounds.
* `Cslib.WordRAM.RegisterReduce.compileCode_execBoundedExact`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execWithin_succ_width`: deterministic structured
  simulation (with explicit `targetBound` certificate).
* `Cslib.WordRAM.RegisterReduce.reduceProgram_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_succ_width`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_succ_width`: deterministic standalone theorems
  and both no-headroom corollaries.

This reduction is original library engineering formalizing textbook register spilling into memory.
-/

public section

namespace Cslib.WordRAM

/-- Data operations satisfy `Op.BoundedAccess (2 ^ w)` whenever all register values fit in `w`
bits. -/
theorem Op.BoundedAccess.of_bounded {B : Basis} {r w : ℕ} {o : Op B r}
    {x : Data r} (hx : x.Bounded w) : o.BoundedAccess (2 ^ w) x := by
  cases o with
  | const | copy | alu => trivial
  | load _ addr | store addr _ => exact hx.1 addr

end Cslib.WordRAM

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §1. Arithmetic sub-basis and basis witnesses -/

/-- Exact addition and non-underflowing subtraction sub-basis shared by `Basis.additive`,
`Basis.arithmetic`, `Basis.standard`, and `Basis.exact`. -/
abbrev exactAdditive : Basis :=
  Basis.exact.restrict (· ∈ [StandardOp.bin .add, .bin .sub])

/-- `exactAdditive` is simulated by `Basis.exact`. -/
def exactAdditiveSimExact : exactAdditive.Simulates .exact :=
  .ofHom (Basis.restrictHom _ _)

/-- `exactAdditive` is simulated by `Basis.standard`. -/
def exactAdditiveSimStandard : exactAdditive.Simulates .standard :=
  Basis.Simulates.exactStandard.comp exactAdditiveSimExact

/-- `exactAdditive` is simulated by `Basis.additive`. -/
def exactAdditiveSimAdditive : exactAdditive.Simulates .additive where
  toHom :=
    { toFun := fun f => ⟨f.val, f.property⟩
      arity_eq := fun _ => rfl }
  eval_some w f args {v} h := by
    rcases f with ⟨f, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h
    · dsimp only [exactAdditive, Basis.additive, Basis.restrict, Basis.exact, Basis.standard,
        StandardOp.evalExact, StandardOp.eval, BinOp.evalExact, BinOp.eval] at h ⊢
      split_ifs at h
      exact h
  readsWidth_of_map _ h := h

/-- `exactAdditive` is simulated by `Basis.arithmetic`. -/
def exactAdditiveSimArithmetic : exactAdditive.Simulates .arithmetic :=
  (Basis.Simulates.ofHom Basis.additiveHomArithmetic).comp exactAdditiveSimAdditive

/-- Simulated addition instruction `d ← i + j` in any basis simulating `exactAdditive`. -/
@[expose] def addOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) : Op B r :=
  let sym : exactAdditive.Op := ⟨.bin .add, List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

/-- Simulated non-underflowing subtraction instruction `d ← i - j`. -/
@[expose] def subOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) : Op B r :=
  let sym : exactAdditive.Op := ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

theorem addOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(addOp φ d i j).ReadsWidth := fun h => by
  cases φ.readsWidth_of_map ⟨.bin .add, List.mem_cons_self⟩ h

theorem subOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(subOp φ d i j).ReadsWidth := fun h => by
  cases φ.readsWidth_of_map ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩ h

private theorem eval_exactBinOp {B : Basis} {r w v : ℕ} (φ : exactAdditive.Simulates B)
    (sym : exactAdditive.Op) (har : exactAdditive.Arity sym = 2) (d i j : Fin r) (x : Data r)
    (hex : exactAdditive.interp w sym (fun a => ![x.regs i, x.regs j] (Fin.cast har a)) = some v)
    (hfit : Fits w v) :
    (Op.alu (φ.map sym) d (fun a => ![i, j] (Fin.cast ((φ.arity_map sym).trans har) a))).eval w x =
      some (x.set d v) := by
  have h := φ.eval_some w sym _ hex
  have harg : (x.regs ∘ fun a => ![i, j] (Fin.cast ((φ.arity_map sym).trans har) a)) =
      fun a => ![x.regs i, x.regs j] (Fin.cast har (Fin.cast (φ.arity_map sym) a)) := by
    have h2 : ∀ b : Fin 2, x.regs (![i, j] b) = ![x.regs i, x.regs j] b := by
      intro b
      fin_cases b <;> rfl
    exact funext fun a => h2 _
  rw [Op.eval_alu, harg, h]
  exact Data.put_of_fits hfit

theorem eval_addOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hfit : Fits w (x.regs i + x.regs j)) :
    (addOp φ d i j).eval w x = some (x.set d (x.regs i + x.regs j)) :=
  eval_exactBinOp φ ⟨.bin .add, List.mem_cons_self⟩ rfl d i j x rfl hfit

theorem eval_subOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hle : x.regs j ≤ x.regs i) (hfit : Fits w (x.regs i - x.regs j)) :
    (subOp φ d i j).eval w x = some (x.set d (x.regs i - x.regs j)) :=
  eval_exactBinOp φ ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩ rfl d i j x
    (by simp [exactAdditive, Basis.restrict, Basis.exact, StandardOp.evalExact, BinOp.evalExact,
      hle]) hfit

theorem arity_le_two_additive (f : Basis.additive.Op) : Basis.additive.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.additive, Basis.restrict, Basis.standard, StandardOp.arity]

theorem arity_le_two_arithmetic (f : Basis.arithmetic.Op) : Basis.arithmetic.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.arithmetic, Basis.restrict, Basis.standard, StandardOp.arity]

theorem arity_le_two_standard (f : Basis.standard.Op) : Basis.standard.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

theorem arity_le_two_exact (f : Basis.exact.Op) : Basis.exact.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

/-- Contract on `ReadsWidth` operations enabling exact emulation of width `w` at physical width
`w + 1` by subtracting `1`. -/
@[expose] def WidthSuccSpec (B : Basis) (w : ℕ) : Prop :=
  ∀ (f : B.Op) (args : Fin (B.Arity f) → ℕ) (v : ℕ),
    B.ReadsWidth f → B.interp w f args = some v →
      v = w ∧ B.interp (w + 1) f args = some (w + 1)

theorem widthSuccSpec_additive (w : ℕ) : WidthSuccSpec .additive w := by
  rintro ⟨f, hf⟩ _ _ hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cases hr

theorem widthSuccSpec_arithmetic (w : ℕ) : WidthSuccSpec .arithmetic w := by
  rintro ⟨f, hf⟩ _ _ hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hr

theorem widthSuccSpec_standard (w : ℕ) : WidthSuccSpec .standard w := by
  rintro f _ _ hr h
  cases f with
  | bin _ => cases hr
  | width => exact ⟨(Option.some.inj h).symm, rfl⟩

theorem widthSuccSpec_exact (w : ℕ) : WidthSuccSpec .exact w := by
  rintro f _ _ hr h
  cases f with
  | bin _ => cases hr
  | width => exact ⟨(Option.some.inj h).symm, rfl⟩

/-! ## §2. Three-register layout, embedding, and headroom -/

/-- First scratch physical register. -/
abbrev r0 : Fin 3 := 0

/-- Second scratch physical register. -/
abbrev r1 : Fin 3 := 1

/-- Dedicated physical register caching the split-point address `base`. -/
abbrev rBase : Fin 3 := 2

/-- Uniform per-instruction step and static code-size dilation factor. -/
abbrev dilation : ℕ := 14

/-- Number of instructions in `initBase`, which caches `input.length + 1` in `rBase`. -/
abbrev initBaseSteps : ℕ := 6

/-- Physical word width used when `subWidth` toggles `w + 1` emulation. -/
@[expose] def targetWidth (subWidth : Bool) (w : ℕ) : ℕ :=
  if subWidth then w + 1 else w

/-- Monotonicity of `Fits` from `w` to `targetWidth subWidth w`. -/
theorem fits_targetWidth {subWidth : Bool} {w v : ℕ} (h : Fits w v) :
    Fits (targetWidth subWidth w) v := by
  cases subWidth
  · exact h
  · exact h.mono (Nat.le_succ w)

/-- Upper address bound for the translated execution given source bound `L`. -/
@[expose] def targetBound (base slots L : ℕ) : ℕ :=
  max (base + slots) (shiftAddr base slots L)

/-- When `base ≤ L`, the target address frontier simplifies to `L + slots`. -/
theorem targetBound_eq_add_of_le {base slots L : ℕ} (h : base ≤ L) :
    targetBound base slots L = L + slots := by
  simp only [targetBound, shiftAddr_ge h]
  omega

/-- Contents of the reserved slice `[base, base + slots)`: virtual register `j` sits at
`base + off + j.val`, and all padding/doorstep addresses hold `door`. -/
@[expose] def slotMem {r : ℕ} (base off door : ℕ) (regs : Fin r → ℕ) (a : ℕ) : ℕ :=
  if h : off ≤ a - base ∧ a - base - off < r then regs ⟨a - base - off, h.2⟩ else door

/-- Translated memory inserting `slotMem base off door x.regs` into `[base, base + slots)` and
shifting virtual addresses `a ≥ base` upward by `slots`. -/
@[expose] def embMem {r : ℕ} (base off slots door : ℕ) (x : Data r) : ℕ → ℕ :=
  memInsert base slots (slotMem base off door x.regs) x.mem

/-- Three-register machine data carrying `v0`, `v1` in the scratch registers, `base` in `rBase`,
and `embMem base off slots door x` in memory. -/
@[expose] def embWith {r : ℕ} (base off slots door v0 v1 : ℕ) (x : Data r) : Data 3 :=
  ⟨![v0, v1, base], embMem base off slots door x⟩

/-- Canonical `3`-register embedding with both scratch registers cleared to `0`. -/
@[expose] def emb {r : ℕ} (base off slots door : ℕ) (x : Data r) : Data 3 :=
  embWith base off slots door 0 0 x

/-- Recover the virtual `r`-register data from a `3`-register machine state. -/
@[expose] def decode {r : ℕ} (base off slots : ℕ) (z : Data 3) : Data r :=
  ⟨fun j => z.mem (base + off + j.val), fun a => z.mem (shiftAddr base slots a)⟩

/-- Word-fit and headroom conditions ensuring the reserved slice `[base, base + slots)` and every
shifted source address below `L` fit in physical width `w'`. -/
structure FitsLayout (r w' base off slots L : ℕ) : Prop where
  /-- Virtual register indices `0, …, r - 1` shifted by `off` stay inside `slots`. -/
  off_add_le : off + r ≤ slots
  /-- The end of the reserved slice fits in a `w'`-bit word. -/
  base_add_fits : Fits w' (base + slots)
  /-- Every shifted source address `a < L` with `base ≤ a` fits in a `w'`-bit word. -/
  addr_fits : ∀ a < L, base ≤ a → Fits w' (a + slots)

namespace FitsLayout

theorem of_bound {r w' base off slots L : ℕ} (hoff : off + r ≤ slots)
    (hbase : Fits w' (base + slots)) (hL : L + slots ≤ 2 ^ w') :
    FitsLayout r w' base off slots L where
  off_add_le := hoff
  base_add_fits := hbase
  addr_fits _ ha _ := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha slots) hL

/-- Discharge headroom automatically at the same word width `w` when contiguous `S`-word memory
satisfies `S * w ≤ 2 ^ w`, `2 ≤ w`, and `2 * slots < 2 ^ w`. -/
theorem of_bitSpace {r w base off slots S : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ S) (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hslots : 2 * slots < 2 ^ w) :
    FitsLayout r w base off slots S := by
  have hS : S ≤ 2 ^ w / w := (Nat.le_div_iff_mul_le (by omega)).mpr hSw
  have hdiv : 2 ^ w / w ≤ 2 ^ w / 2 := Nat.div_le_div_left hw2 (by decide)
  have hfit : Fits w (S + slots) := by
    rw [fits_iff]
    omega
  exact of_bound hoff (hfit.of_le (by omega)) hfit.le

/-- Discharge headroom unconditionally at word width `w + 1` whenever `base ≤ 2 ^ w` and
`slots < 2 ^ w`. -/
theorem of_succWidth {r w base off slots : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w) :
    FitsLayout r (w + 1) base off slots (2 ^ w) := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by
    rw [Nat.pow_succ]
    omega
  exact of_bound hoff (by rw [fits_iff, hpow]; omega) (by omega)

theorem slot_off_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (off + j.val) :=
  h.base_add_fits.of_le (by have := h.off_add_le; omega)

theorem slot_addr_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (base + (off + j.val)) :=
  h.base_add_fits.of_le (by have := h.off_add_le; omega)

theorem slots_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L) :
    Fits w' slots :=
  h.base_add_fits.of_le (Nat.le_add_left slots base)

end FitsLayout

theorem shiftAddr_lt_targetBound {base slots L a : ℕ} (ha : a < L) :
    shiftAddr base slots a < targetBound base slots L := by
  unfold targetBound
  by_cases h : a < base
  · rw [shiftAddr_lt h]
    omega
  · rw [shiftAddr_ge (by omega), shiftAddr_ge (by omega)]
    omega

theorem slot_lt_targetBound {r base off slots L : ℕ} (hoff : off + r ≤ slots) (j : Fin r) :
    base + off + j.val < targetBound base slots L := by
  unfold targetBound
  omega

@[simp]
theorem embMem_slot {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) (j : Fin r) :
    embMem base off slots door x (base + off + j.val) = x.regs j := by
  rw [embMem, memInsert_tab _ _ (by omega) (by omega)]
  have hcond : off ≤ base + off + j.val - base ∧ base + off + j.val - base - off < r := by omega
  simp only [slotMem, hcond]
  exact congrArg x.regs (Fin.ext (by dsimp only; omega))

@[simp]
theorem embMem_shiftAddr {r : ℕ} (base off slots door : ℕ) (x : Data r) (a : ℕ) :
    embMem base off slots door x (shiftAddr base slots a) = x.mem a :=
  memInsert_shiftAddr base slots _ x.mem a

theorem embMem_door {r : ℕ} {base off slots door : ℕ} (hoff : 0 < off) (hslots : 0 < slots)
    (x : Data r) : embMem base off slots door x base = door := by
  rw [embMem, memInsert_tab _ _ le_rfl (by omega)]
  simp [slotMem, show ¬off ≤ 0 by omega]

theorem embMem_eq_of_lt {r : ℕ} (base off slots door : ℕ) (x : Data r) {a : ℕ} (ha : a < base) :
    embMem base off slots door x a = x.mem a := by
  simpa [shiftAddr_lt ha] using embMem_shiftAddr base off slots door x a

theorem embMem_update_slot {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) (j : Fin r) (v : ℕ) :
    Function.update (embMem base off slots door x) (base + off + j.val) v =
      embMem base off slots door (x.set j v) := by
  ext a
  by_cases ha : a = base + off + j.val
  · subst ha
    rw [Function.update_self, embMem_slot hoff]
    simp [Data.set]
  · rw [Function.update_of_ne ha]
    simp only [embMem, memInsert, Data.set_mem]
    split_ifs with h1 h2
    · rfl
    · simp only [slotMem]
      split_ifs with hc
      · refine (Function.update_of_ne (fun heq => ha ?_) _ _).symm
        have := congrArg Fin.val heq
        simp only at this
        omega
      · rfl
    · rfl

theorem embMem_update_shiftAddr {r : ℕ} (base off slots door : ℕ) (x : Data r) (a v : ℕ) :
    Function.update (embMem base off slots door x) (shiftAddr base slots a) v =
      embMem base off slots door (x.write a v) :=
  memInsert_update_shiftAddr base slots _ x.mem a v

theorem decode_embWith {r : ℕ} {base off slots door v0 v1 : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) : decode base off slots (embWith base off slots door v0 v1 x) = x :=
  Data.ext (funext fun j => embMem_slot hoff x j) (funext fun a => embMem_shiftAddr _ _ _ _ x a)

theorem decode_emb {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) (x : Data r) :
    decode base off slots (emb base off slots door x) = x :=
  decode_embWith hoff x

theorem embWith_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (f0 f1 : Data r → ℕ) :
    Function.Injective fun x => embWith base off slots door (f0 x) (f1 x) x := fun _ _ h => by
  simpa only [decode_embWith hoff] using congrArg (decode (r := r) base off slots) h

theorem emb_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) :
    Function.Injective (emb (r := r) base off slots door) :=
  embWith_injective (r := r) hoff (fun _ => 0) (fun _ => 0)

theorem embMem_init {r : ℕ} (input : List ℕ) :
    embMem (r := r) (input.length + 1) 0 r 0 (.init input) = (Data.init (r := r) input).mem := by
  ext a
  have hzero (k : ℕ) (hk : input.length + 1 ≤ k) : (Data.init (r := r) input).mem k = 0 := by
    simp [Data.init, show k ≠ 0 by omega, List.getD,
      List.getElem?_eq_none (show input.length ≤ k - 1 by omega)]
  by_cases h1 : a < input.length + 1
  · exact embMem_eq_of_lt _ _ _ _ _ h1
  · rw [hzero a (by omega)]
    by_cases h2 : a < input.length + 1 + r
    · rw [embMem, memInsert_tab _ _ (by omega) h2]
      simp [slotMem, Data.init]
    · simp only [embMem, memInsert, h1, h2, ↓reduceIte, hzero (a - r) (by omega)]

theorem emb_bounded {r w' base off slots door : ℕ} {x : Data r}
    (hbase : Fits w' base) (hdoor : Fits w' door) (hx : x.Bounded w') :
    (emb base off slots door x).Bounded w' := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · fin_cases i
    · exact fits_zero w'
    · exact fits_zero w'
    · exact hbase
  · simp only [emb, embWith, embMem, memInsert]
    split_ifs with h1 h2
    · exact hx.2 a
    · simp only [slotMem]
      split_ifs with hc
      · exact hx.1 _
      · exact hdoor
    · exact hx.2 (a - slots)

/-- Updating scratch register `r0` inside `embWith`. -/
@[simp] theorem set_embWith_r0 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r0 v = embWith base off slots door v v1 x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

@[simp] private theorem set_embWith_r1 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r1 v = embWith base off slots door v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

/-! ## §3. Three-register micro-operations and structured compiler -/

section Compile

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-- Clear both scratch registers `r0` and `r1` to `0` (`2` instructions). -/
@[expose] def clearScratch : Code B 3 :=
  .seq (.op (.const r0 0)) (.op (.const r1 0))

/-- Load virtual register `j` into physical scratch register `dst` (`3` instructions). -/
@[expose] def loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) : Code B 3 :=
  .seq (.op (.const dst (off + j.val)))
    (.seq (.op (addOp φ dst dst rBase)) (.op (.load dst dst)))

/-- Store physical register `val` into virtual register `j`, using `tmp` for address arithmetic
(`3` instructions). -/
@[expose] def storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) : Code B 3 :=
  .seq (.op (.const tmp (off + j.val)))
    (.seq (.op (addOp φ tmp tmp rBase)) (.op (.store tmp val)))

/-- Shift the virtual address in `r0` by `slots` when `rBase ≤ r0`, using `r1` as scratch
(`1` instruction if below `rBase`, `4` otherwise; static size `4`). -/
@[expose] def translateAddr (slots : ℕ) : Code B 3 :=
  .branch (.lt r0 rBase) .skip
    (.seq (.op (.const r1 slots)) (.op (addOp φ r0 r0 r1)))

/-- Extract the two source registers compared by a condition. -/
@[expose] def condRegs : Cond r → Fin r × Fin r
  | .eq i j | .lt i j => (i, j)

/-- Corresponding comparison on scratch registers `r0` and `r1`. -/
@[expose] def condOp : Cond r → Cond 3
  | .eq _ _ => .eq r0 r1
  | .lt _ _ => .lt r0 r1

/-- Load the two operands of condition `t` into `r0` and `r1` (`6` instructions). -/
@[expose] def loadCond (off : ℕ) (t : Cond r) : Code B 3 :=
  .seq (loadReg φ off (condRegs t).1 r0) (loadReg φ off (condRegs t).2 r1)

/-- Canonical `3`-register embedding with `r0` and `r1` loaded with the operands of `t`. -/
@[expose] def embCond (base off slots door : ℕ) (t : Cond r) (x : Data r) : Data 3 :=
  embWith base off slots door (x.regs (condRegs t).1) (x.regs (condRegs t).2) x

/-- Guard predicate `condOp t` on `embCond` agrees with `t.Holds`. -/
theorem condOp_holds (base off slots door : ℕ) (t : Cond r) (x : Data r) :
    (condOp t).Holds (embCond base off slots door t x) ↔ t.Holds x := by
  cases t <;> rfl

/-- Load up to two ALU source registers into physical scratch registers `r0` and `r1`. -/
@[expose] def loadAluArgs (off : ℕ) : (k : ℕ) → (Fin k → Fin r) → Code B 3
  | 0, _ => .skip
  | 1, args => loadReg φ off (args 0) r0
  | 2, args => .seq (loadReg φ off (args 0) r0) (loadReg φ off (args 1) r1)
  | _ + 3, _ => .skip

/-- Compile an ALU instruction of arity at most `2` into `Code B 3`. When `subWidth` is `true`
and `B.ReadsWidth f`, subtract `1` from the result to emulate width `w` at width `w + 1`. -/
@[expose] def compileAlu (subWidth : Bool) (off : ℕ) (f : B.Op) (d : Fin r)
    (args : Fin (B.Arity f) → Fin r) : Code B 3 :=
  let evalOp : Code B 3 := .op (.alu f r0 fun i => if i.val = 0 then r0 else r1)
  let adj : Code B 3 :=
    if subWidth && decide (B.ReadsWidth f) then
      .seq evalOp (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
    else evalOp
  .seq (loadAluArgs φ off (B.Arity f) args)
    (.seq adj (.seq (storeReg φ off d r0 r1) clearScratch))

/-- Compile a single deterministic Word-RAM operation into `Code B 3`. -/
@[expose] def compileOp (subWidth : Bool) (off slots : ℕ) : Op B r → Code B 3
  | .const d v => .seq (.op (.const r0 v)) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .copy d s => .seq (loadReg φ off s r0) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .alu f d args => compileAlu φ subWidth off f d args
  | .load d a =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (.op (.load r0 r0)) (.seq (storeReg φ off d r0 r1) clearScratch)))
  | .store a s =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (loadReg φ off s r1) (.seq (.op (.store r0 r1)) clearScratch)))

/-- Compile a single `rand dst src` instruction into `Code B 3` (`9` instructions, `1` draw). -/
@[expose] def compileRand (off : ℕ) (dst src : Fin r) : Code B 3 :=
  .seq (loadReg φ off src r0)
    (.seq (.rand r0 r0) (.seq (storeReg φ off dst r0 r1) clearScratch))

/-- Compiled inner loop body: clear scratch, run the compiled body, and reload guard `t`. -/
abbrev compiledLoopBody (off : ℕ) (t : Cond r) (body' : Code B 3) : Code B 3 :=
  .seq clearScratch (.seq body' (loadCond φ off t))

/-- Compile structured `Code B r` into `Code B 3` storing virtual registers in `[base + off,
base + off + r)` and shifting addresses `a ≥ base` by `slots`. -/
@[expose] def compileCode (subWidth : Bool) (off slots : ℕ) : Code B r → Code B 3
  | .skip => .skip
  | .op o => compileOp φ subWidth off slots o
  | .rand dst src => compileRand φ off dst src
  | .seq c₁ c₂ => .seq (compileCode subWidth off slots c₁) (compileCode subWidth off slots c₂)
  | .branch t pos neg =>
    .seq (loadCond φ off t)
      (.branch (condOp t)
        (.seq clearScratch (compileCode subWidth off slots pos))
        (.seq clearScratch (compileCode subWidth off slots neg)))
  | .loop t body =>
    .seq (loadCond φ off t)
      (.seq (.loop (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)
  | .loopUntil t body =>
    .seq (loadCond φ off t)
      (.seq (.loopUntil (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)

/-- Standalone prologue caching `mem[0] + 1 = input.length + 1` in `rBase` and clearing `r0`, `r1`
(`6` instructions). -/
@[expose] def initBase : Code B 3 :=
  .seq (.op (.const r0 0))
    (.seq (.op (.load rBase r0))
      (.seq (.op (.const r1 1))
        (.seq (.op (addOp φ rBase rBase r1)) clearScratch)))

/-- Standalone `3`-register program compiled from structured `c : Code B r` returning `out`. -/
@[expose] def reduceCode (subWidth : Bool) (c : Code B r) (out : Fin r) : Program B 3 :=
  Code.program (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0))) r0

/-! ### Static size, width-read, and randomness-freeness properties -/

@[simp] private theorem size_clearScratch : (clearScratch (B := B)).size = 2 := rfl
/-- Static size of `loadReg` (`3` instructions). -/
@[simp] theorem size_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    (loadReg φ off j dst).size = 3 := rfl
@[simp] private theorem size_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    (storeReg φ off j val tmp).size = 3 := rfl
@[simp] private theorem size_translateAddr (slots : ℕ) : (translateAddr φ slots).size = 4 := rfl
@[simp] private theorem size_loadCond (off : ℕ) (t : Cond r) : (loadCond φ off t).size = 6 := rfl
@[simp] private theorem size_initBase : (initBase φ).size = initBaseSteps := rfl

private theorem size_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, Code.size, Cslib.Program.Code.size]

private theorem size_compileOp (subWidth : Bool) (off slots : ℕ) (o : Op B r) :
    (compileOp φ subWidth off slots o).size ≤ dilation := by
  cases o with
  | alu f d args =>
    have hc := size_loadAluArgs φ off (B.Arity f) args
    unfold compileOp compileAlu
    dsimp only
    split_ifs <;>
      simp only [Code.size, Cslib.Program.Code.size, size_storeReg, size_clearScratch,
        dilation] at hc ⊢ <;>
      omega
  | const | copy | load | store => simp [compileOp, dilation, Code.size, Cslib.Program.Code.size]

theorem compileCode_size_le (subWidth : Bool) (off slots : ℕ) (c : Code B r) :
    (compileCode φ subWidth off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode, Code.size, Cslib.Program.Code.size]
  | op o => simpa [compileCode, Code.size, Cslib.Program.Code.size] using
      size_compileOp φ subWidth off slots o
  | rand => simp [compileCode, compileRand, dilation, Code.size, Cslib.Program.Code.size]
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, dilation] at *
    omega
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega

private theorem not_readsWidth_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    ¬(loadReg φ off j dst).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    ¬(storeReg φ off j val tmp).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), ¬(loadAluArgs φ off k args).ReadsWidth
  | 0, _ | _ + 3, _ => id
  | 1, _ => not_readsWidth_loadReg φ _ _ _
  | 2, _ => fun h => h.elim (not_readsWidth_loadReg φ _ _ _) (not_readsWidth_loadReg φ _ _ _)

private theorem not_readsWidth_compileOp {subWidth : Bool} (off slots : ℕ) {o : Op B r}
    (ho : ¬o.ReadsWidth) : ¬(compileOp φ subWidth off slots o).ReadsWidth := by
  cases o with
  | const => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_storeReg φ _ _ _ _ h
  | copy => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | load =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | store =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | alu f _ _ =>
    have hf : (subWidth && decide (B.ReadsWidth f)) = false := by
      simp [show ¬B.ReadsWidth f from ho]
    simp only [compileOp, compileAlu, clearScratch, hf, Bool.false_eq_true, ↓reduceIte,
      Code.ReadsWidth, not_or]
    exact ⟨not_readsWidth_loadAluArgs φ _ _ _, ho, not_readsWidth_storeReg φ _ _ _ _, id, id⟩

/-- `compileCode` introduces no width-reading instructions when `c` reads no width. -/
theorem compileCode_not_readsWidth {subWidth : Bool} (off slots : ℕ) {c : Code B r}
    (hc : ¬c.ReadsWidth) : ¬(compileCode φ subWidth off slots c).ReadsWidth := by
  induction c with
  | skip => exact id
  | op => exact not_readsWidth_compileOp φ off slots hc
  | rand => rintro (h | h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih1 hc.1⟩, ⟨⟨id, id⟩, ih2 hc.2⟩⟩
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih hc, not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩, id, id⟩

private theorem isRandFree_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).IsRandFree
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, loadReg, Code.IsRandFree]

theorem compileCode_isRandFree (subWidth : Bool) (off slots : ℕ) {c : Code B r}
    (hc : c.IsRandFree) : (compileCode φ subWidth off slots c).IsRandFree := by
  induction c with
  | skip => trivial
  | rand => exact hc.elim
  | op o =>
    cases o with
    | const | copy | load | store =>
      simp [compileCode, compileOp, loadReg, storeReg, translateAddr, clearScratch, Code.IsRandFree]
    | alu =>
      unfold compileCode compileOp compileAlu
      dsimp only
      split_ifs <;> simp [isRandFree_loadAluArgs, storeReg, clearScratch, Code.IsRandFree]
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto

/-! ## §4. Micro-operation execution specifications -/

private theorem ebConst {w' L' : ℕ} (d : Fin 3) {v : ℕ} (x : Data 3) (h : Fits w' v) :
    ExecBoundedExact (B := B) w' L' (.op (.const d v)) x (x.set d v) 1 :=
  ExecBoundedExact.op (o := .const d v) trivial (Data.put_of_fits h)

private theorem slotAddr_seq {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) (dst : Fin 3)
    (hd : dst ≠ rBase) (op3 : Op B 3) (t : Data 3)
    (hb3 : op3.BoundedAccess (targetBound base slots L)
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)))
    (he3 : op3.eval w'
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)) = some t) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (.op (.const dst (off + j.val))) (.seq (.op (addOp φ dst dst rBase)) (.op op3)))
      (embWith base off slots door v0 v1 x) t 3 := by
  let s := embWith base off slots door v0 v1 x
  have h1 := ebConst (B := B) (L' := targetBound base slots L) dst s (hlay.slot_off_fits j)
  have hadd : (addOp φ dst dst rBase).eval w' (s.set dst (off + j.val)) =
      some (s.set dst (base + off + j.val)) := by
    have h := eval_addOp φ dst dst rBase (s.set dst (off + j.val)) (by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm]
      rw [Nat.add_comm]
      exact hlay.slot_addr_fits j)
    rw [show (s.set dst (off + j.val)).regs dst + (s.set dst (off + j.val)).regs rBase =
      base + off + j.val by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm,
        show s.regs rBase = base from rfl]
      omega] at h
    simpa only [Data.set, Function.update_idem] using h
  exact h1.seq ((ExecBoundedExact.op (o := addOp φ dst dst rBase) trivial hadd).seq
    (ExecBoundedExact.op hb3 he3))

theorem clearScratch_execBoundedExact {w' L' base off slots door v0 v1 : ℕ} (x : Data r) :
    ExecBoundedExact (B := B) w' L' clearScratch (embWith base off slots door v0 v1 x)
      (emb base off slots door x) 2 := by
  have h1 := ebConst (B := B) (w' := w') (L' := L') r0
    (embWith base off slots door v0 v1 x) (fits_zero w')
  have h2 := ebConst (B := B) (w' := w') (L' := L') r1
    (embWith base off slots door 0 v1 x) (fits_zero w')
  rw [set_embWith_r0] at h1
  rw [set_embWith_r1] at h2
  exact h1.seq h2

theorem loadReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r0)
      (embWith base off slots door v0 v1 x) (embWith base off slots door (x.regs j) v1 x) 3 :=
  slotAddr_seq φ hlay x j r0 (by decide) (.load r0 r0) _
    (by rw [set_embWith_r0]; exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r0, Op.eval_load]
      simp only [embWith, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r0 x))

theorem loadReg_r1_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r1)
      (embWith base off slots door v0 v1 x) (embWith base off slots door v0 (x.regs j) x) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.load r1 r1) _
    (by rw [set_embWith_r1]; exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r1, Op.eval_load]
      simp only [embWith, Matrix.cons_val_one, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r1 x))

theorem storeReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (storeReg φ off j r0 r1)
      (embWith base off slots door v0 v1 x)
      (embWith base off slots door v0 (base + off + j.val) (x.set j v0)) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.store r1 r0) _
    (by rw [set_embWith_r1]; exact slot_lt_targetBound hlay.off_add_le j)
    (by rw [set_embWith_r1]; exact congrArg some (Data.ext rfl
      (embMem_update_slot hlay.off_add_le x j v0)))

/-- Store scratch `r0` into virtual register `d` and clear both scratch registers (`5` steps). -/
theorem storeAndClear_exec {w' base off slots door v v1' L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (d : Fin r) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (storeReg φ off d r0 r1) clearScratch)
      (embWith base off slots door v v1' x) (emb base off slots door (x.set d v)) 5 :=
  (storeReg_r0_execBoundedExact φ hlay x d).seq (clearScratch_execBoundedExact _)

theorem translateAddr_execBoundedExact {w' base off slots door a v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (ha : a < L) :
    ∃ v1' n, n ≤ 4 ∧ ExecBoundedExact w' (targetBound base slots L) (translateAddr φ slots)
      (embWith base off slots door a v1 x)
      (embWith base off slots door (shiftAddr base slots a) v1' x) n := by
  by_cases hlt : a < base
  · refine ⟨v1, 1, by decide, ?_⟩
    rw [shiftAddr_lt hlt]
    exact ExecBoundedExact.branch_pos hlt .skip
  · have hge : base ≤ a := Nat.le_of_not_lt hlt
    refine ⟨slots, 4, le_rfl, ?_⟩
    rw [shiftAddr_ge hge]
    let x1 := embWith base off slots door a slots x
    have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r1 slots))
        (embWith base off slots door a v1 x) x1 1 := by
      simpa only [set_embWith_r1] using ebConst r1 (embWith base off slots door a v1 x)
        hlay.slots_fits
    have hadd : (addOp φ r0 r0 r1).eval w' x1 =
        some (embWith base off slots door (a + slots) slots x) := by
      simpa only [x1, set_embWith_r0, show x1.regs r0 = a from rfl,
        show x1.regs r1 = slots from rfl] using eval_addOp φ r0 r0 r1 x1 (hlay.addr_fits a ha hge)
    exact ExecBoundedExact.branch_neg hlt
      (h1.seq (ExecBoundedExact.op (o := addOp φ r0 r0 r1) trivial hadd))

theorem loadCond_execBoundedExact {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (t : Cond r) (x : Data r) :
    ExecBoundedExact w' (targetBound base slots L) (loadCond φ off t)
      (emb base off slots door x) (embCond base off slots door t x) 6 :=
  (loadReg_r0_execBoundedExact φ hlay x (condRegs t).1).seq
    (loadReg_r1_execBoundedExact φ hlay x (condRegs t).2)

theorem initBase_execBoundedExact {w' L' : ℕ} (input : List ℕ) (r' : ℕ)
    (hfit : Fits w' (input.length + 1)) :
    ExecBoundedExact (B := B) w' (max 1 L') (initBase φ) (.init input)
      (emb (r := r') (input.length + 1) 0 r' 0 (.init input)) initBaseSteps := by
  let x0 : Data 3 := .init input
  have hx1 := ebConst (B := B) (L' := max 1 L') r0 x0 (fits_zero w')
  have hx2 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.load rBase r0)) (x0.set r0 0)
      ((x0.set r0 0).set rBase input.length) 1 :=
    ExecBoundedExact.op (o := .load rBase r0) (by simp [Op.BoundedAccess]) (by simp [x0, Data.init])
  have hx3 := ebConst (B := B) (L' := max 1 L') r1 ((x0.set r0 0).set rBase input.length)
    (hfit.of_le (Nat.succ_le_succ (Nat.zero_le _)))
  rw [show ((x0.set r0 0).set rBase input.length).set r1 1 = ⟨![0, 1, input.length], x0.mem⟩ from
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl] at hx3
  have hadd : (addOp φ rBase rBase r1).eval w' ⟨![0, 1, input.length], x0.mem⟩ =
      some (embWith (r := r') (input.length + 1) 0 r' 0 0 1 (.init input)) := by
    have h := eval_addOp φ rBase rBase r1 ⟨![0, 1, input.length], x0.mem⟩ hfit
    exact h.trans (congrArg some (Data.ext (funext fun i => by fin_cases i <;> rfl)
      (embMem_init input).symm))
  exact hx1.seq (hx2.seq (hx3.seq ((ExecBoundedExact.op (o := addOp φ rBase rBase r1) trivial
    hadd).seq (clearScratch_execBoundedExact (.init input)))))

private theorem loadAluArgs_exec {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) :
    ∀ (k : ℕ), k ≤ 2 → ∀ (as : Fin k → Fin r),
      ∃ n0 u0 u1, n0 ≤ 6 ∧
        ExecBoundedExact w' (targetBound base slots L) (loadAluArgs φ off k as)
          (emb base off slots door x) (embWith base off slots door u0 u1 x) n0 ∧
        ∀ i : Fin k, (if i.val = 0 then u0 else u1) = x.regs (as i)
  | 0, _, _ => ⟨0, 0, 0, by decide, .skip, fun i => nomatch i⟩
  | 1, _, as => ⟨3, x.regs (as 0), 0, by decide,
      loadReg_r0_execBoundedExact φ hlay x (as 0), fun i => by fin_cases i; rfl⟩
  | 2, _, as => ⟨6, x.regs (as 0), x.regs (as 1), le_rfl,
      (loadReg_r0_execBoundedExact φ hlay x (as 0)).seq
        (loadReg_r1_execBoundedExact φ hlay x (as 1)),
      fun i => by fin_cases i <;> rfl⟩

private theorem compileOp_alu_exec (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) {x : Data r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileAlu φ subWidth off f d args)
      (emb base off slots door x) (emb base off slots door (x.set d v)) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let argReg : Fin (B.Arity f) → Fin 3 := fun i => if i.val = 0 then r0 else r1
  obtain ⟨n0, u0, u1, hn0, hl, hu⟩ := loadAluArgs_exec φ hlay x (B.Arity f) (hArity f) args
    (door := door)
  have hcomp : ((embWith base off slots door u0 u1 x).regs ∘ argReg) = x.regs ∘ args := by
    funext i
    have hi := hu i
    dsimp only [argReg, Function.comp_apply]
    split_ifs at hi ⊢ <;> exact hi
  have hstep : ∃ n1 v1', n1 ≤ 3 ∧
      ExecBoundedExact w' L'
        (if subWidth && decide (B.ReadsWidth f) then
          .seq (.op (.alu f r0 argReg)) (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
        else .op (.alu f r0 argReg))
        (embWith base off slots door u0 u1 x) (embWith base off slots door v v1' x) n1 := by
    by_cases hsw : subWidth = true ∧ B.ReadsWidth f
    · rcases hsw with ⟨rfl, hr⟩
      obtain ⟨hv_eq, hf'⟩ := hw rfl f (x.regs ∘ args) v hr hf
      subst v
      have ha : ExecBoundedExact (w + 1) L' (.op (.alu f r0 argReg))
          (embWith base off slots door u0 u1 x) (embWith base off slots door (w + 1) u1 x) 1 :=
        ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
          rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_self _),
            set_embWith_r0])
      have hb := ebConst (B := B) (L' := L') r1 (embWith base off slots door (w + 1) u1 x)
        (fits_one (Nat.succ_ne_zero w))
      rw [set_embWith_r1] at hb
      have hs := eval_subOp φ r0 r0 r1 (embWith base off slots door (w + 1) 1 x)
        (by simp [embWith]) (by simpa [embWith] using hv.mono (Nat.le_succ w))
      rw [set_embWith_r0] at hs
      refine ⟨3, 1, le_rfl, ?_⟩
      simpa [w', targetWidth, hr] using ha.seq (hb.seq (ExecBoundedExact.op
        (o := subOp φ r0 r0 r1) trivial (by
          simpa only [embWith, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
            using hs)))
    · have hflag : (subWidth && decide (B.ReadsWidth f)) = false := by cases subWidth <;> simp_all
      have hf' : B.interp w' f (x.regs ∘ args) = some v := by
        cases subWidth
        · exact hf
        · exact B.interp_mono_of_not_readsWidth f (fun hr => hsw ⟨rfl, hr⟩) (Nat.le_succ w) hf hv
      refine ⟨1, u1, by decide, ?_⟩
      rw [hflag]
      exact ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
        rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_targetWidth hv),
          set_embWith_r0])
  obtain ⟨n1, v1', hn1, he1⟩ := hstep
  exact ⟨n0 + (n1 + 5), by simp only [dilation]; omega,
    hl.seq (he1.seq (storeAndClear_exec φ hlay x d))⟩

theorem compileOp_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileOp φ subWidth off slots o)
      (emb base off slots door x) (emb base off slots door y) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hc := ebConst (B := B) (w' := w') (L' := L') r0 (emb base off slots door x)
      (fits_targetWidth (subWidth := subWidth) hv)
    rw [emb, set_embWith_r0] at hc
    exact ⟨6, by decide, hc.seq (storeAndClear_exec φ hlay x d)⟩
  | copy d s =>
    cases ho
    exact ⟨8, by decide, (loadReg_r0_execBoundedExact φ hlay x s).seq
      (storeAndClear_exec φ hlay x d)⟩
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact compileOp_alu_exec φ hArity hw hlay f d args hf hv
  | load d a =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hld : ExecBoundedExact (B := B) w' L' (.op (.load r0 r0))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) v1' x)
        (embWith base off slots door (x.mem (x.regs a)) v1' x) 1 :=
      ExecBoundedExact.op (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb)
        (by
          rw [Op.eval_load]
          simp only [embWith, embMem_shiftAddr, Matrix.cons_val_zero]
          exact congrArg some (set_embWith_r0 x))
    exact ⟨3 + (nt + (1 + 5)), by simp only [dilation]; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq (ht.seq (hld.seq
        (storeAndClear_exec φ hlay x d)))⟩
  | store a s =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hst : ExecBoundedExact (B := B) w' L' (.op (.store r0 r1))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s)
          (x.write (x.regs a) (x.regs s))) 1 := by
      simpa [embWith, Data.write, embMem_update_shiftAddr] using
        ExecBoundedExact.op (B := B) (w := w') (L := L') (o := .store r0 r1)
          (x := embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
          (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb) rfl
    exact ⟨3 + (nt + (3 + (1 + 2))), by simp only [dilation] at hnt ⊢; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq
        (ht.seq ((loadReg_r1_execBoundedExact φ hlay x s).seq
          (hst.seq (clearScratch_execBoundedExact _))))⟩

/-! ## §5. Structured deterministic execution lifting -/

/-- Lift a bounded exact structured execution to `Code B 3` with step dilation at most `14` and
explicit target address bound `targetBound base slots L`. -/
theorem compileCode_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ∃ n' ≤ dilation * n, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) n' := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let lb (t : Cond r) (b : Code B r) :=
    compiledLoopBody φ off t (compileCode φ subWidth off slots b)
  let mkNonLoop {c : Code B r} {x y : Data r} {n : ℕ}
      (h1 : ∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n')
      (hnl : ∀ t b, c ≠ .loop t b) (hnu : ∀ t b, c ≠ .loopUntil t b) :
      (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n') ∧
      (∀ t b, c = .loop t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
      (∀ t b, c = .loopUntil t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') :=
    ⟨h1, fun t b hc => absurd hc (hnl t b), fun t b hc => absurd hc (hnu t b)⟩
  let wrapL {t : Cond r} {lc : Code B 3} {x y : Data r} {n m' : ℕ}
      (hm : m' + 8 ≤ dilation * n)
      (he : ExecBoundedExact w' L' lc
        (embCond base off slots door t x) (embCond base off slots door t y) m') :
      ∃ n' ≤ dilation * n, ExecBoundedExact w' L' (.seq (loadCond φ off t) (.seq lc clearScratch))
        (emb base off slots door x) (emb base off slots door y) n' :=
    ⟨6 + (m' + 2), by omega,
      (loadCond_execBoundedExact φ hlay t x).seq (he.seq (clearScratch_execBoundedExact y))⟩
  let wrapBody {t : Cond r} {b : Code B r} {x y : Data r} {nb : ℕ}
      (hb : ExecBoundedExact w' L' (compileCode φ subWidth off slots b)
        (emb base off slots door x) (emb base off slots door y) nb) :
      ExecBoundedExact w' L' (lb t b)
        (embCond base off slots door t x) (embCond base off slots door t y) (2 + (nb + 6)) :=
    (clearScratch_execBoundedExact x).seq (hb.seq (loadCond_execBoundedExact φ hlay t y))
  suffices H : ∀ {c : Code B r} {x y : Data r} {n : ℕ}, ExecBoundedExact w L c x y n →
      (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n') ∧
      (∀ t b, c = .loop t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
      (∀ t b, c = .loopUntil t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') from (H h).1
  intro c x y n h
  induction h with
  | skip => exact mkNonLoop ⟨0, le_rfl, .skip⟩ (by simp) (by simp)
  | op hb ho =>
    obtain ⟨n', hn', he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb ho
    exact mkNonLoop ⟨n', by simpa using hn', he⟩ (by simp) (by simp)
  | seq _ _ ih1 ih2 =>
    obtain ⟨n1, hn1, h1⟩ := ih1.1
    obtain ⟨n2, hn2, h2⟩ := ih2.1
    exact mkNonLoop ⟨n1 + n2, by simp only [dilation] at *; omega, h1.seq h2⟩ (by simp) (by simp)
  | @branch_pos t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    exact mkNonLoop ⟨6 + (2 + n' + 1), by simp only [dilation] at *; omega,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_pos ((condOp_holds base off slots door t a).mpr ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
  | @branch_neg t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    exact mkNonLoop ⟨6 + (2 + n' + 2), by simp only [dilation] at *; omega,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
  | @loop_exit t b a ht =>
    have hi : ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
        (embCond base off slots door t a) (embCond base off slots door t a) 2 :=
      .loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    exact ⟨wrapL (by decide) hi, fun _ _ hc => by cases hc; exact ⟨2, by decide, hi⟩, by simp⟩
  | @loop_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.1 t b rfl
    have hi := ExecBoundedExact.loop_iter ((condOp_holds base off slots door t a).mpr ht)
      (wrapBody hb) hl
    have hm : 2 + (nb + 6) + ml + 2 + 8 ≤ dilation * (n + m + 2) := by
      simp only [dilation] at *
      omega
    exact ⟨wrapL hm hi, fun _ _ hc => by cases hc; exact ⟨_, hm, hi⟩, by simp⟩
  | @loopUntil_exit t b a ht =>
    have hi : ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
        (embCond base off slots door t a) (embCond base off slots door t a) 1 :=
      .loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    exact ⟨wrapL (by decide) hi, by simp, fun _ _ hc => by cases hc; exact ⟨1, by decide, hi⟩⟩
  | @loopUntil_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.2 t b rfl
    have hi := ExecBoundedExact.loopUntil_iter (mt (condOp_holds base off slots door t a).mp ht)
      (wrapBody hb) hl
    have hm : 2 + (nb + 6) + ml + 2 + 8 ≤ dilation * (n + m + 2) := by
      simp only [dilation] at *
      omega
    exact ⟨wrapL hm hi, by simp, fun _ _ hc => by cases hc; exact ⟨_, hm, hi⟩⟩

/-- Lift a bounded structured execution within budget `T` to `Code B 3` within `14 * T` and target
address frontier `targetBound base slots L`. -/
theorem compileCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L T : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} (h : ExecBounded w L c x y T) :
    ExecBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨n', hn', he'⟩ := compileCode_execBoundedExact φ hArity hw hlay he
  exact ⟨n', hn'.trans (Nat.mul_le_mul_left _ hn), he'⟩

/-- Unconditional deterministic structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w` (requiring no address bound on the source run). -/
theorem compileCode_execWithin_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door T : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x y : Data r} (hx : x.Bounded w) (h : ExecWithin w c x y T) :
    ExecWithin (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  exact (compileCode_execBounded φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots)
    ⟨n, hn, ExecBoundedExact.of_exec_bounded hx he⟩).toExecWithin

/-! ### Standalone structured execution theorems -/

/-- End-to-end target-frontier-bounded structured execution of the body wrapped by `reduceCode`
(startup `initBase`, compiled `c`, and output reload into `r0`). All accesses stay strictly below
`targetBound (input.length + 1) r L` (which equals `L + r` when `input.length + 1 ≤ L`). -/
theorem reduceCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ExecBounded (targetWidth subWidth w) (targetBound (input.length + 1) r L)
      (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0)))
      (.init input) (embWith (input.length + 1) 0 r 0 (y.regs out) 0 y)
      (dilation * n + initBaseSteps + 3) := by
  let L' := targetBound (input.length + 1) r L
  have hmax : max 1 L' = L' := max_eq_right (by dsimp only [L', targetBound]; omega)
  have hinit := hmax ▸ initBase_execBoundedExact φ input r (L' := L')
    (hlay.base_add_fits.of_le (Nat.le_add_right _ _))
  obtain ⟨n', hn', hbody⟩ := compileCode_execBoundedExact φ hArity hw hlay (door := 0) h
  have hout := loadReg_r0_execBoundedExact φ hlay y out (door := 0) (v0 := 0) (v1 := 0)
  exact ⟨initBaseSteps + (n' + 3), by omega, hinit.seq (hbody.seq hout)⟩

/-- Run compiled `reduceCode` from `State.init input` on an `L`-bounded source execution (see
`reduceCode_execBounded` for the accompanying `targetBound (input.length + 1) r L` access bound).
-/
theorem reduceCode_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (targetWidth subWidth w) (reduceCode φ subWidth c out)
        (.init input) (y.regs out) n' := by
  obtain ⟨n', hn', he⟩ := reduceCode_execBounded φ hArity hw hlay out h
  exact ⟨n' + 1, by omega, he.toExec.executes r0⟩

/-- No-headroom standalone corollary for structured code under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`) and `2 * r < 2 ^ w` (`2 ≤ w` follows from `out : Fin r` and `hrw`; certifies
source headroom, time, and output; pair `FitsLayout.of_bitSpace` with `reduceCode_execBounded` for
target frontier `S + r`). -/
theorem reduceCode_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hrw : 2 * r < 2 ^ w)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w S c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes w (reduceCode φ false c out) (.init input) (y.regs out) n' := by
  have hw2 : 2 ≤ w := by
    have := out.isLt
    match w, hrw with
    | 0, _ | 1, _ | _ + 2, _ => omega
  exact reduceCode_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) out h

/-- No-headroom standalone corollary for structured code at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w`. -/
theorem reduceCode_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {c : Code B r} {y : Data r} (out : Fin r)
    (h : Exec w c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (w + 1) (reduceCode φ true c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) out
    (ExecBoundedExact.of_exec_bounded (Data.Bounded.init hfit) h)

/-! ## §6. Direct per-instruction flat `Program` compiler -/

private def instrLen (subWidth : Bool) (off slots : ℕ) : Instr B r → ℕ
  | .op o => (compileOp φ subWidth off slots o).size
  | .jump _ => 1
  | .branch _ _ => 13
  | .halt _ => 4
  | .rand _ _ => 9

/-- Starting target program counter for source instruction index `k` (shifted by `basePC`). -/
def programOffset (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) (k : ℕ) : ℕ :=
  basePC + ((p.take k).map (instrLen φ subWidth off slots)).sum

/-- Source instruction `0` starts at `basePC`. -/
@[simp] theorem programOffset_zero (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) :
    programOffset φ subWidth off slots basePC p 0 = basePC := by
  simp [programOffset]

private def emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ) :
    Instr B r → Program B 3
  | .op o => (compileOp φ subWidth off slots o).assemble pc
  | .jump t => [.jump (offs t)]
  | .branch t target =>
    (loadCond φ off t).assemble pc ++
      ([.branch (condOp t) (pc + 10)] ++
        ((clearScratch.assemble (pc + 7) ++ [.jump (pc + 13)]) ++
          (clearScratch.assemble (pc + 10) ++ [.jump (offs target)])))
  | .halt i => (loadReg φ off i r0).assemble pc ++ [.halt r0]
  | .rand dst src => (compileRand φ off dst src).assemble pc

private def compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ) :
    Program B r → Program B 3
  | [] => []
  | instr :: rest =>
    emitInstr φ subWidth off slots (offs k) offs instr ++
      compileProgramAux subWidth off slots offs (k + 1) rest

/-- Compile a flat `Program B r` directly into `Program B 3` assembled starting at `basePC`. -/
def compileProgramAt (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAux φ subWidth off slots (programOffset φ subWidth off slots basePC p) 0 p

/-- Compile a flat `Program B r` starting at instruction `0`. -/
abbrev compileProgram (subWidth : Bool) (off slots : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAt φ subWidth off slots 0 p

/-- Standalone `3`-register flat program wrapping `compileProgramAt` with `initBase`. -/
def reduceProgram (subWidth : Bool) (p : Program B r) : Program B 3 :=
  (initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p

private theorem length_emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ)
    (instr : Instr B r) :
    (emitInstr φ subWidth off slots pc offs instr).length =
      instrLen φ subWidth off slots instr := by
  cases instr <;> simp [emitInstr, instrLen, Code.length_assemble, loadCond, loadReg,
    compileRand, storeReg, clearScratch, Code.size, Cslib.Program.Code.size]

private theorem instrLen_le (subWidth : Bool) (off slots : ℕ) (instr : Instr B r) :
    instrLen φ subWidth off slots instr ≤ dilation := by
  cases instr with
  | op o => exact size_compileOp φ subWidth off slots o
  | jump | branch | halt | rand => simp [instrLen, dilation]

private theorem length_compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ)
    (q : Program B r) :
    (compileProgramAux φ subWidth off slots offs k q).length =
      (q.map (instrLen φ subWidth off slots)).sum := by
  induction q generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [compileProgramAux, length_emitInstr, ih]

theorem compileProgramAt_length_le (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) :
    (compileProgramAt φ subWidth off slots basePC p).length ≤ dilation * p.length := by
  rw [compileProgramAt, length_compileProgramAux]
  induction p with
  | nil => simp
  | cons instr _ ih =>
    have hle := instrLen_le φ subWidth off slots instr
    simp only [List.map_cons, List.sum_cons, List.length_cons, dilation] at *
    omega

theorem reduceProgram_length_le (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).length ≤ dilation * p.length + initBaseSteps := by
  have h1 : ((initBase φ).assemble 0).length = initBaseSteps := by
    rw [Code.length_assemble, size_initBase]
  have h2 := compileProgramAt_length_le φ subWidth 0 r initBaseSteps p
  simp only [reduceProgram, List.length_append, h1]
  omega

private theorem programOffset_succ (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    programOffset φ subWidth off slots basePC p (k + 1) =
      programOffset φ subWidth off slots basePC p k + instrLen φ subWidth off slots instr := by
  simp only [programOffset, List.take_add_one, hk, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]

/-- `reduceProgram` contains its compiled body starting at `initBaseSteps`. -/
theorem reduceProgram_contains (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).Contains initBaseSteps
      (compileProgramAt φ subWidth 0 r initBaseSteps p) := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [Code.length_assemble, size_initBase] using hself.append_right

/-- Startup segment of `reduceProgram` enters `initBaseSteps` with embedded initial state. -/
theorem reduceProgram_init_runs (subWidth : Bool) {w' : ℕ} {input : List ℕ}
    (hfit : Fits w' (input.length + 1)) (p : Program B r) :
    Runs w' (reduceProgram φ subWidth p) (.init input)
      ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ initBaseSteps := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [State.init, size_initBase] using
    (initBase_execBoundedExact φ input r hfit (L' := 0)).toExec.runs hself.append_left

private theorem contains_emitInstr (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    prog.Contains (programOffset φ subWidth off slots basePC p k)
      (emitInstr φ subWidth off slots (programOffset φ subWidth off slots basePC p k)
        (programOffset φ subWidth off slots basePC p) instr) := by
  let offs := programOffset φ subWidth off slots basePC p
  suffices ∀ (i : ℕ) (q : Program B r), p.drop i = q →
      prog.Contains (offs i) (compileProgramAux φ subWidth off slots offs i q) →
      ∀ {j : ℕ}, i ≤ j → p[j]? = some instr →
        prog.Contains (offs j) (emitInstr φ subWidth off slots (offs j) offs instr) from
    this 0 p rfl hprog (Nat.zero_le k) hk
  intro i q hdrop hcont
  induction q generalizing i with
  | nil =>
    intro j hij hj
    have : p.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  | cons hd tl ih =>
    intro j hij hj
    have hlt : i < p.length := Nat.lt_of_not_ge fun hge => by
      rw [List.drop_eq_nil_of_le hge] at hdrop
      cases hdrop
    have hi : p[i]? = some hd := by
      have := congrArg List.head? hdrop
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.head?_cons] at this
      rw [List.getElem?_eq_getElem hlt]
      exact this
    rcases Nat.eq_or_lt_of_le hij with rfl | hltj
    · rw [hi] at hj
      cases hj
      exact hcont.append_left
    · have hright := hcont.append_right
      rw [length_emitInstr, ← programOffset_succ φ subWidth off slots basePC p hi] at hright
      exact ih (i + 1) (by simpa [List.tail_drop] using congrArg List.tail hdrop) hright hltj hj

/-- Slice witness for a compiled `.halt` instruction inside `compileProgramAt`. -/
theorem contains_emitHalt (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {i : Fin r} (hk : p[k]? = some (.halt i)) :
    let pc := programOffset φ subWidth off slots basePC p k
    prog.Contains pc ((loadReg φ off i r0).assemble pc ++ [.halt r0]) :=
  contains_emitInstr φ subWidth off slots basePC p hprog hk

/-- Slice and offset witness for a compiled `.rand` instruction inside `compileProgramAt`. -/
theorem contains_emitRand (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {dst src : Fin r} (hk : p[k]? = some (.rand dst src)) :
    let pc := programOffset φ subWidth off slots basePC p k
    prog.Contains pc ((compileRand φ off dst src).assemble pc) ∧
      programOffset φ subWidth off slots basePC p (k + 1) = pc + 9 :=
  ⟨contains_emitInstr φ subWidth off slots basePC p hprog hk,
    programOffset_succ φ subWidth off slots basePC p hk⟩

/-- Every `op` executed during the first `n` steps of a flat `Program` run accesses addresses
strictly below `L`. -/
@[expose] def RunsAccessBounded (w L : ℕ) (p : Program B r) (s : State r) (n : ℕ) : Prop :=
  ∀ u m o, m < n → Runs w p s u m → p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

/-- Single deterministic flat-program step simulation within `1` to `dilation = 14` steps. -/
theorem next_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hst : Next w p s t)
    (hb : ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ d := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ subWidth off slots basePC p
  rcases hpc : p[s.pc]? with _ | instr
  · simp [Next, step, hpc] at hst
  have hc := contains_emitInstr φ subWidth off slots basePC p hprog hpc
  have hsucc := programOffset_succ φ subWidth off slots basePC p hpc
  cases instr with
  | op o =>
    simp only [Next, step, hpc] at hst
    rcases ho : o.eval w s.data with _ | y
    · simp [ho] at hst
    simp only [ho, Outcome.next.injEq] at hst
    subst hst
    obtain ⟨d, hd, he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) (hb o hpc) ho
    have hrun := he.toExec.runs hc
    have hpos : 0 < (compileOp φ subWidth off slots o).size := by
      cases o with
      | const | copy | load | store => simp [compileOp, Code.size, Cslib.Program.Code.size]
      | alu =>
        unfold compileOp compileAlu
        dsimp only
        split_ifs <;> simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => by
      subst hd0
      have := congrArg State.pc (Relation.RelatesInSteps.zero_iff.mp hrun)
      dsimp only at this
      omega
    exact ⟨d, hd1, hd, by simpa only [offs, hsucc, instrLen] using hrun⟩
  | jump target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    exact ⟨1, le_rfl, by decide, .single (by simp [Next, step, hc.head])⟩
  | branch cond target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    have hlc : Runs w' prog ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩ 6 := by
      simpa only [size_loadCond] using
        (loadCond_execBoundedExact φ hlay cond s.data (door := door)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [Code.length_assemble, size_loadCond] at htail
    have harms := htail.append_right
    simp only [List.length_singleton] at harms
    have hclearJump {pc dst : ℕ}
        (hblk : prog.Contains pc (clearScratch.assemble pc ++ [.jump dst])) :
        Runs w' prog ⟨pc, embCond base off slots door cond s.data⟩
          ⟨dst, emb base off slots door s.data⟩ 3 :=
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := 0) s.data).toExec.runs
        hblk.append_left |>.trans (.single (by
          have hj := hblk.append_right.head
          rw [Code.length_assemble, size_clearScratch] at hj
          simp [Next, step, hj]))
    by_cases hcond : cond.Holds s.data
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 10, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, (condOp_holds _ _ _ _ cond s.data).mpr hcond]
      have hblk : prog.Contains (offs s.pc + 10)
          (clearScratch.assemble (offs s.pc + 10) ++ [.jump (offs target)]) := by
        simpa [offs, Code.length_assemble, size_clearScratch] using harms.append_right
      exact ⟨10, by decide, by decide,
        hlc.trans ((Relation.RelatesInSteps.single s1).trans (hclearJump hblk))⟩
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 7, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, mt (condOp_holds _ _ _ _ cond s.data).mp hcond]
      exact ⟨10, by decide, by decide, by
        rw [hsucc]
        exact hlc.trans ((Relation.RelatesInSteps.single s1).trans
          (hclearJump harms.append_left))⟩
  | halt _ | rand _ _ => simp [Next, step, hpc] at hst

/-- Lift an `L`-bounded flat multi-step run to `compileProgramAt`. -/
theorem compileProgramAt_runs (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hr : Runs w p s t n) (hb : RunsAccessBounded w L p s n) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ n' ≤ dilation * n,
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ n' := by
  induction hr with
  | refl => exact ⟨0, le_rfl, .refl _⟩
  | @tail u _ m hpre hst ih =>
    obtain ⟨n1, hn1, hr1⟩ := ih fun a k o hk ha hop => hb a k o (Nat.lt_succ_of_lt hk) ha hop
    obtain ⟨d, _, hd, hr2⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst
      fun o hop => hb u m o (Nat.lt_succ_self m) hpre hop
    exact ⟨n1 + d, by simp only [dilation] at hn1 hd ⊢; omega, hr1.trans hr2⟩

private theorem step_eq_halt_iff {w v : ℕ} {p : Program B r} {t : State r} :
    step w p t = .halt v ↔ ∃ i, p[t.pc]? = some (.halt i) ∧ t.data.regs i = v := by
  refine ⟨fun hhalt => ?_, fun ⟨i, hpc, hr⟩ => hr ▸ step_halt hpc⟩
  rcases hpc : p[t.pc]? with _ | instr
  · simp [step, hpc] at hhalt
  cases instr with
  | op o =>
    simp only [step, hpc] at hhalt
    cases ho : o.eval w t.data <;> simp [ho] at hhalt
  | jump | branch | rand => simp [step, hpc] at hhalt
  | halt i =>
    simp only [step, hpc, Outcome.halt.injEq] at hhalt
    exact ⟨i, rfl, hhalt⟩

/-- Standalone flat-program reduction from `State.init input` on an `L`-bounded execution
(certifies step bound and output preservation given source-headroom `hlay`). -/
theorem reduceProgram_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L v n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w L p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) v n' := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := he
  simp only [Nat.add_sub_cancel] at hb
  have hprog := reduceProgram_contains φ subWidth p
  have hinit := reduceProgram_init_runs φ subWidth
    (hlay.base_add_fits.of_le (Nat.le_add_right _ _)) p
  obtain ⟨n1, hn1, hbody⟩ := compileProgramAt_runs φ hArity hw hlay (door := 0) hprog hrun hb
  obtain ⟨i, hpc, hreg⟩ := step_eq_halt_iff.mp hhalt
  subst hreg
  have hc := contains_emitInstr φ subWidth 0 r initBaseSteps p hprog hpc
  have hld := (loadReg_r0_execBoundedExact φ hlay t.data i (door := 0) (v0 := 0)
    (v1 := 0)).toExec.runs hc.append_left
  have htail := hc.append_right
  rw [size_loadReg] at hld
  rw [Code.length_assemble, size_loadReg] at htail
  rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
    simp [programOffset]] at hbody
  have hsteps : initBaseSteps + n1 + 3 + 1 ≤ dilation * (m + 1) + initBaseSteps := by
    simp only [dilation, initBaseSteps] at hn1 ⊢
    omega
  refine ⟨initBaseSteps + n1 + 3 + 1, hsteps,
    ⟨_, initBaseSteps + n1 + 3, (hinit.trans hbody).trans hld, ?_, rfl⟩⟩
  simp [step, htail.head, embWith]

/-- No-headroom standalone flat-program corollary under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`) and `2 * r < 2 ^ w` (`2 ≤ w` follows from the halting register index in `he` and
`hrw`; certifies source headroom, time, and output). -/
theorem reduceProgram_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S v n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w S p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes w (reduceProgram φ false p) (.init input) v n' := by
  have hw2 : 2 ≤ w := by
    obtain ⟨t, _, _, hhalt, _⟩ := he
    obtain ⟨i, _, _⟩ := step_eq_halt_iff.mp hhalt
    have := i.isLt
    match w, hrw with
    | 0, _ | 1, _ | _ + 2, _ => omega
  exact reduceProgram_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) he hb

/-- No-headroom standalone flat-program corollary at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w` (certifies time and output). -/
theorem reduceProgram_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w v n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (he : Executes w p (.init input) v n) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (w + 1) (reduceProgram φ true p) (.init input) v n' :=
  reduceProgram_executes φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) he fun _ _ _ _ hru _ =>
      Op.BoundedAccess.of_bounded (Runs.bounded hru (Data.Bounded.init hfit))

end Compile

end Cslib.WordRAM.RegisterReduce
end
