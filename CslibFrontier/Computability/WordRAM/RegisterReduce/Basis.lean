/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand

/-!
# Register-Reduction Basis Witnesses and Three-Register Layout

Defines the arithmetic simulation witnesses (`exactAdditive`, `WidthSuccSpec`) and the `3`-register
memory-parked embedding (`emb`, `embWith`, `decode`, `FitsLayout`, `targetBound`) for deterministic
`r`-to-`3` register reduction in `CslibFrontier.Computability.WordRAM.RegisterReduce`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.exactAdditive`: sub-basis of `Basis.exact` containing addition and
  non-underflowing subtraction, with simulations into `additive`, `arithmetic`, `standard`, and
  `exact`.
* `Cslib.WordRAM.RegisterReduce.WidthSuccSpec`: contract enabling exact emulation of width `w` at
  physical width `w + 1`.
* `Cslib.WordRAM.RegisterReduce.dilation`, `Cslib.WordRAM.RegisterReduce.initBaseSteps`: uniform
  dilation factor (`14`) and startup length (`6`).
* `Cslib.WordRAM.RegisterReduce.emb`, `Cslib.WordRAM.RegisterReduce.decode`: injective `3`-register
  memory-parked embedding and its left inverse.
* `Cslib.WordRAM.RegisterReduce.FitsLayout`: word-fit and headroom conditions for `[base, base +
  slots)` and shifted addresses below `L`, with `FitsLayout.of_bitSpace` and
  `FitsLayout.of_succWidth`.
-/

public section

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
  have hbase_fit : Fits (w + 1) (base + slots) := by
    rw [fits_iff, hpow]
    omega
  exact of_bound hoff hbase_fit (by omega)

theorem slot_off_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (off + j.val) :=
  h.base_add_fits.of_le <| by
    have := h.off_add_le
    omega

theorem slot_addr_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (base + (off + j.val)) :=
  h.base_add_fits.of_le <| by
    have := h.off_add_le
    omega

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
  refine congrArg x.regs (Fin.ext ?_)
  dsimp only
  omega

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

/-- Updating scratch register `r1` inside `embWith`. -/
@[simp] theorem set_embWith_r1 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r1 v = embWith base off slots door v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

end Cslib.WordRAM.RegisterReduce
