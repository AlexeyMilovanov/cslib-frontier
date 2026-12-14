/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StateTransition
public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
import CslibFrontier.Computability.WordRAM.AddressSpace.Expand
import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.BoundedExecReplay
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Prefix-relocated Four-Russians lowering on three-address-space word RAMs

Lowers structured `MixedOpFamily` programs over `ThreeAddressSpaceSig (.readWrite rm)` to
`Basis.standard` by placing a `hdrW qTab = 4 * qTab + 2`-word header and a precomputed word-aligned
`TableBank` in the prefix `[0, len)` of `.state`, shifting logical `.state` cells upward by `len`.
Cell `0` stores `len` and cells `1 .. 4 * qTab + 1` store `bank.env`.

Every auxiliary register stays `0` at every source-instruction boundary. `compileMixedCodeReloc`
loads `len` or `bank.env` lazily from the `.state` header on each relocated `.state` access or
extended ALU operation and clears the touched auxiliary registers before returning. Consequently
`relocEmb` maps `Data.init s` directly to `Data.init (relocStore ... s)` with no per-call prologue
and strictly multiplicative step dilation `relocStepFactor qTab nScr K₀`. An optional trailing
`inPad` suffix on read-only `.input` is hidden from `Op.addressSpaceLen` when `inPadLen > 0`, while
`inPadLen = 0` passes `.input` length queries through unchanged.

For initialization, `loadInitParamsCode` reads a trailing `[Lc, Lf, w]` triple from `.input` into
`subLcReg`, `subLfReg`, and `subWReg` without reading the CPU word width, and `wrapInitPrefixBody`
builds the table bank and header for both `ResizeMode.full` (growing zeroed space and shrinking
away evaluation scratch) and `ResizeMode.fixed` (building inside a pre-allocated zeroed prefix of
length `hdrW qTab + B.extraWords Lc Lf`), then clears all auxiliary registers back to `0`.

This module is original library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.hdrW`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.prefixLen`: header word count and total
  `.state` prefix length for each `ResizeMode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.TabPrefixRep`: invariant asserting that
  `[0, len)` holds a valid header and an admissible, represented, `w`-fitting `TableBank`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.relocStore`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.relocEmb`: relocated three-port store and
  zero-auxiliary-register machine-data embedding.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.capMixedCode`: tags uncapped
  `MixedOpFamily` structured address-space code with runtime caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.relocStepFactor`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeReloc`: per-step dilation
  factor and lazy prefix-relocated compiler into `Basis.standard`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode`: 8-step code loading
  `[Lc, Lf, w]` from the end of `.input`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.initPrefixTime`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitPrefixBody`: step bound and
  `ResizeMode`-parametric table-building initialization prefix.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.TabPrefixRep.prependBank`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.relocEmb_init`: prefix-invariant
  preservation under `Cslib.WordRAM.AddressSpace.prependBank` and zero-register initialization.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeReloc_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitPrefixBody_not_readsWidth`:
  CPU word-width independence of the compiler and initialization prefixes.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeReloc_execPeak`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeReloc_execDist`:
  deterministic demonic and distributional lowering of capped `MixedOpFamily` code with `.state`
  cell width at least `w` and arbitrary `.input`/`.output` cell widths.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode_execPeak`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitPrefixBody_execPeak`:
  `CodeExecPeak` certificates for parameter loading and table-bank initialization (for any `.state`
  cell width `stateWidth ≥ w`).
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.WordRAM (Basis BinOp Fits fits_zero Cond ResizeMode AddressSpaceSig AddressSpaceStore
  clear)
open Cslib.WordRAM.FourRussians (BankSpec MixedOpFamily TableBank StorageBackend LookupEmitter
  embedData_set prefixIndex prefixIndex_lt extendBitOps tableLayoutWords clearRangeCode
  clearRangeCode_not_readsWidth clearRangeCode_isRegOnly clearRangeCode_execBounded buildBankCode
  buildBankCode_not_readsWidth bank_rep_preserves_outside)
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace
open scoped ENNReal

private abbrev Port := ThreeAddressSpacePort
private abbrev Sig (rm : ResizeMode) := ThreeAddressSpaceSig (.readWrite rm)
private abbrev pState : Port := ThreeAddressSpacePort.state
private abbrev pIn : Port := ThreeAddressSpacePort.input
private abbrev pOut : Port := ThreeAddressSpacePort.output

private abbrev ExecSame {rm : ResizeMode} {N : ℕ} (w : ℕ) (c : Code (Sig rm) .standard N)
    (x y : Data Port N) (T : ℕ) : Prop :=
  CodeExecPeak w c x (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) T

private abbrev EmitOp (F : MixedOpFamily) (qTab nScr : ℕ) : Type :=
  ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
    Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r'

/-! ## Prefix layout, relocation, and header invariant -/

/-- Number of header words stored at the start of `.state`: cell `0` holds the total prefix length
and cells `1 .. 4 * qTab + 1` hold the flattened `TableBank.env`. -/
@[expose] def hdrW (qTab : ℕ) : ℕ := 4 * qTab + 2

/-- Total `.state` prefix length reserved by `wrapInitPrefixBody` in resize mode `rm`. In `.full`
mode evaluation scratch is shrunk away after construction. In `.fixed` mode it remains inside the
prefix so logical `.state` length stays unchanged. -/
@[expose] def prefixLen (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) : ℕ :=
  match rm with
  | .full => hdrW qTab + B.tableWords Lc Lf
  | .fixed => hdrW qTab + B.extraWords Lc Lf

/-- Representation invariant for a `len`-word `.state` prefix holding `len` at cell `0`, `bank.env`
at cells `1 .. 4 * qTab + 1`, and an admissible word-aligned lookup-table bank `bank` below `len`.
-/
structure TabPrefixRep {qTab : ℕ} (w len : ℕ)
    (bank : TableBank StorageBackend.wordAligned qTab) (tabMem : ℕ → ℕ) : Prop where
  /-- The prefix holds the full `hdrW qTab`-word header. -/
  hdr_le : hdrW qTab ≤ len
  /-- All sub-table regions end at or below `len`. -/
  tableEnd_le : bank.tableEnd ≤ len
  /-- The bank is structurally admissible at CPU word width `w`. -/
  bank_ok : bank.Ok w
  /-- Cell `0` stores the prefix length `len`. -/
  mem_len : tabMem 0 = len
  /-- Cells `1 .. 4 * qTab + 1` store `bank.env`. -/
  mem_env : ∀ u : Fin (4 * qTab + 1), tabMem (1 + u.val) = bank.env u
  /-- Every sub-table entry of `bank` is represented in `tabMem`. -/
  bank_rep : bank.Rep tabMem
  /-- Every word in `[0, len)` fits in `w` bits. -/
  mem_fits : ∀ a < len, Fits w (tabMem a)

private theorem TabPrefixRep.zero_lt_len {qTab w len : ℕ}
    {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ}
    (h : TabPrefixRep w len bank tabMem) : 0 < len :=
  lt_of_lt_of_le (Nat.succ_pos _) h.hdr_le

/-- Prepending a valid table prefix ahead of any logical bank `b` preserves `TabPrefixRep`. -/
theorem TabPrefixRep.prependBank {qTab w len : ℕ}
    {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ}
    (h : TabPrefixRep w len bank tabMem) (b : WordRAM.AddressSpace) :
    TabPrefixRep w len bank (prependBank (fun j : Fin len => tabMem j.val) b).mem := by
  have htab : ∀ a < len,
      (WordRAM.AddressSpace.prependBank (fun j : Fin len => tabMem j.val) b).mem a = tabMem a :=
    fun a ha => prependMem_lt (fun j : Fin len => tabMem j.val) b.mem ⟨a, ha⟩
  have hhdr : 4 * qTab + 2 ≤ len := h.hdr_le
  refine ⟨h.hdr_le, h.tableEnd_le, h.bank_ok, (htab 0 h.zero_lt_len).trans h.mem_len,
    fun u => (htab (1 + u.val) (by omega)).trans (h.mem_env u),
    fun i k x hk => ?_, fun a ha => htab a ha ▸ h.mem_fits a ha⟩
  obtain ⟨_, ⟨_, _, hfr⟩, hnum, _⟩ := h.bank_ok.2 i
  rw [StorageBackend.wordAligned_words, hnum] at hfr
  have hp := prefixIndex_lt hk x.isLt
  have ha : (bank.layouts i).base + prefixIndex k x.val < len :=
    lt_of_lt_of_le (by omega) h.tableEnd_le
  rw [StorageBackend.wordAligned_read, htab _ ha]
  simpa only [StorageBackend.wordAligned_read] using h.bank_rep i k x hk

/-- Relocate a three-port store by prepending `(len, tabMem)` to `.state`, appending `inPad` to
`.input`, and leaving `.output` untouched. -/
@[expose] def relocStore (len : ℕ) (tabMem : ℕ → ℕ) (inPad : List ℕ)
    (s : AddressSpaceStore ThreeAddressSpacePort) : AddressSpaceStore ThreeAddressSpacePort :=
  threeAddressSpaceStore (prependBank (fun j : Fin len => tabMem j.val) (s .state))
    (appendWords (s .input) inPad) (s .output)

/-- Embed logical machine data into `r_ds + subAuxCount qTab mScr` registers with all auxiliary
registers cleared to `0` and ports mapped by `relocStore`. -/
@[expose] def relocEmb {r_ds : ℕ} (qTab mScr len : ℕ) (tabMem : ℕ → ℕ) (inPad : List ℕ)
    (x : Data ThreeAddressSpacePort r_ds) :
    Data ThreeAddressSpacePort (r_ds + subAuxCount qTab mScr) :=
  ⟨Fin.append x.regs (fun _ => 0), relocStore len tabMem inPad x.addressSpaces⟩

/-- `relocEmb` sends zero-initialized machine data directly to `Data.init` on `relocStore`. -/
theorem relocEmb_init {r_ds : ℕ} (qTab mScr len : ℕ) (tabMem : ℕ → ℕ) (inPad : List ℕ)
    (s : AddressSpaceStore ThreeAddressSpacePort) :
    relocEmb qTab mScr len tabMem inPad (Data.init (r := r_ds) s) =
      Data.init (relocStore len tabMem inPad s) :=
  Data.ext (funext fun i => Fin.addCases (fun _ => by simp [relocEmb, Data.init])
    (fun _ => by simp [relocEmb, Data.init]) i) rfl

section RelocEmbSimp

variable {r_ds qTab mScr len : ℕ} {tabMem : ℕ → ℕ} {inPad : List ℕ}

@[local simp] private theorem relocEmb_regs_left (x : Data Port r_ds) (i : Fin r_ds) :
    (relocEmb qTab mScr len tabMem inPad x).regs (Fin.castAdd _ i) = x.regs i :=
  Fin.append_left x.regs (fun _ => 0) i

@[local simp] private theorem relocEmb_state (x : Data Port r_ds) :
    (relocEmb qTab mScr len tabMem inPad x).addressSpaces pState =
      prependBank (fun j : Fin len => tabMem j.val) (x.addressSpaces pState) := rfl

@[local simp] private theorem relocEmb_input (x : Data Port r_ds) :
    (relocEmb qTab mScr len tabMem inPad x).addressSpaces pIn =
      appendWords (x.addressSpaces pIn) inPad := rfl

@[local simp] private theorem relocEmb_output (x : Data Port r_ds) :
    (relocEmb qTab mScr len tabMem inPad x).addressSpaces pOut = x.addressSpaces pOut := rfl

private theorem relocEmb_set (x : Data Port r_ds) (i : Fin r_ds) (v : ℕ) :
    relocEmb qTab mScr len tabMem inPad (x.set i v) =
      (relocEmb qTab mScr len tabMem inPad x).set (Fin.castAdd _ i) v :=
  Data.ext (congrArg WordRAM.Data.regs
    (embedData_set (fun _ : Fin (subAuxCount qTab mScr) => 0) ⟨x.regs, fun _ => 0⟩ i v)) rfl

private theorem relocEmb_regs_aux (x : Data Port r_ds)
    {reg : Fin (r_ds + subAuxCount qTab mScr)} (h : r_ds ≤ reg.val) :
    (relocEmb qTab mScr len tabMem inPad x).regs reg = 0 := by
  have heq : reg = Fin.natAdd r_ds ⟨reg.val - r_ds, by omega⟩ :=
    Fin.ext (by simp [Nat.add_sub_cancel' h])
  rw [heq]
  exact Fin.append_right x.regs (fun _ => 0) _

private theorem relocEmb_setState (x : Data Port r_ds) (b : WordRAM.AddressSpace) :
    (relocEmb qTab mScr len tabMem inPad x).setAddressSpace pState
        (prependBank (fun j : Fin len => tabMem j.val) b) =
      relocEmb qTab mScr len tabMem inPad (x.setAddressSpace pState b) :=
  Data.ext rfl (funext fun p => by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [Data.setAddressSpace])

private theorem relocEmb_setOutput (x : Data Port r_ds) (b : WordRAM.AddressSpace) :
    (relocEmb qTab mScr len tabMem inPad x).setAddressSpace pOut b =
      relocEmb qTab mScr len tabMem inPad (x.setAddressSpace pOut b) :=
  Data.ext rfl (funext fun p => by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [Data.setAddressSpace])

private theorem relocEmb_frontier (x : Data Port r_ds) (p : Port) :
    ((relocEmb qTab mScr len tabMem inPad x).addressSpaces p).frontier =
      (x.addressSpaces p).frontier + threeAddressSpacePeak len inPad.length 0 p := by
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

private theorem relocEmb_injOn {inp : WordRAM.AddressSpace} :
    Set.InjOn (relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad)
      {z : Data Port r_ds | z.addressSpaces pIn = inp} := by
  intro x hx y hy hxy
  have hregs : x.regs = y.regs := funext fun i => by
    simpa using congrFun (congrArg Data.regs hxy) (Fin.castAdd (subAuxCount qTab mScr) i)
  have hst := congrArg Data.addressSpaces hxy
  refine Data.ext hregs (funext fun p => ?_)
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · simpa using congrArg (dropBank len) (congrFun hst pState)
  · exact hx.trans hy.symm
  · exact congrFun hst pOut

end RelocEmbSimp

attribute [local simp] relocEmb_regs_left relocEmb_state relocEmb_input relocEmb_output

/-! ## Basis capping and shared instruction helpers -/

/-- Tag uncapped `MixedOpFamily` structured address-space code with runtime caps `(Lc, Lf)`. -/
@[expose] def capMixedCode {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily} {B : Basis}
    {r : ℕ} (Lc Lf : ℕ) (c : Code σ (F.toBasis B none none) r) :
    Code σ (F.toBasis B (some Lc) (some Lf)) r :=
  c.map (fun
    | .op (.const d v) => .op (.const d v)
    | .op (.copy d s) => .op (.copy d s)
    | .op (.alu f d args) => .op (.alu f d args)
    | .op (.load d t a) => .op (.load d t a)
    | .op (.store t ht a s) => .op (.store t ht a s)
    | .op (.shrink t ht) => .op (.shrink t ht)
    | .op (.addressSpaceLen d t) => .op (.addressSpaceLen d t)
    | .op (.addressSpaceWidth d t) => .op (.addressSpaceWidth d t)
    | .grow d t ht => .grow d t ht
    | .rand d s => .rand d s) id

private abbrev stdBin {rm : ResizeMode} {r : ℕ} (f : BinOp) (d i j : Fin r) :
    Op (Sig rm) .standard r :=
  .alu (.bin f) d ![i, j]

private theorem execPeak_stdBin {rm : ResizeMode} {r w : ℕ} {x : Data Port r}
    {f : BinOp} {d i j : Fin r} {v : ℕ}
    (hev : f.eval (x.regs i) (x.regs j) = v) (hfit : Fits w v) :
    ExecSame (rm := rm) w (.op (stdBin f d i j)) x (x.set d v) 1 := by
  refine .op ?_ ⟨rfl, fun _ => rfl⟩
  change (some (f.eval (x.regs i) (x.regs j))).bind (x.put w d) = some (x.set d v)
  rw [hev, Option.bind_some]
  exact Data.put_eq_some.mpr ⟨hfit, rfl⟩

private theorem execPeak_loadLen {rm : ResizeMode} {r w len : ℕ} {x : Data Port r} {s0 : Fin r}
    (hs0 : x.regs s0 = 0) (h0 : 0 < (x.addressSpaces pState).frontier)
    (hm0 : (x.addressSpaces pState).mem 0 = len) (hfit : Fits w len) :
    ExecSame (rm := rm) w (.op (.load s0 pState s0)) x (x.set s0 len) 1 := by
  simpa only [hs0, hm0] using
    CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := x) (d := s0) (a := s0) (t := pState)
      (hs0.symm ▸ h0) (by rwa [hs0, hm0])

private theorem embedWordRAM_state_eq_of_mem {r : ℕ} (x : Data Port r) {y : WordRAM.Data r}
    (hm : y.mem = (x.addressSpaces pState).mem) :
    (x.embedWordRAM pState y).addressSpaces = x.addressSpaces := by
  funext p
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · simp [hm]
  · exact Data.embedWordRAM_addressSpaces_ne (fun h : pIn = pState => nomatch h) x y
  · exact Data.embedWordRAM_addressSpaces_ne (fun h : pOut = pState => nomatch h) x y

private theorem execPeak_clearRange {rm : ResizeMode} {N w : ℕ} (base k : ℕ) (hk : base + k ≤ N)
    (x : Data Port N) :
    ∃ y : Data Port N,
      ExecSame (rm := rm) w
        (Code.ofCode pState rfl (clearRangeCode (B := .standard) base k hk)) x y k ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ i : Fin N, i.val < base ∨ base + k ≤ i.val → y.regs i = x.regs i) ∧
      (∀ j : Fin N, base ≤ j.val → j.val < base + k → y.regs j = 0) := by
  obtain ⟨y₀, hy₀, hm, hp, hz⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := 0) base k hk
      (x.toWordRAMData pState)
  exact ⟨x.embedWordRAM pState y₀,
    CodeExecPeak.of_execWithin_regOnly rfl (clearRangeCode_isRegOnly base k hk) hy₀.toExecWithin,
    embedWordRAM_state_eq_of_mem x hm, hp, hz⟩

private theorem castAdd_ne_subFr {r_ds qTab mScr : ℕ} (k : Fin r_ds) :
    Fin.castAdd (subAuxCount qTab mScr) k ≠ subFrontierReg r_ds qTab mScr :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_add_right 4 k.isLt))

private theorem subEnvScr_le {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr) :
    r_ds + 5 + (4 * qTab + 1 + nScr) ≤ r_ds + subAuxCount qTab mScr := by
  dsimp only [subAuxCount]
  omega

private theorem frontier_eq_of_state {N : ℕ} {u v : Data Port N}
    (hs : (v.addressSpaces pState).frontier = (u.addressSpaces pState).frontier)
    (ho : ∀ p, p ≠ pState → v.addressSpaces p = u.addressSpaces p) (p : Port) :
    (v.addressSpaces p).frontier = (u.addressSpaces p).frontier :=
  if hp : p = pState then hp ▸ hs else by rw [ho p hp]

private def loadEnvCode {rm : ResizeMode} (r_ds qTab mScr : ℕ) :
    (k : ℕ) → k ≤ 4 * qTab + 1 → Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)
  | 0, _ => .skip
  | k + 1, hk =>
    let reg := subEnvReg r_ds qTab mScr ⟨k, hk⟩
    .seq (loadEnvCode r_ds qTab mScr k (Nat.le_of_succ_le hk))
      (.seq (.op (.const reg (1 + k))) (.op (.load reg pState reg)))

private theorem loadEnvCode_not_readsWidth {rm : ResizeMode} (r_ds qTab mScr k : ℕ)
    (hk : k ≤ 4 * qTab + 1) : ¬(loadEnvCode (rm := rm) r_ds qTab mScr k hk).ReadsWidth := by
  induction k with
  | zero => simp [loadEnvCode]
  | succ _ ih => simp [loadEnvCode, Op.ReadsWidth, ih]

private theorem loadEnvCode_exec {rm : ResizeMode} {r_ds qTab mScr w : ℕ}
    (x : Data Port (r_ds + subAuxCount qTab mScr)) (k : ℕ) (hk : k ≤ 4 * qTab + 1)
    (hfr : 1 + k ≤ (x.addressSpaces pState).frontier) (hfit : Fits w (1 + k))
    (hmem : ∀ j < k, Fits w ((x.addressSpaces pState).mem (1 + j))) :
    ∃ y, ExecSame (rm := rm) w (loadEnvCode r_ds qTab mScr k hk) x y (2 * k) ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ j (hj : j < k), y.regs (subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hj hk⟩) =
        (x.addressSpaces pState).mem (1 + j)) ∧
      (∀ reg, (∀ j (hj : j < k), reg ≠ subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hj hk⟩) →
        y.regs reg = x.regs reg) := by
  induction k with
  | zero => exact ⟨x, .skip ⟨rfl, fun _ => rfl⟩, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, has₁, hgot₁, hpres₁⟩ := ih (Nat.le_of_succ_le hk) (by omega)
      (by fits) (fun j hj => hmem j (Nat.lt_succ_of_lt hj))
    let reg := subEnvReg r_ds qTab mScr ⟨k, hk⟩
    let v := (x.addressSpaces pState).mem (1 + k)
    have hld := CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := y₁.set reg (1 + k))
      (d := reg) (a := reg) (t := pState)
      (by simpa [Data.set, has₁] using (show 1 + k < (x.addressSpaces pState).frontier by omega))
      (by simpa [Data.set, has₁] using hmem k (Nat.lt_succ_self k))
    have hstep : CodeExecPeak (σ := Sig rm) w _ y₁
        (fun z pk => z = y₁.set reg v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 :=
      CodeExecPeak.seq_eq_same
        (CodeExecPeak.const (σ := Sig rm) (B := .standard) (x := y₁) (d := reg)
          (hfit.of_le (Nat.le_succ _))) (fun _ => le_rfl)
        (hld.mono (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [Data.set, has₁, v] using hz,
          fun p => by simpa [Data.set, has₁] using hpk p⟩) le_rfl)
    refine ⟨y₁.set reg v, (CodeExecPeak.seq_eq_same hy₁ (fun p => by rw [has₁]) hstep).mono_bound
        (by omega), has₁, fun j hj => ?_, fun r' hr' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hne : subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩ ≠ reg :=
          fun h => Nat.ne_of_lt hlt (congrArg Fin.val (subEnvReg_inj h))
        simpa [Data.set, Function.update_of_ne hne] using hgot₁ j hlt
      · simp [Data.set, reg, v]
    · rw [Data.set_regs, Function.update_of_ne (hr' k (Nat.lt_succ_self k))]
      exact hpres₁ r' fun j hj => hr' j (Nat.lt_succ_of_lt hj)

private def addrBracket {rm : ResizeMode} {N : ℕ} (s0 a : Fin N) (mid : Op (Sig rm) .standard N) :
    Code (Sig rm) .standard N :=
  .seq (.op (.load s0 pState s0))
    (.seq (.op (stdBin .add s0 a s0)) (.seq (.op mid) (.op (.const s0 0))))

private theorem addrBracket_exec {rm : ResizeMode} {r_ds qTab mScr w len S_peak : ℕ}
    {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ} {inPad : List ℕ}
    {a : Fin r_ds} {mid : Op (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {x y : Data Port r_ds}
    (htab : TabPrefixRep w len bank tabMem) (hfit_pk : Fits w (S_peak + len))
    (hfr_pk : (x.addressSpaces pState).frontier ≤ S_peak)
    (ha : x.regs a < (x.addressSpaces pState).frontier)
    (hfr : ∀ p, (y.addressSpaces p).frontier = (x.addressSpaces p).frontier)
    (hmid :
      let emb := relocEmb qTab mScr len tabMem inPad
      let s0 := subFrontierReg r_ds qTab mScr
      ExecSame (rm := rm) w (.op mid) ((emb x).set s0 (x.regs a + len))
        ((emb y).set s0 (x.regs a + len)) 1) :
    ExecSame (rm := rm) w (addrBracket (subFrontierReg r_ds qTab mScr) (Fin.castAdd _ a) mid)
      (relocEmb qTab mScr len tabMem inPad x) (relocEmb qTab mScr len tabMem inPad y) 4 := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  let s0 := subFrontierReg r_ds qTab mScr
  have hs0x : (emb x).regs s0 = 0 := relocEmb_regs_aux x (Nat.le_add_right _ _)
  have hs0y : (emb y).regs s0 = 0 := relocEmb_regs_aux y (Nat.le_add_right _ _)
  have hfr' (p : Port) : ((emb y).addressSpaces p).frontier = ((emb x).addressSpaces p).frontier :=
    by rw [relocEmb_frontier, relocEmb_frontier, hfr p]
  have e1 := execPeak_loadLen (rm := rm) (w := w) hs0x
    (lt_of_lt_of_le htab.zero_lt_len (Nat.le_add_left len _))
    (htab.prependBank (x.addressSpaces pState)).mem_len (by fits)
  have e2 := execPeak_stdBin (rm := rm) (w := w) (x := (emb x).set s0 len) (f := .add) (d := s0)
    (i := Fin.castAdd _ a) (j := s0) (v := x.regs a + len)
    (by simp [Data.set, s0, emb, Function.update_of_ne (castAdd_ne_subFr a)]) (by fits)
  have h12 : ((emb x).set s0 len).set s0 (x.regs a + len) = (emb x).set s0 (x.regs a + len) :=
    Data.ext (Function.update_idem ..) rfl
  have h4 : ((emb y).set s0 (x.regs a + len)).set s0 0 = emb y :=
    Data.ext (by rw [Data.set_regs, Data.set_regs, Function.update_idem, ← hs0y,
      Function.update_eq_self]) rfl
  rw [h12] at e2
  exact CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same hmid (fun p => (hfr' p).ge) <|
        CodeExecPeak.mono (CodeExecPeak.const (d := s0) (fits_zero w))
          (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans h4, fun p => (hpk p).trans (hfr' p)⟩) le_rfl

private def subViaScratch {rm : ResizeMode} {N : ℕ} (loadOff : Op (Sig rm) .standard N)
    (d s0 : Fin N) : Code (Sig rm) .standard N :=
  .seq (.op loadOff) (.seq (.op (stdBin .sub d d s0)) (.op (.const s0 0)))

private theorem subViaScratch_exec {rm : ResizeMode} {N w val off : ℕ}
    {loadOff : Op (Sig rm) .standard N} {d s0 : Fin N} {x : Data Port N}
    (hd : d ≠ s0) (hs0 : x.regs s0 = 0) (hval : Fits w val)
    (hload : ExecSame (rm := rm) w (.op loadOff) (x.set d (val + off))
      ((x.set d (val + off)).set s0 off) 1) :
    ExecSame (rm := rm) w (subViaScratch loadOff d s0) (x.set d (val + off)) (x.set d val) 3 := by
  have esub := execPeak_stdBin (rm := rm) (x := (x.set d (val + off)).set s0 off) (f := .sub)
    (d := d) (i := d) (j := s0) (v := val) (by simp [Data.set, Function.update_of_ne hd]) hval
  have hclr : (((x.set d (val + off)).set s0 off).set d val).set s0 0 = x.set d val := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [Data.set, Function.update_apply]
    split_ifs <;> simp_all
  exact CodeExecPeak.seq_eq_same hload (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same esub (fun _ => le_rfl) <|
      (CodeExecPeak.const (d := s0) (fits_zero w)).mono
        (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans hclr, hpk⟩) le_rfl

/-! ## Lazy prefix-relocated mixed-operation compiler -/

/-- Uniform per-instruction step-dilation factor of `compileMixedCodeReloc`. -/
@[expose] def relocStepFactor (qTab nScr K₀ : ℕ) : ℕ :=
  max 4 (K₀ + 3 * (4 * qTab + 1) + nScr)

private def compileMixedOpReloc {rm : ResizeMode} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    (emitOp : EmitOp F qTab nScr) (inPadLen : ℕ) :
    Op (Sig rm) (F.toBasis .standard lc lf) r_ds →
      Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .alu (.inl f) d args => .op (.alu f (Fin.castAdd _ d) (Fin.castAdd _ ∘ args))
  | .alu (.inr i) d args =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    .seq (loadEnvCode r_ds qTab mScr (4 * qTab + 1) le_rfl)
      (.seq (Code.ofCode pState rfl
          (emitOp (subEnvReg r_ds qTab mScr) i (lift (args ⟨0, Nat.zero_lt_two⟩))
            (lift (args ⟨1, Nat.one_lt_two⟩)) (lift d) (subScrReg r_ds qTab mScr hm)))
        (Code.ofCode pState rfl
          (clearRangeCode (r_ds + 5) (4 * qTab + 1 + nScr) (subEnvScr_le hm))))
  | .load d .state a =>
    let s0 := subFrontierReg r_ds qTab mScr
    addrBracket s0 (Fin.castAdd _ a) (.load (Fin.castAdd _ d) pState s0)
  | .load d t a => .op (.load (Fin.castAdd _ d) t (Fin.castAdd _ a))
  | .store .state ht a s =>
    let s0 := subFrontierReg r_ds qTab mScr
    addrBracket s0 (Fin.castAdd _ a) (.store pState ht s0 (Fin.castAdd _ s))
  | .store t ht a s => .op (.store t ht (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .shrink t hs => .op (.shrink t hs)
  | .addressSpaceLen d .state =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subFrontierReg r_ds qTab mScr
    .seq (.op (.addressSpaceLen (lift d) pState)) (subViaScratch (.load s0 pState s0) (lift d) s0)
  | .addressSpaceLen d .input =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subFrontierReg r_ds qTab mScr
    if inPadLen = 0 then .op (.addressSpaceLen (lift d) pIn)
    else .seq (.op (.addressSpaceLen (lift d) pIn)) (subViaScratch (.const s0 inPadLen) (lift d) s0)
  | .addressSpaceLen d .output => .op (.addressSpaceLen (Fin.castAdd _ d) pOut)
  | .addressSpaceWidth d t => .op (.addressSpaceWidth (Fin.castAdd _ d) t)

private def compileGrowReloc {rm : ResizeMode} (r_ds qTab mScr : ℕ) :
    Fin r_ds → (t : Port) → (Sig rm t).canGrow = true →
      Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)
  | d, .state, hg =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subFrontierReg r_ds qTab mScr
    .seq (.grow (lift d) pState hg) (subViaScratch (.load s0 pState s0) (lift d) s0)
  | _, .input, hg => nomatch hg
  | _, .output, hg => nomatch hg

/-- Compile uncapped `MixedOpFamily` three-address-space code to `Basis.standard` with lazy
per-operation header loads above a `.state` prefix and optional `inPadLen`-word `.input` suffix
hiding. Uses `subFrontierReg` as temporary address scratch, so no `1 ≤ mScr` bound is needed. -/
def compileMixedCodeReloc {rm : ResizeMode} {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}
    (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r')
    (inPadLen : ℕ)
    (c : Code (ThreeAddressSpaceSig (.readWrite rm)) (F.toBasis .standard none none) r_ds) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .standard (r_ds + subAuxCount qTab mScr) :=
  expandCode (compileMixedOpReloc hm emitOp inPadLen) (compileGrowReloc r_ds qTab mScr)
    (Fin.castAdd _) c

private theorem compileMixedCodeReloc_cap_eq {rm : ResizeMode} {F : MixedOpFamily}
    {r_ds qTab nScr mScr Lc Lf : ℕ} (hm : nScr ≤ mScr) (emitOp : EmitOp F qTab nScr)
    (inPadLen : ℕ) (c : Code (Sig rm) (F.toBasis .standard none none) r_ds) :
    expandCode (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm emitOp inPadLen)
        (compileGrowReloc r_ds qTab mScr) (Fin.castAdd _) (capMixedCode Lc Lf c) =
      compileMixedCodeReloc hm emitOp inPadLen c := by
  refine expandCode_map (fun o => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl) c
  cases o with
  | const | copy | shrink | addressSpaceWidth => exact ⟨_, rfl, rfl⟩
  | alu f _ _ => cases f <;> exact ⟨_, rfl, rfl⟩
  | load _ t _ | store t _ _ _ | addressSpaceLen _ t =>
    rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl⟩

/-- `compileMixedCodeReloc` preserves `¬ReadsWidth` when `emitOp` never reads the CPU word width. -/
theorem compileMixedCodeReloc_not_readsWidth {rm : ResizeMode} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    (inPadLen : ℕ)
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (F.toBasis .standard none none) r_ds}
    (hc : ¬c.ReadsWidth) :
    ¬(compileMixedCodeReloc hm emitOp inPadLen c).ReadsWidth := by
  refine expandCode_not_readsWidth (fun o ho => ?_) (fun _ t hg => ?_) hc
  · cases o with
    | const | copy | shrink | addressSpaceWidth => simp [compileMixedOpReloc, Op.ReadsWidth]
    | load _ t _ | store t _ _ _ =>
      rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [compileMixedOpReloc, addrBracket, Op.ReadsWidth]
    | addressSpaceLen _ t =>
      rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp [compileMixedOpReloc, subViaScratch, Op.ReadsWidth]
      · dsimp only [compileMixedOpReloc]
        split_ifs <;> simp [subViaScratch, Op.ReadsWidth]
      · simp [compileMixedOpReloc, Op.ReadsWidth]
    | alu f _ _ =>
      cases f with
      | inl _ =>
        simpa [compileMixedOpReloc, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps] using ho
      | inr _ =>
        simp only [compileMixedOpReloc, Code.readsWidth_seq, not_or]
        exact ⟨loadEnvCode_not_readsWidth _ _ _ _ _,
          mt (Code.readsWidth_ofCode _ _ _).mp (hnw _ _ _ _ _ _),
          mt (Code.readsWidth_ofCode _ _ _).mp (clearRangeCode_not_readsWidth _ _ _)⟩
  · rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp [compileGrowReloc, subViaScratch, Op.ReadsWidth]
    · exact nomatch hg
    · exact nomatch hg

private structure RelocInv {r_ds : ℕ} (w : ℕ) (inp : WordRAM.AddressSpace)
    (x : Data Port r_ds) : Prop where
  regs_fit : ∀ i, Fits w (x.regs i)
  state_width : w ≤ (x.addressSpaces pState).width
  input_eq : x.addressSpaces pIn = inp

section RelocExec

variable {rm : ResizeMode} {F : MixedOpFamily}
  {qTab nScr K₀ aMax w₀ r_ds mScr w Lc Lf len S_peak : ℕ}
  {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ} {inPad : List ℕ}
  {inp : WordRAM.AddressSpace}

private theorem relocAluInr_exec (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TabPrefixRep w len bank tabMem)
    (hfit_len : Fits w len) {x : Data Port r_ds} (hx : RelocInv w inp x)
    (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r_ds)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r_ds) {v : ℕ}
    (hfv : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) (x.regs ∘ args) = some v) :
    ExecSame (rm := rm) w
      (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm L.emitOp inPad.length
        (.alu (.inr i) d args))
      (relocEmb qTab mScr len tabMem inPad x) (relocEmb qTab mScr len tabMem inPad (x.set d v))
      (relocStepFactor qTab nScr K₀) := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd _
  have htab' := htab.prependBank (x.addressSpaces pState)
  have hhdr : 1 + (4 * qTab + 1) ≤ len := (Nat.add_comm _ _).le.trans htab.hdr_le
  obtain ⟨y₁, hy₁, has₁, hgot₁, hpres₁⟩ := loadEnvCode_exec (rm := rm) (w := w) (emb x) _ le_rfl
    (hhdr.trans (Nat.le_add_left len _)) (by fits) (fun j hj => htab'.mem_fits (1 + j) (by omega))
  have henv₁ (u : Fin (4 * qTab + 1)) := (hgot₁ u.val u.isLt).trans (htab'.mem_env u)
  have hy₁_regs (reg : Fin (r_ds + subAuxCount qTab mScr)) : Fits w (y₁.regs reg) := by
    by_cases he : ∃ u, reg = subEnvReg r_ds qTab mScr u
    · exact he.elim fun u hu => hu ▸ (henv₁ u).symm ▸ bank.env_bounded htab.bank_ok u
    · rw [hpres₁ reg fun j hj h => he ⟨⟨j, hj⟩, h⟩]
      exact Fin.addCases (fun k => by simpa [emb] using hx.regs_fit k)
        (fun _ => by simp [emb, relocEmb]) reg
  let d₀ : WordRAM.Data _ := ⟨y₁.regs, prependMem (fun j : Fin len => tabMem j.val) fun _ => 0⟩
  have harg : ![d₀.regs (lift (args ⟨0, Nat.zero_lt_two⟩)),
      d₀.regs (lift (args ⟨1, Nat.one_lt_two⟩))] = x.regs ∘ args := funext fun j => by
    fin_cases j <;> exact (hpres₁ _ fun u hu => sub_lt5_ne_env (Nat.lt_add_right 5 (args _).isLt)
      ⟨u, hu⟩).trans (relocEmb_regs_left x _)
  obtain ⟨y₂₀, ⟨n₂, hn₂, hy₂₀⟩, hy₂₀m, hy₂₀d, hy₂₀r⟩ := L.hstep bank (subEnvReg r_ds qTab mScr) i
    (lift (args ⟨0, Nat.zero_lt_two⟩)) (lift (args ⟨1, Nat.one_lt_two⟩)) (lift d)
    (subScrReg r_ds qTab mScr hm) d₀ v hops hcaps htab.bank_ok
    (htab.prependBank (zeroAddressSpace w 0)).bank_rep haw (subScrReg_inj hm)
    (fun j => ⟨subScr_ne_left hm j _, subScr_ne_left hm j _, subScr_ne_left hm j _,
      subScr_ne_env hm j⟩) ⟨hy₁_regs, ((bounded_zeroAddressSpace w 0).prependBank
        fun j => htab.mem_fits j.val j.isLt).mem_fits⟩ (funext henv₁) (harg ▸ hfv)
  have hlo (a : ℕ) (ha : a < bank.tableEnd) : (y₁.toWordRAMData pState).mem a = d₀.mem a := by
    simp [Data.toWordRAMData, has₁, emb, d₀, prependBank, prependMem, ha.trans_le htab.tableEnd_le]
  obtain ⟨y₂, hy₂, hy₂regs, hy₂lo⟩ := hy₂₀.replay (u := y₁.toWordRAMData pState) rfl hlo
  have hy₂m : y₂.mem = (y₁.addressSpaces pState).mem := funext fun a =>
    if ha : a < bank.tableEnd then (hy₂lo a ha).trans ((congrFun hy₂₀m a).trans (hlo a ha).symm)
    else hy₂.mem_eq_of_ge (Nat.not_lt.mp ha)
  have e2 := CodeExecPeak.of_execBounded (σ := Sig rm) (t := pState) rfl
    (fun _ => by simp [has₁, emb, prependBank, hx.state_width])
    (has₁ ▸ htab.tableEnd_le.trans (Nat.le_add_left len _)) (fun _ => hy₁_regs)
    (fun a ha => by simpa [has₁, emb] using htab'.mem_fits a (ha.trans_le htab.tableEnd_le))
    ⟨n₂, hn₂, hy₂⟩
  have has₂ := (embedWordRAM_state_eq_of_mem y₁ hy₂m).trans has₁
  obtain ⟨z₃, e3, has₃, hp₃, hz₃⟩ := execPeak_clearRange (rm := rm) (w := w)
    (r_ds + 5) (4 * qTab + 1 + nScr) (subEnvScr_le hm) (y₁.embedWordRAM pState y₂)
  have hz₃_eq : z₃ = emb (x.set d v) := by
    rw [show emb (x.set d v) = (emb x).set (lift d) v from relocEmb_set ..]
    refine Data.ext (funext fun reg => ?_) (has₃.trans has₂)
    by_cases hmid : r_ds + 5 ≤ reg.val ∧ reg.val < r_ds + 5 + (4 * qTab + 1 + nScr)
    · rw [hz₃ reg hmid.1 hmid.2, Data.set_regs, Function.update_of_ne (show reg ≠ lift d from
        Fin.ne_of_val_ne (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_add_right 5 d.isLt) hmid.1))),
        relocEmb_regs_aux x (by omega)]
    · rw [hp₃ reg (by omega)]
      by_cases hd : reg = lift d
      · simpa [hd, Data.set, hy₂regs] using hy₂₀d
      · rw [Data.set_regs, Function.update_of_ne hd, Data.embedWordRAM_regs, hy₂regs]
        refine (hy₂₀r reg hd fun j h => hmid ?_).trans (hpres₁ reg fun j hj h => hmid ?_)
        · simp only [← h, subScrReg]
          omega
        · simp only [h, subEnvReg]
          omega
  exact CodeExecPeak.mono_bound (CodeExecPeak.seq_eq_same hy₁ (fun p => by rw [has₁]) <|
    CodeExecPeak.seq_eq_same e2 (fun p => by rw [has₂, has₁]) <|
      e3.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans hz₃_eq, fun p => by rw [hpk p, has₂]⟩) le_rfl)
    (le_trans (by omega) (Nat.le_max_right 4 _))

private theorem relocSubLen_exec (htab : TabPrefixRep w len bank tabMem) (hfit_len : Fits w len)
    (x : Data Port r_ds) (d : Fin r_ds) {val : ℕ} (hval : Fits w val) :
    let emb := relocEmb qTab mScr len tabMem inPad x
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subFrontierReg r_ds qTab mScr
    ExecSame (rm := rm) w (subViaScratch (.load s0 pState s0) (lift d) s0)
      (emb.set (lift d) (val + len)) (emb.set (lift d) val) 3 := by
  intro emb lift s0
  have hs0 : emb.regs s0 = 0 := relocEmb_regs_aux x (Nat.le_add_right r_ds 4)
  exact subViaScratch_exec (castAdd_ne_subFr d) hs0 hval <|
    execPeak_loadLen (rm := rm) (w := w) (x := emb.set (lift d) (val + len)) (s0 := s0)
      (by simp [Data.set, lift, s0, Function.update_of_ne (castAdd_ne_subFr d).symm, hs0])
      (lt_of_lt_of_le htab.zero_lt_len (Nat.le_add_left len _))
      (htab.prependBank (x.addressSpaces pState)).mem_len hfit_len

private theorem relocLoad_exec (hm : nScr ≤ mScr) (emitOp : EmitOp F qTab nScr)
    (htab : TabPrefixRep w len bank tabMem) (hfit_pk : Fits w (S_peak + len))
    {x : Data Port r_ds} (hfr : (x.addressSpaces pState).frontier ≤ S_peak)
    (d : Fin r_ds) (t : Port) (a : Fin r_ds) (ha : x.regs a < (x.addressSpaces t).frontier)
    (hv : Fits w ((x.addressSpaces t).mem (x.regs a))) :
    ExecSame (rm := rm) w
      (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm emitOp inPad.length (.load d t a))
      (relocEmb qTab mScr len tabMem inPad x)
      (relocEmb qTab mScr len tabMem inPad (x.set d ((x.addressSpaces t).mem (x.regs a)))) 4 := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · let s0 := subFrontierReg r_ds qTab mScr
    refine addrBracket_exec htab hfit_pk hfr ha (fun _ => rfl) ?_
    refine (CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := (emb x).set s0 (x.regs a + len))
      (d := Fin.castAdd _ d) (a := s0) (t := pState)
      (by simpa [Data.set, emb, prependBank] using Nat.add_lt_add_right ha len)
      (by simpa [Data.set, emb, prependBank] using hv)).mono (fun _ _ ⟨hz, hpk⟩ => ⟨?_, hpk⟩)
      le_rfl
    rw [hz, relocEmb_set]
    exact Data.ext (by
      simpa [Data.set, emb, s0, prependBank] using
        Function.update_comm (castAdd_ne_subFr d).symm _ _ (emb x).regs) rfl
  · exact (CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := emb x) (d := Fin.castAdd _ d)
      (a := Fin.castAdd _ a) (t := pIn)
      (by simpa [emb, appendWords] using Nat.lt_add_right inPad.length ha)
      (by simpa [emb, appendWords, ha] using hv)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [emb, appendWords, ha, relocEmb_set] using hz, hpk⟩)
      (by decide)
  · exact (CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := emb x) (d := Fin.castAdd _ d)
      (a := Fin.castAdd _ a) (t := pOut) (by simpa [emb] using ha) (by simpa [emb] using hv)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [emb, relocEmb_set] using hz, hpk⟩) (by decide)

private theorem relocStore_exec (hm : nScr ≤ mScr) (emitOp : EmitOp F qTab nScr)
    (htab : TabPrefixRep w len bank tabMem) (hfit_pk : Fits w (S_peak + len))
    {x : Data Port r_ds} (hfr : (x.addressSpaces pState).frontier ≤ S_peak)
    (t : Port) (ht : (Sig rm t).canWrite = true) (a s : Fin r_ds)
    (ha : x.regs a < (x.addressSpaces t).frontier)
    (hv : Fits (x.addressSpaces t).width (x.regs s)) :
    ExecSame (rm := rm) w
      (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm emitOp inPad.length
        (.store t ht a s))
      (relocEmb qTab mScr len tabMem inPad x)
      (relocEmb qTab mScr len tabMem inPad (x.write t (x.regs a) (x.regs s))) 4 := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · let s0 := subFrontierReg r_ds qTab mScr
    refine addrBracket_exec htab hfit_pk hfr ha (fun _ => Data.write_frontier ..) ?_
    refine (CodeExecPeak.store (σ := Sig rm) (B := .standard) (x := (emb x).set s0 (x.regs a + len))
      (t := pState) (ht := ht) (a := s0) (s := Fin.castAdd _ s)
      (by simpa [Data.set, emb, prependBank] using Nat.add_lt_add_right ha len)
      (by simpa [Data.set, s0, emb, prependBank, Function.update_of_ne (castAdd_ne_subFr s)]
        using hv)).mono (fun _ _ ⟨hz, hpk⟩ => ⟨?_, hpk⟩) le_rfl
    rw [hz]
    exact Data.ext rfl (by
      simpa [Data.write, Data.set, Data.setAddressSpace, s0, emb, prependBank,
        update_prependMem_add, Function.update_of_ne (castAdd_ne_subFr s)] using
        congrArg Data.addressSpaces (relocEmb_setState (qTab := qTab) (mScr := mScr) (len := len)
          (tabMem := tabMem) (inPad := inPad) x ⟨(x.addressSpaces pState).width,
            (x.addressSpaces pState).frontier,
            Function.update (x.addressSpaces pState).mem (x.regs a) (x.regs s)⟩))
  · exact nomatch ht
  · refine (CodeExecPeak.store (σ := Sig rm) (B := .standard) (x := emb x) (t := pOut) (ht := ht)
      (a := Fin.castAdd _ a) (s := Fin.castAdd _ s)
      (by simpa [emb] using ha) (by simpa [emb] using hv)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨?_, hpk⟩) (by decide)
    rw [hz]
    simpa [Data.write, emb] using (relocEmb_setOutput (qTab := qTab) (mScr := mScr) (len := len)
      (tabMem := tabMem) (inPad := inPad) x _)

private theorem relocLen_exec (hm : nScr ≤ mScr) (emitOp : EmitOp F qTab nScr)
    (htab : TabPrefixRep w len bank tabMem) (hfit_pk : Fits w (S_peak + len))
    {x : Data Port r_ds}
    (hfit_in : 0 < inPad.length → Fits w ((x.addressSpaces pIn).frontier + inPad.length))
    (hfr : (x.addressSpaces pState).frontier ≤ S_peak) (d : Fin r_ds) (t : Port)
    (hv : Fits w (x.addressSpaces t).frontier) :
    ExecSame (rm := rm) w
      (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm emitOp inPad.length
        (.addressSpaceLen d t))
      (relocEmb qTab mScr len tabMem inPad x)
      (relocEmb qTab mScr len tabMem inPad (x.set d (x.addressSpaces t).frontier)) 4 := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd _
  rw [relocEmb_set]
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact CodeExecPeak.seq_eq_same (CodeExecPeak.addressSpaceLen (x := emb x) (d := lift d)
      (t := pState) (by simpa [emb, prependBank] using
        (by fits : Fits w ((x.addressSpaces pState).frontier + len)))) (fun _ => le_rfl)
      (relocSubLen_exec htab (hfit_pk.of_le (Nat.le_add_left _ _)) x d hv)
  · dsimp only [compileMixedOpReloc]
    split_ifs with hpad
    · exact (CodeExecPeak.addressSpaceLen (x := emb x) (d := lift d) (t := pIn)
        (by simpa [emb, appendWords, hpad] using hv)).mono
        (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [emb, lift, appendWords, hpad] using hz, hpk⟩) (by decide)
    · have hfi := hfit_in (Nat.pos_of_ne_zero hpad)
      exact CodeExecPeak.seq_eq_same (CodeExecPeak.addressSpaceLen (x := emb x) (d := lift d)
        (t := pIn) hfi) (fun _ => le_rfl)
        (subViaScratch_exec (castAdd_ne_subFr d) (relocEmb_regs_aux x (Nat.le_add_right _ _)) hv
          (CodeExecPeak.const (σ := Sig rm) (B := .standard)
            (x := (emb x).set (lift d) ((x.addressSpaces pIn).frontier + inPad.length))
            (d := subFrontierReg r_ds qTab mScr) (hfi.of_le (Nat.le_add_left _ _))))
  · exact (CodeExecPeak.addressSpaceLen (x := emb x) (d := lift d) (t := pOut) hv).mono_bound
      (by decide)

private theorem relocOp_execPeak (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TabPrefixRep w len bank tabMem)
    (hfit_pk : Fits w (S_peak + len))
    (hfit_in : 0 < inPad.length → Fits w (inp.frontier + inPad.length))
    (o : Op (Sig rm) (F.toBasis .standard (some Lc) (some Lf)) r_ds)
    (x y : Data Port r_ds) (hx : RelocInv w inp x)
    (hfr : (x.addressSpaces pState).frontier ≤ S_peak) (ho : o.eval w x = some y) :
    RelocInv w inp y ∧
      CodeExecPeak (σ := Sig rm) w
        (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm L.emitOp inPad.length o)
        (relocEmb qTab mScr len tabMem inPad x)
        (fun z pk => z = relocEmb qTab mScr len tabMem inPad y ∧
          ∀ p, pk p ≤ (x.addressSpaces p).frontier +
            threeAddressSpacePeak len inPad.length 0 p)
        (relocStepFactor qTab nScr K₀) := by
  let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
  have hK4 : 4 ≤ relocStepFactor qTab nScr K₀ := Nat.le_max_left _ _
  refine ⟨⟨Op.eval_regs_fits hx.regs_fit ho,
      hx.state_width.trans_eq (Op.eval_width_eq ho pState).symm,
      (Op.eval_readOnly_eq ho (t := pIn) rfl).trans hx.input_eq⟩, ?_⟩
  suffices h : ExecSame (rm := rm) w
      (compileMixedOpReloc (lc := some Lc) (lf := some Lf) hm L.emitOp inPad.length o)
      (emb x) (emb y) (relocStepFactor qTab nScr K₀) from
    h.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun p => (hpk p).le.trans_eq (relocEmb_frontier x p)⟩) le_rfl
  have one {o' : Op (Sig rm) .standard _} (he : o'.eval w (emb x) = some (emb y)) :
      ExecSame (rm := rm) w (.op o') (emb x) (emb y) (relocStepFactor qTab nScr K₀) :=
    (CodeExecPeak.op he ⟨rfl, fun _ => rfl⟩).mono_bound (by omega)
  cases o with
  | const _ _ =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    exact one (Data.put_eq_some.mpr ⟨hv, (relocEmb_set ..).symm⟩)
  | copy _ _ =>
    cases ho
    exact one (congrArg some (by simp [emb, relocEmb_set]))
  | alu f d args =>
    obtain ⟨v, hfv, hput⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    cases f with
    | inl _ =>
      have harg : (emb x).regs ∘ (Fin.castAdd _ ∘ args) = x.regs ∘ args :=
        funext fun j => relocEmb_regs_left x (args j)
      exact one (Option.bind_eq_some_iff.mpr
        ⟨v, harg.symm ▸ hfv, Data.put_eq_some.mpr ⟨hv, (relocEmb_set ..).symm⟩⟩)
    | inr i =>
      exact relocAluInr_exec L hm hops hcaps haw htab (by fits) hx i d args hfv
  | load d t a =>
    obtain ⟨_, hread, hput⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨ha, rfl⟩ := WordRAM.AddressSpace.read?_eq_some.mp hread
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    exact (relocLoad_exec hm L.emitOp htab hfit_pk hfr d t a ha hv).mono_bound hK4
  | store t ht a s =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨ha, hv, rfl⟩ := WordRAM.AddressSpace.write?_eq_some.mp hw
    exact (relocStore_exec hm L.emitOp htab hfit_pk hfr t ht a s ha hv).mono_bound hK4
  | shrink t hs =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨h1, rfl⟩ := WordRAM.AddressSpace.pop?_eq_some.mp hp
    rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · refine one (Option.map_eq_some_iff.mpr ⟨_, WordRAM.AddressSpace.pop?_eq_some.mpr
        ⟨Nat.le_add_right_of_le h1, rfl⟩, ?_⟩)
      refine (congrArg ((emb x).setAddressSpace pState) ?_).trans (relocEmb_setState x _)
      exact WordRAM.AddressSpace.ext rfl (Nat.sub_add_comm h1) (by
        simpa [emb, prependBank, Nat.sub_add_comm h1] using
          update_prependMem_add (fun j : Fin len => tabMem j.val) _ _ 0)
    · exact nomatch hs
    · exact nomatch hs
  | addressSpaceLen d t =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    exact (relocLen_exec hm L.emitOp htab hfit_pk (hx.input_eq.symm ▸ hfit_in)
      hfr d t hv).mono_bound hK4
  | addressSpaceWidth _ t =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hwt : ((emb x).addressSpaces t).width = (x.addressSpaces t).width := by
      rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    exact one (Data.put_eq_some.mpr ⟨hwt.symm ▸ hv, by rw [hwt, ← relocEmb_set]⟩)

private theorem relocGrow_execPeak (htab : TabPrefixRep w len bank tabMem)
    (hfit_pk : Fits w (S_peak + len)) (d : Fin r_ds) (t : Port) (hg : (Sig rm t).canGrow = true)
    (x : Data Port r_ds) (hx : RelocInv w inp x)
    (hfr : Function.update (fun p => (x.addressSpaces p).frontier) t
      ((x.addressSpaces t).frontier + 1) pState ≤ S_peak)
    (hfit : Fits w ((x.addressSpaces t).frontier + 1)) :
    CodeExecPeak (σ := Sig rm) w (compileGrowReloc r_ds qTab mScr d t hg)
      (relocEmb qTab mScr len tabMem inPad x)
      (fun z' pk' => ∃ v t', (x.addressSpaces t).push? v = some t' ∧
        let y := (x.setAddressSpace t t').set d (x.addressSpaces t).frontier
        z' = relocEmb qTab mScr len tabMem inPad y ∧ RelocInv w inp y ∧
        ∀ p, pk' p ≤ (y.addressSpaces p).frontier +
          threeAddressSpacePeak len inPad.length 0 p)
      (relocStepFactor qTab nScr K₀) := by
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · let emb := relocEmb (r_ds := r_ds) qTab mScr len tabMem inPad
    have hfr' : (x.addressSpaces pState).frontier + 1 ≤ S_peak := by simpa using hfr
    have hfit' : Fits w (((emb x).addressSpaces pState).frontier + 1) := by
      change Fits w ((x.addressSpaces pState).frontier + len + 1)
      fits
    refine (CodeExecPeak.grow_seq (n := 3) hfit' fun v t'' hpush'' => ?_).mono_bound
      (Nat.le_max_left 4 _)
    obtain ⟨hv, rfl⟩ := WordRAM.AddressSpace.push?_eq_some.mp hpush''
    let t' : WordRAM.AddressSpace :=
      ⟨(x.addressSpaces pState).width, (x.addressSpaces pState).frontier + 1,
        Function.update (x.addressSpaces pState).mem (x.addressSpaces pState).frontier v⟩
    have ht'' : (⟨((emb x).addressSpaces pState).width,
        ((emb x).addressSpaces pState).frontier + 1,
        Function.update ((emb x).addressSpaces pState).mem
          ((emb x).addressSpaces pState).frontier v⟩ : WordRAM.AddressSpace) =
        prependBank (fun j : Fin len => tabMem j.val) t' :=
      WordRAM.AddressSpace.ext rfl (Nat.add_right_comm _ len 1)
        (update_prependMem_add (fun j : Fin len => tabMem j.val)
          (x.addressSpaces pState).mem (x.addressSpaces pState).frontier v)
    let x' := x.setAddressSpace pState t'
    have hfr_fit : Fits w (x.addressSpaces pState).frontier := hfit.of_le (Nat.le_succ _)
    have hsub := relocSubLen_exec (rm := rm) (qTab := qTab) (mScr := mScr) (inPad := inPad)
      htab (hfit_pk.of_le (Nat.le_add_left _ _)) x' d hfr_fit
    have hpush : (x.addressSpaces pState).push? v = some t' :=
      WordRAM.AddressSpace.push?_eq_some.mpr ⟨hv, rfl⟩
    have hIy : RelocInv w inp (x'.set d (x.addressSpaces pState).frontier) :=
      ⟨fun i => by
          by_cases hi : i = d <;>
            simp [x', Data.set, Data.setAddressSpace, hi, hfr_fit, hx.regs_fit i],
        by simp [x', t', Data.set, Data.setAddressSpace, hx.state_width],
        by simpa [x', Data.set, Data.setAddressSpace] using hx.input_eq⟩
    dsimp only [emb] at ht'' ⊢
    rw [ht'', relocEmb_setState]
    exact hsub.mono (fun _ _ ⟨hz, hpk⟩ => ⟨v, t', hpush,
      hz.trans (relocEmb_set ..).symm, hIy,
      fun p => (hpk p).le.trans_eq (relocEmb_frontier (qTab := qTab) (mScr := mScr) x' p)⟩) le_rfl
  · exact nomatch hg
  · exact nomatch hg

end RelocExec

/-- Deterministic demonic lowering of capped `MixedOpFamily` code under `compileMixedCodeReloc`,
shifting `.state` peak by `len` and `.input` peak by `inPad.length` and multiplying steps by
`relocStepFactor qTab nScr K₀`. -/
theorem compileMixedCodeReloc_execPeak {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w Lc Lf len S_peak T : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ} (inPad : List ℕ)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TabPrefixRep w len bank tabMem)
    (hfit_pk : Fits w (S_peak + len))
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (F.toBasis .standard none none) r_ds}
    {x : Data ThreeAddressSpacePort r_ds}
    {post : Data ThreeAddressSpacePort r_ds → (ThreeAddressSpacePort → ℕ) → Prop}
    (hregs : ∀ i, Fits w (x.regs i)) (hwid : w ≤ (x.addressSpaces .state).width)
    (hfit_in : 0 < inPad.length → Fits w ((x.addressSpaces .input).frontier + inPad.length))
    (hc : CodeExecPeak w (capMixedCode Lc Lf c) x post T)
    (hpeak : ∀ y pk, post y pk → pk .state ≤ S_peak) :
    CodeExecPeak w (compileMixedCodeReloc hm L.emitOp inPad.length c)
      (relocEmb qTab mScr len tabMem inPad x)
      (fun z' pk' => ∃ y pk, z' = relocEmb qTab mScr len tabMem inPad y ∧ post y pk ∧
        ∀ p, pk' p ≤ pk p + threeAddressSpacePeak len inPad.length 0 p)
      (relocStepFactor qTab nScr K₀ * T) := by
  rw [← compileMixedCodeReloc_cap_eq (Lc := Lc) (Lf := Lf) hm L.emitOp inPad.length c]
  exact (expandCode_execPeak (relocEmb qTab mScr len tabMem inPad)
    (RelocInv w (x.addressSpaces pIn))
    (threeAddressSpacePeak len inPad.length 0) (fun pk => pk .state ≤ S_peak)
    (fun hle hp => (hle .state).trans hp) (le_trans (by decide : 1 ≤ 4) (Nat.le_max_left _ _))
    (fun z _ p => (relocEmb_frontier z p).le)
    (fun cond _ _ => by cases cond <;> simp [Cond.rename, Cond.Holds])
    (relocOp_execPeak L hm hops hcaps haw htab hfit_pk hfit_in) (relocGrow_execPeak htab hfit_pk)
    ⟨hregs, hwid, rfl⟩ hc hpeak).mono
    (fun _ _ ⟨y, pk, hz, hp, _, hpk⟩ => ⟨y, pk, hz, hp, hpk⟩) le_rfl

/-- Distributional lowering of capped `MixedOpFamily` code under `compileMixedCodeReloc`, mapping
the exit distribution by `relocEmb`, shifting `peakBound` by `(len, inPad.length, 0)`, and scaling
expected running time by `relocStepFactor qTab nScr K₀`. -/
theorem compileMixedCodeReloc_execDist {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w Lc Lf len : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    {bank : TableBank StorageBackend.wordAligned qTab} {tabMem : ℕ → ℕ} (inPad : List ℕ)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TabPrefixRep w len bank tabMem)
    {peakBound : ThreeAddressSpacePort → ℕ} (hfit_pk : Fits w (peakBound .state + len))
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (F.toBasis .standard none none) r_ds}
    {x : Data ThreeAddressSpacePort r_ds} {T : ℝ≥0∞} {μ : PMF (Data ThreeAddressSpacePort r_ds)}
    (hregs : ∀ i, Fits w (x.regs i)) (hwid : w ≤ (x.addressSpaces .state).width)
    (hfit_in : 0 < inPad.length → Fits w ((x.addressSpaces .input).frontier + inPad.length))
    (hc : CodeExecDist w (capMixedCode Lc Lf c) x peakBound T μ) :
    CodeExecDist w (compileMixedCodeReloc hm L.emitOp inPad.length c)
      (relocEmb qTab mScr len tabMem inPad x)
      (fun p => peakBound p + threeAddressSpacePeak len inPad.length 0 p)
      ((relocStepFactor qTab nScr K₀ : ℝ≥0∞) * T)
      (μ.map (relocEmb qTab mScr len tabMem inPad)) := by
  rw [← compileMixedCodeReloc_cap_eq (Lc := Lc) (Lf := Lf) hm L.emitOp inPad.length c]
  exact (expandCode_execDist (relocEmb qTab mScr len tabMem inPad)
    (RelocInv w (x.addressSpaces pIn))
    (threeAddressSpacePeak len inPad.length 0) (relocEmb_injOn.mono fun _ hz => hz.input_eq)
    (le_trans (by decide : 1 ≤ 4) (Nat.le_max_left _ _))
    (fun z _ p => (relocEmb_frontier z p).le) (fun z d v _ => relocEmb_set z d v)
    (fun _ d src _ hz hv => ⟨fun i => by
        by_cases hi : i = d <;> simp [Data.set, hi, (hz.regs_fit src).of_le hv, hz.regs_fit i],
      hz.state_width, hz.input_eq⟩)
    (fun o z y hz hfr ho =>
      relocOp_execPeak L hm hops hcaps haw htab hfit_pk hfit_in o z y hz (hfr .state) ho)
    (fun d t hg z hz hfr hfit =>
      relocGrow_execPeak htab hfit_pk d t hg z hz (hfr .state) hfit)
    ⟨hregs, hwid, rfl⟩ hc).1

/-! ## Parameter loading and table-building initialization prefix -/

private def decLoadInput {rm : ResizeMode} {N : ℕ} (rIdx rOne dst : Fin N) :
    Code (Sig rm) .standard N :=
  .seq (.op (stdBin .sub rIdx rIdx rOne)) (.op (.load dst pIn rIdx))

private theorem decLoadInput_exec {rm : ResizeMode} {N w k v : ℕ} {rIdx rOne dst : Fin N}
    {x : Data Port N} (hidx : x.regs rIdx = k + 1) (hone : x.regs rOne = 1)
    (hlt : k < (x.addressSpaces pIn).frontier) (hfk : Fits w k)
    (hmem : (x.addressSpaces pIn).mem k = v) (hfv : Fits w v) :
    ExecSame (rm := rm) w (decLoadInput rIdx rOne dst) x ((x.set rIdx k).set dst v) 2 :=
  CodeExecPeak.seq_eq_same
    (execPeak_stdBin (rm := rm) (x := x) (f := .sub) (d := rIdx) (i := rIdx) (j := rOne)
      (v := k) (by simp [hidx, hone]) hfk) (fun _ => le_rfl)
    ((CodeExecPeak.load (σ := Sig rm) (B := .standard) (x := x.set rIdx k)
      (d := dst) (a := rIdx) (t := pIn)
      (by simpa [Data.set] using hlt) (by simpa [Data.set, hmem] using hfv)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [Data.set, hmem] using hz, hpk⟩) le_rfl)

/-- Load the trailing `[Lc, Lf, w]` triple from `.input` into `subLcReg`, `subLfReg`, and `subWReg`
without inspecting the CPU word width or touching the `r_ds` source registers. -/
def loadInitParamsCode (rm : ResizeMode) (r_ds qTab mScr : ℕ) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .standard (r_ds + subAuxCount qTab mScr) :=
  let rIdx := subBaseReg r_ds qTab mScr
  let rOne := subFrontierReg r_ds qTab mScr
  .seq (.op (.addressSpaceLen rIdx pIn)) <|
  .seq (.op (.const rOne 1)) <|
  .seq (decLoadInput rIdx rOne (subWReg r_ds qTab mScr)) <|
  .seq (decLoadInput rIdx rOne (subLfReg r_ds qTab mScr)) <|
  decLoadInput rIdx rOne (subLcReg r_ds qTab mScr)

/-- `loadInitParamsCode` does not read the CPU word width. -/
theorem loadInitParamsCode_not_readsWidth (rm : ResizeMode) (r_ds qTab mScr : ℕ) :
    ¬(loadInitParamsCode rm r_ds qTab mScr).ReadsWidth := by
  simp [loadInitParamsCode, decLoadInput, Op.ReadsWidth]

/-- Execute `loadInitParamsCode` from `Data.init st` when `st .input = appendWords inp [Lc, Lf, w]`,
leaving all address spaces unchanged, all registers `w`-fitting, and all `r_ds` source registers
`0`. -/
theorem loadInitParamsCode_execPeak {rm : ResizeMode} {r_ds qTab mScr w Lc Lf : ℕ}
    {st : AddressSpaceStore ThreeAddressSpacePort} {inp : WordRAM.AddressSpace}
    (hin : st .input = appendWords inp [Lc, Lf, w])
    (hfit : Fits w (inp.frontier + 3)) (hLc : Fits w Lc) (hLf : Fits w Lf) :
    ∃ y : Data ThreeAddressSpacePort (r_ds + subAuxCount qTab mScr),
      CodeExecPeak w (loadInitParamsCode rm r_ds qTab mScr) (Data.init st)
        (fun z pk => z = y ∧ ∀ p, pk p = (st p).frontier) 8 ∧
      y.addressSpaces = st ∧ (∀ i, Fits w (y.regs i)) ∧
      y.regs (subLcReg r_ds qTab mScr) = Lc ∧
      y.regs (subLfReg r_ds qTab mScr) = Lf ∧
      y.regs (subWReg r_ds qTab mScr) = w ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  set n := inp.frontier
  let rLc := subLcReg r_ds qTab mScr
  let rLf := subLfReg r_ds qTab mScr
  let rIdx := subBaseReg r_ds qTab mScr
  let rW := subWReg r_ds qTab mScr
  let rOne := subFrontierReg r_ds qTab mScr
  have hfr : (st pIn).frontier = n + 3 := by simp [hin, appendWords, n]
  have hfw : Fits w w := Nat.lt_two_pow_self
  let x1 := (Data.init (r := r_ds + subAuxCount qTab mScr) st).set rIdx (n + 3)
  let x2 := x1.set rOne 1
  let x3 := (x2.set rIdx (n + 2)).set rW w
  let x4 := (x3.set rIdx (n + 1)).set rLf Lf
  let x5 := (x4.set rIdx n).set rLc Lc
  have e1 : ExecSame (rm := rm) w (.op (.addressSpaceLen rIdx pIn)) (Data.init st) x1 1 := by
    simpa only [x1, Data.init, hfr] using CodeExecPeak.addressSpaceLen (σ := Sig rm)
      (B := .standard) (x := Data.init st) (d := rIdx) (t := pIn) (by simpa [Data.init, hfr])
  have e2 := CodeExecPeak.const (σ := Sig rm) (B := .standard) (x := x1) (d := rOne)
    (by fits : Fits w 1)
  have e3 := decLoadInput_exec (rm := rm) (x := x2) (rIdx := rIdx) (rOne := rOne) (dst := rW)
    (k := n + 2) (by simp [x2, x1, Data.set, rIdx, rOne, subBaseReg, subFrontierReg])
    (by simp [x2, Data.set]) (by simp [x2, x1, Data.set, Data.init, hfr]) (by fits)
    (by simp [x2, x1, Data.set, Data.init, hin, appendWords, n]) hfw
  have e4 := decLoadInput_exec (rm := rm) (x := x3) (rIdx := rIdx) (rOne := rOne) (dst := rLf)
    (k := n + 1) (by simp [x3, Data.set, rIdx, rW, subBaseReg, subWReg])
    (by simp [x3, x2, Data.set, rIdx, rOne, rW, subBaseReg, subFrontierReg, subWReg])
    (by simp [x3, x2, x1, Data.set, Data.init, hfr]) (by fits)
    (by simp [x3, x2, x1, Data.set, Data.init, hin, appendWords, n]) hLf
  have e5 := decLoadInput_exec (rm := rm) (x := x4) (rIdx := rIdx) (rOne := rOne) (dst := rLc)
    (k := n) (by simp [x4, Data.set, rIdx, rLf, subBaseReg, subLfReg])
    (by simp [x4, x3, x2, Data.set, rIdx, rOne, rW, rLf, subBaseReg, subFrontierReg, subWReg,
      subLfReg])
    (by simp [x4, x3, x2, x1, Data.set, Data.init, hfr]) (by fits)
    (by simp [x4, x3, x2, x1, Data.set, Data.init, hin, appendWords, n]) hLc
  refine ⟨x5, CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e3 (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same e4 (fun _ => le_rfl) e5,
    rfl, fun i => ?_, by simp [x5, Data.set, rLc],
    by simp [x5, x4, Data.set, rLc, rLf, rIdx, subLcReg, subLfReg, subBaseReg],
    by simp [x5, x4, x3, Data.set, rLc, rLf, rIdx, rW, subLcReg, subLfReg, subBaseReg, subWReg],
    fun i => by
      have hi := i.isLt
      simp only [x5, x4, x3, x2, x1, Data.set, Data.init, Function.update_apply, Fin.ext_iff,
        Fin.val_castAdd, rLc, rLf, rIdx, rW, rOne, subLcReg, subLfReg, subBaseReg, subWReg,
        subFrontierReg]
      split_ifs <;> omega⟩
  simp only [x5, x4, x3, x2, x1, Data.set, Data.init, Function.update_apply]
  split_ifs <;> first | assumption | fits

private def storeRegsCode {rm : ResizeMode} {N : ℕ} (rAddr : Fin N) (src : ℕ → Fin N) :
    ℕ → Code (Sig rm) .standard N
  | 0 => .skip
  | k + 1 =>
    .seq (storeRegsCode rAddr src k)
      (.seq (.op (.const rAddr k)) (.op (.store pState rfl rAddr (src k))))

private theorem storeRegsCode_not_readsWidth {rm : ResizeMode} {N : ℕ} (rAddr : Fin N)
    (src : ℕ → Fin N) (k : ℕ) : ¬(storeRegsCode (rm := rm) rAddr src k).ReadsWidth := by
  induction k with
  | zero => simp [storeRegsCode]
  | succ _ ih => simp [storeRegsCode, Op.ReadsWidth, ih]

private theorem storeRegsCode_exec {rm : ResizeMode} {N w : ℕ} {rAddr : Fin N} {src : ℕ → Fin N}
    (x : Data Port N) (k : ℕ) (hne : ∀ a < k, src a ≠ rAddr)
    (hfr : k ≤ (x.addressSpaces pState).frontier) (hfit_k : Fits w k)
    (hval : ∀ a < k, Fits (x.addressSpaces pState).width (x.regs (src a))) :
    ∃ y, ExecSame (rm := rm) w (storeRegsCode rAddr src k) x y (2 * k) ∧
      (∀ p, p ≠ pState → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces pState).width = (x.addressSpaces pState).width ∧
      (y.addressSpaces pState).frontier = (x.addressSpaces pState).frontier ∧
      (∀ a < k, (y.addressSpaces pState).mem a = x.regs (src a)) ∧
      (∀ a, k ≤ a → (y.addressSpaces pState).mem a = (x.addressSpaces pState).mem a) ∧
      (∀ reg, reg ≠ rAddr → y.regs reg = x.regs reg) := by
  induction k with
  | zero =>
    exact ⟨x, .skip ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, rfl, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, hne_p, hw₁, hf₁, hlt₁, hge₁, hreg₁⟩ := ih
      (fun a ha => hne a (Nat.lt_succ_of_lt ha)) (Nat.le_of_succ_le hfr)
      (by fits) (fun a ha => hval a (Nat.lt_succ_of_lt ha))
    have hsk : (y₁.set rAddr k).regs (src k) = x.regs (src k) := by
      rw [Data.set_regs, Function.update_of_ne (hne k (Nat.lt_succ_self k)),
        hreg₁ _ (hne k (Nat.lt_succ_self k))]
    have hfr_eq := frontier_eq_of_state hf₁ hne_p
    let y₂ := (y₁.set rAddr k).write pState k (x.regs (src k))
    have hst := CodeExecPeak.store (σ := Sig rm) (B := .standard) (w := w) (x := y₁.set rAddr k)
      (t := pState) (ht := rfl) (a := rAddr) (s := src k)
      (by simpa [Data.set, hf₁] using hfr)
      (by simpa only [Data.set_addressSpaces, hw₁, hsk] using hval k (Nat.lt_succ_self k))
    have hstep : CodeExecPeak (σ := Sig rm) w _ y₁
        (fun z pk => z = y₂ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 :=
      CodeExecPeak.seq_eq_same
        (CodeExecPeak.const (σ := Sig rm) (B := .standard) (x := y₁) (d := rAddr)
          (hfit_k.of_le (Nat.le_succ _))) (fun _ => le_rfl)
        (hst.mono (fun _ _ ⟨hz, hpk⟩ => ⟨by
          rw [hz, hsk]
          simp [y₂, Data.set],
          fun p => (hpk p).trans (hfr_eq p)⟩) le_rfl)
    refine ⟨y₂, (CodeExecPeak.seq_eq_same hy₁ (fun p => (hfr_eq p).ge) hstep).mono_bound
        (by omega),
      fun p hp => (Data.write_addressSpaces_ne _ hp _ _).trans (hne_p p hp),
      (Data.write_width ..).trans hw₁, (Data.write_frontier ..).trans hf₁,
      fun a ha => ?_, fun a ha => ?_, fun reg hreg => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · update_simp [Data.write_mem_self, Data.set] using hlt₁ a hlt
      · simp [y₂]
    · simpa [y₂, Data.set, Function.update_of_ne (show a ≠ k by omega)] using hge₁ a (by omega)
    · simpa [y₂, Data.set, Function.update_of_ne hreg] using hreg₁ reg hreg

private def hdrSrcReg (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    ℕ → Fin (r_ds + subAuxCount qTab mScr)
  | 0 => subScrReg r_ds qTab mScr hm7 0
  | u + 1 =>
    if h : u < 4 * qTab + 1 then subEnvReg r_ds qTab mScr ⟨u, h⟩
    else subScrReg r_ds qTab mScr hm7 0

private def initGrowStep (rm : ResizeMode) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr) :=
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  match rm with
  | .full =>
    .seq (.op (stdBin .add (s 2) (s 0) (subFrontierReg r_ds qTab mScr)))
      (.seq (.op (stdBin .add (s 2) (subBaseReg r_ds qTab mScr) (s 2)))
        ((growZeroCode (σ := Sig .full) pState rfl
          (s 2) (s 0) (s 3) (s 4) (s 5) (s 6)).mapSimulates .exactStandard))
  | .fixed => .skip

private def initHeaderStep (rm : ResizeMode) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr) :=
  let s0 := subScrReg r_ds qTab mScr hm7 0
  let rEnd := subEnvReg r_ds qTab mScr (Fin.natAdd (4 * qTab) 0)
  let setLen : Code (Sig rm) .standard _ := match rm with
    | .full => .op (.copy s0 rEnd)
    | .fixed => .op (stdBin .add s0 rEnd (subFrontierReg r_ds qTab mScr))
  .seq setLen (storeRegsCode (subScrReg r_ds qTab mScr hm7 1)
    (hdrSrcReg r_ds qTab mScr hm7) (hdrW qTab))

private def initShrinkStep (rm : ResizeMode) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr) :=
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  match rm with
  | .full =>
    (shrinkCode (σ := Sig .full) pState rfl
      (subFrontierReg r_ds qTab mScr) (s 0) (s 1)).mapSimulates .exactStandard
  | .fixed => .skip

/-- Instruction-count bound for `wrapInitPrefixBody` in resize mode `rm`. -/
@[expose] def initPrefixTime (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab)
    (mScr Lc Lf : ℕ) : ℕ :=
  B.buildTime Lc Lf + bankSpanTime qTab + 2 * hdrW qTab + subAuxCount qTab mScr + 2 +
    match rm with
    | .full => 5 * (hdrW qTab + B.extraWords Lc Lf) + 4 * B.scrWords Lc Lf + 13
    | .fixed => 0

/-- Table-building initialization prefix over `ThreeAddressSpaceSig (.readWrite rm)`. Expects
`(Lc, Lf, w)` in `(subLcReg, subLfReg, subWReg)` and zeroed source registers, builds `B.bank
(hdrW qTab) w Lc Lf` and its header at the front of `.state` (growing and shrinking scratch in
`.full` mode, or using the pre-allocated zeroed prefix in `.fixed` mode), and clears all auxiliary
registers to `0`. -/
def wrapInitPrefixBody (rm : ResizeMode) (r_ds : ℕ) {qTab : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .standard (r_ds + subAuxCount qTab mScr) :=
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  let scr5 : Fin 5 → Fin (r_ds + subAuxCount qTab mScr) := fun j => s ⟨j.val + 2, by omega⟩
  let rBase := subBaseReg r_ds qTab mScr
  .seq (.op (.const rBase (hdrW qTab))) <|
  .seq (Code.ofCode pState rfl
      (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (s 0)
        (subFrontierReg r_ds qTab mScr) scr5)) <|
  .seq (initGrowStep rm r_ds qTab mScr hm7) <|
  .seq (Code.ofCode pState rfl
      (buildBankCode B (subEnvReg r_ds qTab mScr) rBase (subLcReg r_ds qTab mScr)
        (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hmB))) <|
  .seq (initHeaderStep rm r_ds qTab mScr hm7) <|
  .seq (initShrinkStep rm r_ds qTab mScr hm7) <|
  Code.ofCode pState rfl (clearRangeCode r_ds (subAuxCount qTab mScr) le_rfl)

/-- `wrapInitPrefixBody` does not read the CPU word width. -/
theorem wrapInitPrefixBody_not_readsWidth (rm : ResizeMode) (r_ds : ℕ) {qTab : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) :
    ¬(wrapInitPrefixBody rm r_ds B mScr hmB).ReadsWidth := by
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  have hgz : ¬(initGrowStep rm r_ds qTab mScr hm7).ReadsWidth := by
    cases rm with
    | fixed => simp [initGrowStep]
    | full =>
      simp only [initGrowStep, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth,
        reduceCtorEq, false_or]
      exact fun h =>
        growZeroCode_not_readsWidth _ _ _ _ _ _ _ _ (Code.readsWidth_of_mapSimulates _ h)
  have hhd : ¬(initHeaderStep rm r_ds qTab mScr hm7).ReadsWidth := by
    cases rm <;> simp [initHeaderStep, Op.ReadsWidth, storeRegsCode_not_readsWidth]
  have hsh : ¬(initShrinkStep rm r_ds qTab mScr hm7).ReadsWidth := by
    cases rm with
    | fixed => simp [initShrinkStep]
    | full => exact fun h =>
        shrinkCode_not_readsWidth _ _ _ _ _ (Code.readsWidth_of_mapSimulates _ h)
  simp only [wrapInitPrefixBody, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, not_or]
  exact ⟨not_false, mt (Code.readsWidth_ofCode _ _ _).mp (bankSpanCode_not_readsWidth _ _ _ _ _ _),
    hgz, mt (Code.readsWidth_ofCode _ _ _).mp (buildBankCode_not_readsWidth _ _ _ _ _ _ _),
    hhd, hsh, mt (Code.readsWidth_ofCode _ _ _).mp (clearRangeCode_not_readsWidth _ _ _)⟩

private structure InitFrame {r_ds qTab mScr : ℕ} (w Lc Lf : ℕ)
    (x : Data Port (r_ds + subAuxCount qTab mScr)) : Prop where
  regs_fit : ∀ i, Fits w (x.regs i)
  base_eq : x.regs (subBaseReg r_ds qTab mScr) = hdrW qTab
  lc_eq : x.regs (subLcReg r_ds qTab mScr) = Lc
  lf_eq : x.regs (subLfReg r_ds qTab mScr) = Lf
  w_eq : x.regs (subWReg r_ds qTab mScr) = w
  left_eq : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0

private theorem InitFrame.of_pres {r_ds qTab mScr w Lc Lf : ℕ}
    {x y : Data Port (r_ds + subAuxCount qTab mScr)} (h : InitFrame w Lc Lf x)
    (hfit : ∀ i, Fits w (y.regs i))
    (hp : ∀ reg : Fin (r_ds + subAuxCount qTab mScr),
      reg.val < r_ds + 4 → y.regs reg = x.regs reg) :
    InitFrame w Lc Lf y :=
  ⟨hfit, (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.base_eq,
    (hp _ (Nat.lt_add_of_pos_right (by decide))).trans h.lc_eq,
    (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.lf_eq,
    (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.w_eq,
    fun i => (hp _ (Nat.lt_add_right 4 i.isLt)).trans (h.left_eq i)⟩

private theorem fits_one_of_hdrW {w qTab k : ℕ} (h : Fits w (hdrW qTab + k)) : Fits w 1 :=
  h.of_le (le_trans (Nat.le_add_left 1 (4 * qTab + 1)) (Nat.le_add_right _ _))

section InitExec

variable {rm : ResizeMode} {r_ds qTab mScr w stateWidth initFr Lc Lf : ℕ}

private theorem initGrowStep_exec (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    {x : Data Port (r_ds + subAuxCount qTab mScr)} (hfr : InitFrame w Lc Lf x)
    (hstate : x.addressSpaces pState = zeroAddressSpace stateWidth
      (match rm with | .full => initFr | .fixed => prefixLen .fixed B Lc Lf + initFr))
    (hs0 : x.regs (subScrReg r_ds qTab mScr hm7 0) = B.tableWords Lc Lf)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hfit : Fits w (match (generalizing := false) rm with
      | .full => initFr + (hdrW qTab + B.extraWords Lc Lf)
      | .fixed => hdrW qTab + B.extraWords Lc Lf)) :
    ∃ y, CodeExecPeak (σ := Sig rm) w (initGrowStep rm r_ds qTab mScr hm7) x
        (fun z pk => z = y ∧ ∀ p, pk p ≤ (y.addressSpaces p).frontier)
        (match (generalizing := false) rm with
          | .full => 5 * (hdrW qTab + B.extraWords Lc Lf) + 9 | .fixed => 0) ∧
      y.addressSpaces = Function.update x.addressSpaces pState
        (zeroAddressSpace stateWidth (initFr + (hdrW qTab + B.extraWords Lc Lf))) ∧
      InitFrame w Lc Lf y ∧ y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf := by
  cases rm with
  | fixed =>
    refine ⟨x, .skip ⟨rfl, fun _ => le_rfl⟩, funext fun p => ?_, hfr, hrFr⟩
    by_cases hp : p = pState
    · simp [hp, hstate, prefixLen, Nat.add_comm]
    · simp [Function.update_of_ne hp]
  | full =>
    dsimp only at hfit ⊢
    let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
    let tot := hdrW qTab + B.extraWords Lc Lf
    have hfit_tot : Fits w tot := hfit.of_le (Nat.le_add_left _ _)
    have h1 : Fits w 1 := fits_one_of_hdrW hfit_tot
    let x1 := x.set (s 2) (B.extraWords Lc Lf)
    let x2 := x1.set (s 2) tot
    have e1 := execPeak_stdBin (rm := .full) (x := x) (f := .add) (d := s 2) (i := s 0)
      (j := subFrontierReg r_ds qTab mScr) (v := B.extraWords Lc Lf)
      (by simp [s, hs0, hrFr, BankSpec.extraWords]) (hfit_tot.of_le (Nat.le_add_left _ _))
    have hb_ne : subBaseReg r_ds qTab mScr ≠ s 2 :=
      sub_lt5_ne_scr hm7 (Nat.add_lt_add_left (by decide) r_ds) 2
    have e2 := execPeak_stdBin (rm := .full) (x := x1) (f := .add) (d := s 2)
      (i := subBaseReg r_ds qTab mScr) (j := s 2) (v := tot)
      (by simp [x1, Data.set, Function.update_of_ne hb_ne, hfr.base_eq, tot]) hfit_tot
    have hd : [s 2, s 0, s 3, s 4, s 5, s 6].Nodup :=
      (by decide : ([2, 0, 3, 4, 5, 6] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)
    have e3 := (growZeroCode_exec (σ := Sig .full) (t := pState) (hg := rfl) (x := x2)
      (fun _ _ => by simp [x2, x1, Data.set, hstate, zeroAddressSpace]) hd h1
      (by simpa [x2, x1, Data.set, hstate, zeroAddressSpace, tot] using hfit)).mapSimulates
      .exactStandard
    rw [show x2.regs (s 2) = tot from Function.update_self ..] at e3
    let y := growZeroPost pState (s 2) (s 0) (s 3) (s 4) (s 5) (s 6) x2
    have hpres {reg : Fin (r_ds + subAuxCount qTab mScr)} (hlt : reg.val < r_ds + 5) :
        y.regs reg = x.regs reg := by
      have hn (k : Fin 7) : reg ≠ s k := sub_lt5_ne_scr hm7 hlt k
      dsimp only [y, growZeroPost, x2, x1, Data.set]
      update_simp [hn]
    have hy_fit (i) : Fits w (y.regs i) := by
      simp only [y, growZeroPost, x2, x1, Data.set, hstate, zeroAddressSpace, Function.update_apply]
      split_ifs <;> first | exact hfr.regs_fit i | fits
    exact ⟨y, CodeExecPeak.mono_bound (CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
        CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
        e3.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun p => (hpk p).le⟩) le_rfl) (by omega),
      by simp [y, growZeroPost, x2, x1, Data.set, hstate, zeroAddressSpace, tot],
      hfr.of_pres hy_fit (fun _ h => hpres (Nat.lt_succ_of_lt h)),
      (hpres (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr⟩

private theorem initBuild_exec (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x : Data Port (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hwid : w ≤ stateWidth) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf))
    (hfr : InitFrame w Lc Lf x)
    (hstate : x.addressSpaces pState =
      zeroAddressSpace stateWidth (initFr + (hdrW qTab + B.extraWords Lc Lf)))
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf) :
    ∃ y, ExecSame (rm := rm) w
        (Code.ofCode pState rfl (buildBankCode B (subEnvReg r_ds qTab mScr)
          (subBaseReg r_ds qTab mScr) (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr)
          (subWReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hmB))) x y (B.buildTime Lc Lf) ∧
      (∀ p, p ≠ pState → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces pState).width = stateWidth ∧
      (y.addressSpaces pState).frontier = initFr + (hdrW qTab + B.extraWords Lc Lf) ∧
      y.regs ∘ subEnvReg r_ds qTab mScr = (B.bank (hdrW qTab) w Lc Lf).env ∧
      (B.bank (hdrW qTab) w Lc Lf).Rep (y.addressSpaces pState).mem ∧
      (∀ a, Fits w ((y.addressSpaces pState).mem a)) ∧
      (∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (y.addressSpaces pState).mem a = 0) ∧
      y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  obtain ⟨yb, hyb, henv, hrep, hzb, houtb, _, _, _, _, hpresb⟩ :=
    buildBankCode_sub_execBounded B hmB (x := x.toWordRAMData pState) hw0 hfit_ext hprog
      hfr.base_eq hfr.lc_eq hfr.lf_eq hfr.w_eq
      (fun _ _ _ => by simp [Data.toWordRAMData, hstate, zeroAddressSpace])
  have hyb_bd := hyb.bounded ⟨hfr.regs_fit,
    fun _ => by simp [Data.toWordRAMData, hstate, zeroAddressSpace]⟩
  have hp {reg : Fin (r_ds + subAuxCount qTab mScr)} (hr : reg.val < r_ds + 5) :
      yb.regs reg = x.regs reg :=
    hpresb reg (fun u => (sub_lt5_ne_env hr u).symm) (fun j => (sub_lt5_ne_scr hmB hr j).symm)
  refine ⟨x.embedWordRAM pState yb,
    CodeExecPeak.of_execBounded (σ := Sig rm) (t := pState) rfl
      (fun _ => by simp [hstate, zeroAddressSpace, hwid]) (by simp [hstate, zeroAddressSpace])
      (fun _ => hfr.regs_fit) (fun _ _ => by simp [hstate, zeroAddressSpace]) hyb,
    fun p hne => Data.embedWordRAM_addressSpaces_ne hne x yb,
    by simp [hstate, zeroAddressSpace], by simp [hstate, zeroAddressSpace], henv,
    by simpa using hrep, fun a => by simpa using hyb_bd.2 a, fun a ha => ?_,
    (hp (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr,
    fun i => (hp (Nat.lt_add_right 5 i.isLt)).trans (hfr.left_eq i)⟩
  simp only [Data.embedWordRAM_addressSpaces_self]
  by_cases hlt' : a < hdrW qTab + B.extraWords Lc Lf
  · exact hzb a ha hlt'
  · simpa [Data.toWordRAMData, hstate, zeroAddressSpace] using houtb a (Or.inr (Nat.not_lt.mp hlt'))

private theorem initHeaderStep_exec (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    {x : Data Port (r_ds + subAuxCount qTab mScr)}
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hwid : w ≤ (x.addressSpaces pState).width)
    (hfr : hdrW qTab ≤ (x.addressSpaces pState).frontier)
    (henv : x.regs ∘ subEnvReg r_ds qTab mScr = (B.bank (hdrW qTab) w Lc Lf).env)
    (hrep : (B.bank (hdrW qTab) w Lc Lf).Rep (x.addressSpaces pState).mem)
    (hmem_fit : ∀ a, Fits w ((x.addressSpaces pState).mem a))
    (hzero : ∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (x.addressSpaces pState).mem a = 0)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hleft : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0) :
    ∃ y, ExecSame (rm := rm) w (initHeaderStep rm r_ds qTab mScr hm7) x y (1 + 2 * hdrW qTab) ∧
      (∀ p, p ≠ pState → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces pState).width = (x.addressSpaces pState).width ∧
      (y.addressSpaces pState).frontier = (x.addressSpaces pState).frontier ∧
      TabPrefixRep w (prefixLen rm B Lc Lf) (B.bank (hdrW qTab) w Lc Lf)
        (y.addressSpaces pState).mem ∧
      (∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (y.addressSpaces pState).mem a = 0) ∧
      y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  let s0 := subScrReg r_ds qTab mScr hm7 0
  let s1 := subScrReg r_ds qTab mScr hm7 1
  let rEnd := subEnvReg r_ds qTab mScr (Fin.natAdd (4 * qTab) 0)
  let len := prefixLen rm B Lc Lf
  have ⟨htw_le, hlen_le⟩ :
      hdrW qTab + B.tableWords Lc Lf ≤ len ∧ len ≤ hdrW qTab + B.extraWords Lc Lf := by
    cases rm <;> dsimp [len, prefixLen, BankSpec.extraWords] <;> omega
  have hok := B.bank_ok (hdrW qTab) w Lc Lf (hfit_ext.of_le (htw_le.trans hlen_le))
    (fun t => (hcap t).le)
  have hrEnd : x.regs rEnd = hdrW qTab + B.tableWords Lc Lf :=
    (congrFun henv (Fin.natAdd (4 * qTab) 0)).trans (TableBank.env_end _)
  have esl : ExecSame (rm := rm) w (match rm with
      | .full => .op (.copy s0 rEnd)
      | .fixed => .op (stdBin .add s0 rEnd (subFrontierReg r_ds qTab mScr)))
      x (x.set s0 len) 1 := by
    cases rm with
    | full =>
      simpa [s0, len, prefixLen, hrEnd] using
        CodeExecPeak.copy (σ := Sig .full) (B := .standard) (x := x) (d := s0) (s := rEnd)
    | fixed =>
      exact execPeak_stdBin (f := .add) (v := len)
        (by simp [hrEnd, hrFr, len, prefixLen, BankSpec.extraWords, Nat.add_assoc]) hfit_ext
  have hsrc_ne (a : ℕ) : hdrSrcReg r_ds qTab mScr hm7 a ≠ s1 := by
    cases a <;> dsimp only [hdrSrcReg] <;> try split_ifs
    · exact (subScrReg_inj hm7).ne (by decide)
    · exact (subScr_ne_env hm7 1 _).symm
    · exact (subScrReg_inj hm7).ne (by decide)
  have hsrc_env (u : Fin (4 * qTab + 1)) :
      (x.set s0 len).regs (hdrSrcReg r_ds qTab mScr hm7 (u.val + 1)) =
        (B.bank (hdrW qTab) w Lc Lf).env u := by
    simpa only [hdrSrcReg, u.isLt, ↓reduceDIte, Data.set, s0, Function.comp_apply,
      Function.update_of_ne (subScr_ne_env hm7 0 u).symm] using congrFun henv u
  have hsrc_fit (a : ℕ) (ha : a < hdrW qTab) :
      Fits w ((x.set s0 len).regs (hdrSrcReg r_ds qTab mScr hm7 a)) := by
    cases a with
    | zero => simpa [Data.set, hdrSrcReg, s0] using hfit_ext.of_le hlen_le
    | succ u =>
      have hu : u < 4 * qTab + 1 := Nat.lt_of_succ_lt_succ ha
      exact hsrc_env ⟨u, hu⟩ ▸ (B.bank (hdrW qTab) w Lc Lf).env_bounded hok ⟨u, hu⟩
  obtain ⟨y, eh, hne_p, hwy, hfy, hlty, hgey, hregy⟩ :=
    storeRegsCode_exec (rm := rm) (w := w) (rAddr := s1) (src := hdrSrcReg r_ds qTab mScr hm7)
      (x.set s0 len) (hdrW qTab) (fun a _ => hsrc_ne a) hfr
      (by fits) (fun a ha => (hsrc_fit a ha).mono hwid)
  have hreg_lt5 {reg : Fin (r_ds + subAuxCount qTab mScr)} (hr : reg.val < r_ds + 5) :
      y.regs reg = x.regs reg := by
    rw [hregy reg (sub_lt5_ne_scr hm7 hr 1), Data.set_regs,
      Function.update_of_ne (sub_lt5_ne_scr hm7 hr 0)]
  refine ⟨y, CodeExecPeak.seq_eq_same esl (fun _ => le_rfl) eh, hne_p, hwy, hfy,
    ⟨(Nat.le_add_right _ _).trans htw_le, htw_le, hok,
      by simpa [Data.set, hdrSrcReg, s0] using hlty 0 (Nat.succ_pos _),
      fun u => by rw [Nat.add_comm 1 u.val, hlty (u.val + 1) (Nat.succ_lt_succ u.isLt), hsrc_env u],
      bank_rep_preserves_outside hrep fun a ha1 _ => hgey a ha1,
      fun a _ => if ha : a < hdrW qTab then hlty a ha ▸ hsrc_fit a ha
        else hgey a (Nat.not_lt.mp ha) ▸ hmem_fit a⟩,
    fun a ha => (hgey a (le_trans (Nat.le_add_right _ _) ha)).trans (hzero a ha),
    (hreg_lt5 (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr,
    fun i => (hreg_lt5 (Nat.lt_add_right 5 i.isLt)).trans (hleft i)⟩

private theorem initShrinkStep_exec (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    {x : Data Port (r_ds + subAuxCount qTab mScr)} {st₀ : AddressSpaceStore Port}
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf))
    (hne_p : ∀ p, p ≠ pState → x.addressSpaces p = st₀ p)
    (hwid : (x.addressSpaces pState).width = stateWidth)
    (hfr : (x.addressSpaces pState).frontier = initFr + (hdrW qTab + B.extraWords Lc Lf))
    (hzero : ∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (x.addressSpaces pState).mem a = 0)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hleft : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0) :
    ∃ y, ExecSame (rm := rm) w (initShrinkStep rm r_ds qTab mScr hm7) x y
        (match rm with | .full => 4 * B.scrWords Lc Lf + 4 | .fixed => 0) ∧
      y.addressSpaces = Function.update st₀ pState
        (prependBank (fun j : Fin (prefixLen rm B Lc Lf) => (x.addressSpaces pState).mem j.val)
          (zeroAddressSpace stateWidth initFr)) ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  have hmem_ins (len : ℕ) (hlen : hdrW qTab + B.tableWords Lc Lf ≤ len) :
      (x.addressSpaces pState).mem =
        prependMem (fun j : Fin len => (x.addressSpaces pState).mem j.val) (fun _ => 0) := by
    funext a
    dsimp only [prependMem]
    split_ifs with ha
    · rfl
    · exact hzero a (hlen.trans (Nat.not_lt.mp ha))
  cases rm with
  | fixed =>
    refine ⟨x, .skip ⟨rfl, fun _ => rfl⟩, funext fun p => ?_, hleft⟩
    by_cases hp : p = pState
    · subst hp
      rw [Function.update_self]
      exact WordRAM.AddressSpace.ext hwid hfr
        (hmem_ins _ (Nat.add_le_add_left (Nat.le_add_right _ _) _))
    · simp [Function.update_of_ne hp, hne_p p hp]
  | full =>
    let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
    let rFr := subFrontierReg r_ds qTab mScr
    have hd : [rFr, s 0, s 1].Nodup := List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;> exact sub_lt5_ne_scr hm7 (Nat.add_lt_add_left (by decide) r_ds) _ h,
      (by decide : ([0, 1] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)⟩
    have hscr_le : B.scrWords Lc Lf ≤ (x.addressSpaces pState).frontier := by
      rw [hfr]
      dsimp only [BankSpec.extraWords]
      omega
    have es := (shrinkCode_exec (σ := Sig .full) (t := pState) (hs := rfl) (x := x) hd
      (fits_one_of_hdrW hfit_ext)
      (hrFr ▸ hfit_ext.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
      (hrFr ▸ hscr_le)).mapSimulates .exactStandard
    rw [hrFr] at es
    refine ⟨shrinkPost pState rFr (s 0) (s 1) x, es, funext fun p => ?_,
      fun i => by simp [shrinkPost, s, Function.update_of_ne (subScr_ne_left hm7 _ i).symm,
        hleft i]⟩
    by_cases hp : p = pState
    · subst hp
      have hfr' : initFr + (hdrW qTab + B.extraWords Lc Lf) - B.scrWords Lc Lf =
          initFr + (hdrW qTab + B.tableWords Lc Lf) := by
        dsimp only [BankSpec.extraWords]
        omega
      simp only [shrinkPost, Function.update_self, prependBank, zeroAddressSpace, prefixLen, rFr,
        hwid, hfr, hrFr, hfr']
      refine WordRAM.AddressSpace.ext rfl rfl (funext fun a => ?_)
      refine Eq.trans ?_ (congrFun (hmem_ins _ le_rfl) a)
      simp only [clear]
      split_ifs with ha
      · exact (hzero a (by omega)).symm
      · rfl
    · simp [shrinkPost, Function.update_of_ne hp, hne_p p hp]

end InitExec

/-- Execute `wrapInitPrefixBody` in either `ResizeMode` from any state with `w`-fitting registers,
zeroed `r_ds` source registers, `(Lc, Lf, w)` in `(subLcReg, subLfReg, subWReg)`, and a zero-filled
`.state` of cell width `stateWidth ≥ w` and length `initFr` (`.full`) or
`prefixLen .fixed B Lc Lf + initFr` (`.fixed`), producing `Data.init` with a relocated zero-filled
logical `.state` of width `stateWidth` and length `initFr`, and exact peak
`initFr + (hdrW qTab + B.extraWords Lc Lf)` on `.state`. -/
theorem wrapInitPrefixBody_execPeak {rm : ResizeMode}
    {r_ds qTab mScr w stateWidth initFr Lc Lf : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x₀ : Data ThreeAddressSpacePort (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hwid : w ≤ stateWidth) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit : Fits w (match rm with
      | .full => initFr + (hdrW qTab + B.extraWords Lc Lf)
      | .fixed => hdrW qTab + B.extraWords Lc Lf))
    (hregs : ∀ i, Fits w (x₀.regs i))
    (hstate : x₀.addressSpaces .state = zeroAddressSpace stateWidth
      (match (generalizing := false) rm with
        | .full => initFr | .fixed => prefixLen .fixed B Lc Lf + initFr))
    (hleft : ∀ i : Fin r_ds, x₀.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0)
    (hLc : x₀.regs (subLcReg r_ds qTab mScr) = Lc)
    (hLf : x₀.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x₀.regs (subWReg r_ds qTab mScr) = w) :
    ∃ tabMem : ℕ → ℕ,
      TabPrefixRep w (prefixLen rm B Lc Lf) (B.bank (hdrW qTab) w Lc Lf) tabMem ∧
      CodeExecPeak w (wrapInitPrefixBody rm r_ds B mScr hmB) x₀
        (fun z pk =>
          z = Data.init (Function.update x₀.addressSpaces .state
            (prependBank (fun j : Fin (prefixLen rm B Lc Lf) => tabMem j.val)
              (zeroAddressSpace stateWidth initFr))) ∧
          ∀ p, pk p = threeAddressSpacePeak
            (initFr + (hdrW qTab + B.extraWords Lc Lf))
            (x₀.addressSpaces .input).frontier
            (x₀.addressSpaces .output).frontier p)
        (initPrefixTime rm B mScr Lc Lf) := by
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  have hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf) := by
    cases rm <;> dsimp only at hfit <;> fits
  have hcap := B.cMax_mul_cap_add_one_lt_of_fits_scr
    (hfit_ext.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have hfit_hdr : Fits w (hdrW qTab) := by fits
  let x1 := x₀.set (subBaseReg r_ds qTab mScr) (hdrW qTab)
  have hfr1 : InitFrame w Lc Lf x1 := ⟨fun i => by
      by_cases hi : i = subBaseReg r_ds qTab mScr <;> simp [x1, Data.set, hi, hfit_hdr, hregs i],
    Function.update_self .., by simpa [x1, Data.set, subLcReg, subBaseReg] using hLc,
    by simpa [x1, Data.set, subLfReg, subBaseReg] using hLf,
    by simpa [x1, Data.set, subWReg, subBaseReg] using hW, fun i => by
      simp [x1, Data.set, Fin.ext_iff, subBaseReg, (Nat.lt_add_right 2 i.isLt).ne, hleft i]⟩
  obtain ⟨ys, hys, hysm, hysT, hysS, hysp⟩ := bankSpanCode_execWithin B
    (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hm7 0)
    (subFrontierReg r_ds qTab mScr) (fun j => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩)
    (bankSpan_regs_inj hm7 _ (Or.inl rfl)) (x := x1.toWordRAMData pState) hfr1.lc_eq hfr1.lf_eq
    hw0 hcap (hfit_ext.of_le ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  have hys_bd := hys.bounded ⟨hfr1.regs_fit,
    fun _ => by simp [x1, Data.toWordRAMData, Data.set, hstate, zeroAddressSpace]⟩
  let x2 := x1.embedWordRAM pState ys
  have has2 : x2.addressSpaces = x₀.addressSpaces := embedWordRAM_state_eq_of_mem x1 hysm
  have hfr2 : InitFrame w Lc Lf x2 := hfr1.of_pres hys_bd.1 fun reg hr =>
    hysp reg (sub_lt5_ne_scr hm7 (by omega) 0) (Fin.ne_of_val_ne (Nat.ne_of_lt hr))
      (fun j => (sub_lt5_ne_scr hm7 (by omega) ⟨j.val + 2, by omega⟩).symm)
  obtain ⟨x3, eg, has3, hfr3, hrFr3⟩ := initGrowStep_exec (rm := rm) (initFr := initFr) B hm7 hfr2
    ((congrFun has2 pState).trans hstate) hysT hysS hfit
  obtain ⟨x4, eb, hne4, hw4, hf4, henv4, hrep4, hmf4, hz4, hrFr4, hleft4⟩ :=
    initBuild_exec (rm := rm) (initFr := initFr) B hmB hw0 hwid hprog hfit_ext hfr3
      (by simp [has3]) hrFr3
  obtain ⟨x5, eh, hne5, hw5, hf5, htab, hz5, hrFr5, hleft5⟩ :=
    initHeaderStep_exec (rm := rm) B hm7 hfit_ext hcap (hw4.symm ▸ hwid)
      (hf4 ▸ (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) henv4 hrep4 hmf4 hz4 hrFr4 hleft4
  have hne5' (p : Port) (hp : p ≠ pState) : x5.addressSpaces p = x₀.addressSpaces p := by
    rw [hne5 p hp, hne4 p hp, has3, Function.update_of_ne hp, has2]
  obtain ⟨x6, esh, has6, hleft6⟩ := initShrinkStep_exec (rm := rm) B hm7
    (st₀ := x₀.addressSpaces) hfit_ext hne5' (hw5.trans hw4) (hf5.trans hf4) hz5 hrFr5 hleft5
  obtain ⟨x7, eclr, has7, hp7, hz7⟩ :=
    execPeak_clearRange (rm := rm) (w := w) r_ds (subAuxCount qTab mScr) le_rfl x6
  have hx7 : x7 = Data.init _ :=
    Data.ext (funext (Fin.addCases (fun i => (hp7 _ (Or.inl i.isLt)).trans (hleft6 i))
      (fun j => hz7 _ (Nat.le_add_right r_ds j.val) (Nat.add_lt_add_left j.isLt r_ds))))
      (has7.trans has6)
  refine ⟨(x5.addressSpaces pState).mem, htab, CodeExecPeak.mono_bound
    (CodeExecPeak.seq_eq_same (CodeExecPeak.const hfit_hdr) (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same (CodeExecPeak.of_execWithin_regOnly (σ := Sig rm) (t := pState) rfl
        (bankSpanCode_isRegOnly B _ _ _ _ _) hys) (fun _ => by simp) <|
      CodeExecPeak.seq_eq_le eg <|
      CodeExecPeak.seq_eq_same eb
        (fun p => (frontier_eq_of_state (by simp [has3, hf4, zeroAddressSpace]) hne4 p).ge) <|
      CodeExecPeak.seq_eq_same eh (fun p => (frontier_eq_of_state hf5 hne5 p).ge) <|
      CodeExecPeak.seq_eq esh <|
        eclr.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz.trans hx7, fun p => by
          simp only [hp p]
          rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
          · cases rm <;> simp [hf5, hf4, has6, prependBank, zeroAddressSpace, prefixLen,
              threeAddressSpacePeak, BankSpec.extraWords]
          · simp [hne5' pIn (fun h => nomatch h), has6, threeAddressSpacePeak]
          · simp [hne5' pOut (fun h => nomatch h), has6, threeAddressSpacePeak]⟩) le_rfl) ?_⟩
  cases rm <;> dsimp only [initPrefixTime] <;> omega

/-! ## Non-vacuity examples -/

section Examples

private def exBank : BankSpec 1 where
  cMax := 2
  hc2 := le_rfl
  rSplit := 1
  w₀ := 2
  hr1 := le_rfl
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := Fin.forall_fin_one.mpr (by decide)
  subOps := fun _ _ _ => 1
  nRegs := fun _ => 1
  prog := fun _ => [.op (.const 0 1), .halt 0]
  hnw := fun _ ⟨_, hw, hr⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact hr
  hrun := fun _ k _ => by
    have hf : Fits (2 * (k + 1)) 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
    refine ⟨2, ?_, WordRAM.Executes.of_run (fuel := 2) ?_⟩
    · exact (Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * (k + 1) by omega))
    · simp [WordRAM.run, WordRAM.step, WordRAM.State.init, WordRAM.Op.eval, WordRAM.Data.put, hf,
        WordRAM.Data.set]

private def exFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 1]
  friendly := Fin.elim0
  compat_ok := Fin.forall_fin_one.mpr ⟨2, le_rfl, 1, exBank.prog 0, exBank.hnw 0, exBank.hrun 0⟩
  friendly_ok := fun j => j.elim0

private def exLower : MixedSubLower exFamily 1 LookupEmitter.wordAligned.nScr
    LookupEmitter.wordAligned.cost 0 2 where
  B := exBank
  emitOp env _ rk rx dst scr :=
    LookupEmitter.wordAligned.emit (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩))
      (env (Fin.natAdd 4 0)) rk rx dst scr
  hnw _ _ _ _ _ _ := LookupEmitter.wordAligned.not_readsWidth _ _ _ _ _ _
  hstep bank env i rk rx dst scr d v hops hcaps hok hrep _ hscr hdis hbd henv hv := by
    fin_cases i
    dsimp only [exFamily, MixedOpFamily.toBasis, extendBitOps] at hv
    split_ifs at hv with hc
    obtain ⟨hcap_ok, hlt⟩ := hc
    have hv1 : 1 = v := Option.some.inj hv
    subst hv1
    have hk : d.regs rk ≤ bank.caps 0 := by
      rw [hcaps]
      exact of_decide_eq_true hcap_ok
    obtain ⟨hw, hlok, hnum, hcw⟩ := hok.2 0
    have hlay : d.regs ∘ (fun j : Fin 4 => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) =
        tableLayoutWords (bank.layouts 0) := funext fun j =>
      (congrFun henv _).trans (by simpa using bank.env_layout 0 j)
    have hfr : d.regs (env (Fin.natAdd 4 0)) = bank.tableEnd :=
      (congrFun henv _).trans bank.env_end
    obtain ⟨y, hy, hm, hdst, hpres⟩ := LookupEmitter.wordAligned.execBounded _ _ rk rx dst scr
      (bank.layouts 0) (bank.caps 0) (d.regs rk) ⟨d.regs rx, hlt⟩ d hscr
      (fun j => match hdis j with | ⟨h1, h2, h3, h4⟩ => ⟨h4 _, h1, h2, h3, fun _ => h4 _⟩)
      hbd hlay hw (hfr ▸ hlok) hnum hcw hk rfl rfl
    refine ⟨y, hfr ▸ hy, hm, hdst.trans ((hrep 0 (d.regs rk) ⟨d.regs rx, hlt⟩ hk).trans ?_), hpres⟩
    simp [hops, exBank]

private example :
    let mScr := max exBank.buildScr LookupEmitter.wordAligned.nScr
    let len := prefixLen .full exBank 1 0
    let inp := WordRAM.AddressSpace.ofList 8 [9]
    let st₀ := callStore (zeroAddressSpace 8 2) (appendWords inp [1, 0, 8]) 8 0
    let c : Code (Sig .full) (exFamily.toBasis .standard none none) 2 :=
      .seq (.op (.addressSpaceLen 0 .input))
        (.seq (.op (.alu (.inr (Fin.castAdd 0 (0 : Fin 1))) 1 ![0, 1]))
          (.op (.store .state rfl 0 1)))
    let prog := Code.seq (loadInitParamsCode .full 2 1 mScr)
      (.seq (wrapInitPrefixBody .full 2 exBank mScr (le_max_left _ _))
        (compileMixedCodeReloc (le_max_right _ _) exLower.emitOp 3 c))
    ¬prog.ReadsWidth ∧
      CodeExecPeak 8 prog (Data.init st₀)
        (fun z pk => (dropBank len (z.addressSpaces .state)).mem 1 = 1 ∧
          ∀ p, pk p ≤ threeAddressSpacePeak (2 + (hdrW 1 + exBank.extraWords 1 0)) 4 0 p)
        (8 + (initPrefixTime .full exBank mScr 1 0 +
          relocStepFactor 1 LookupEmitter.wordAligned.nScr
            LookupEmitter.wordAligned.cost * 3)) := by
  intro mScr len inp st₀ c prog
  obtain ⟨y, hy, has, hregs, hLc, hLf, hW, hleft⟩ :=
    loadInitParamsCode_execPeak (rm := .full) (r_ds := 2) (qTab := 1) (mScr := mScr)
      (st := st₀) (inp := inp) rfl (by decide) (by decide) (by decide)
  obtain ⟨tabMem, htab, hw⟩ := wrapInitPrefixBody_execPeak (rm := .full) (initFr := 2)
    exBank (le_max_left _ _) (by decide) le_rfl (Fin.forall_fin_one.mpr (by decide)) (by decide)
    hregs (by simp [has, st₀, callStore, threeAddressSpaceStore, packDSStore]) hleft hLc hLf hW
  let s := callStore (zeroAddressSpace 8 2) inp 8 0
  let u1 := (Data.init (r := 2) s).set 0 1
  let u2 := u1.set 1 1
  let u3 := u2.write pState 1 1
  have hc : CodeExecPeak (σ := Sig .full) 8 (capMixedCode 1 0 c) (Data.init s)
      (fun z pk => z = u3 ∧ ∀ p, pk p = (s p).frontier) 3 :=
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.addressSpaceLen (x := Data.init s) (d := 0) (t := pIn) (by decide))
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.op (y := u2) (by
        simp [Op.eval, exFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, u1, u2, s,
          callStore, threeAddressSpaceStore, packDSStore, inp, WordRAM.AddressSpace.ofList,
          Data.set, Data.init, Data.put, Fits]) ⟨rfl, fun _ => rfl⟩) (fun _ => le_rfl) <|
    CodeExecPeak.store (x := u2) (t := pState) (ht := rfl) (a := 0) (s := 1)
      (by decide) (by decide)
  have hcomp := compileMixedCodeReloc_execPeak (rm := .full) exLower
    (le_max_right exBank.buildScr _) [1, 0, 8]
    rfl rfl (by decide) htab (S_peak := 2) (by decide)
    (fun _ => fits_zero 8) le_rfl
    (fun _ => by decide) hc (fun _ _ h => (h.2 .state).le)
  have hmid : Function.update y.addressSpaces pState
      (prependBank (fun j : Fin len => tabMem j.val) (zeroAddressSpace 8 2)) =
        relocStore len tabMem [1, 0, 8] s := by
    rw [has]
    funext p
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp [st₀, s, relocStore, callStore, threeAddressSpaceStore, packDSStore]
  rw [relocEmb_init, ← hmid] at hcomp
  refine ⟨?_, CodeExecPeak.seq_eq_same hy (fun p => by simp [has, Data.init]) <|
    CodeExecPeak.seq_eq hw (hcomp.mono ?_ le_rfl)⟩
  · simp only [prog, Code.readsWidth_seq, not_or]
    exact ⟨loadInitParamsCode_not_readsWidth _ _ _ _,
      wrapInitPrefixBody_not_readsWidth _ _ _ _ _,
      compileMixedCodeReloc_not_readsWidth _ exLower.hnw 3 (by
        simp [c, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps])⟩
  · rintro _ pk₂ ⟨_, pk, rfl, ⟨rfl, hpk⟩, hpk₂⟩
    refine ⟨by simp [len, u3, u2, u1, Data.write, Data.set, Data.setAddressSpace], fun p => ?_⟩
    have h2 := hpk₂ p
    rw [hpk p] at h2
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp only [has, st₀, s, callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
        appendWords, inp, WordRAM.AddressSpace.ofList, threeAddressSpacePeak, List.length_cons,
        List.length_nil, prefixLen, BankSpec.extraWords] at h2 ⊢ <;> omega

private example :
    let mScr := max exBank.buildScr LookupEmitter.wordAligned.nScr
    let len := prefixLen .fixed exBank 0 0
    let inp := WordRAM.AddressSpace.ofList 8 [5]
    let st₀ := callStore (zeroAddressSpace 10 (len + 1)) (appendWords inp [0, 0, 8]) 8 0
    let initProg := Code.seq (loadInitParamsCode .fixed 2 1 mScr)
      (wrapInitPrefixBody .fixed 2 exBank mScr (le_max_left _ _))
    let s := callStore (zeroAddressSpace 10 1) inp 8 0
    let c : Code (Sig .fixed) (exFamily.toBasis .standard none none) 2 :=
      .seq (.op (.alu (.inr (Fin.castAdd 0 (0 : Fin 1))) 0 ![0, 1])) (.rand 1 0)
    ∃ tabMem,
      CodeExecPeak 8 initProg (Data.init st₀)
        (fun z pk =>
          z = Data.init (Function.update st₀ .state
            (prependBank (fun j : Fin len => tabMem j.val) (zeroAddressSpace 10 1))) ∧
          ∀ p, pk p = threeAddressSpacePeak (1 + (hdrW 1 + exBank.extraWords 0 0)) 4 0 p)
        (8 + initPrefixTime .fixed exBank mScr 0 0) ∧
      TabPrefixRep 8 len (exBank.bank (hdrW 1) 8 0 0) tabMem ∧
      let y0 := (Data.init (r := 2) s).set 0 1
      let μ := (Cslib.ProbComp.unifFin 1).eval.map fun k => y0.set 1 k.val
      CodeExecDist 8 (compileMixedCodeReloc (le_max_right _ _) exLower.emitOp 0 c)
        (Data.init (callStore
          (prependBank (fun j : Fin len => tabMem j.val) (zeroAddressSpace 10 1)) inp 8 0))
        (fun p => threeAddressSpacePeak 1 1 0 p + threeAddressSpacePeak len 0 0 p)
        ((relocStepFactor 1 LookupEmitter.wordAligned.nScr LookupEmitter.wordAligned.cost : ℝ≥0∞) *
          ((1 : ℕ) + 1))
        (μ.map (relocEmb 1 mScr len tabMem [])) := by
  intro mScr len inp st₀ initProg s c
  obtain ⟨y, hy, has, hregs, hLc, hLf, hW, hleft⟩ :=
    loadInitParamsCode_execPeak (rm := .fixed) (r_ds := 2) (qTab := 1) (mScr := mScr)
      (st := st₀) (inp := inp) rfl (by decide) (by decide) (by decide)
  obtain ⟨tabMem, htab, hw⟩ := wrapInitPrefixBody_execPeak (rm := .fixed) (stateWidth := 10)
    (initFr := 1) exBank (le_max_left _ _) (by decide) (by decide)
    (Fin.forall_fin_one.mpr (by decide)) (by decide)
    hregs (by simp [has, st₀, len, callStore, threeAddressSpaceStore, packDSStore]) hleft hLc hLf hW
  have hinit := CodeExecPeak.seq_eq_same hy (fun p => by simp [has, Data.init]) (has ▸ hw)
  have hinp : inp.Bounded := by simp [inp, Fits]
  let y0 := (Data.init (r := 2) s).set 0 1
  have halu : CodeExecPeak (σ := Sig .fixed) 8
      (.op (.alu (B := exFamily.toBasis .standard (some 0) (some 0))
        (.inr (Fin.castAdd 0 (0 : Fin 1))) 0 ![0, 1]))
      (Data.init s) (fun z pk => z = y0 ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 1 0 p) 1 :=
    .op (by simp [Op.eval, exFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, Data.init,
      Data.put, y0, Fits]) ⟨rfl, fun p => by rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl⟩
  have hrand : CodeExecDist (σ := Sig .fixed) (B := exFamily.toBasis .standard (some 0) (some 0)) 8
      (.rand 1 0) y0 (threeAddressSpacePeak 1 1 0) 1
      ((Cslib.ProbComp.unifFin 1).eval.map fun k => y0.set 1 k.val) :=
    CodeExecDist.rand (fun p => by rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl) (by decide)
  have hdist := compileMixedCodeReloc_execDist (rm := .fixed) (Lc := 0) (Lf := 0) (c := c)
    (x := Data.init s) exLower (le_max_right exBank.buildScr _) []
    rfl rfl (by decide) htab (by decide : Fits 8 (threeAddressSpacePeak 1 1 0 .state + len))
    (fun _ => fits_zero 8) (by decide)
    (fun h => by simp at h) ((CodeExecDist.of_codeExecPeak halu).seq_pure hrand)
  rw [relocEmb_init] at hdist
  have hst_eq : relocStore len tabMem [] s =
      callStore (prependBank (fun j : Fin len => tabMem j.val) (zeroAddressSpace 10 1)) inp 8 0 :=
    by simp [relocStore, s, callStore, threeAddressSpaceStore, packDSStore, appendWords_nil hinp.2]
  exact ⟨tabMem, hinit, htab, hst_eq ▸ hdist⟩

end Examples

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace
