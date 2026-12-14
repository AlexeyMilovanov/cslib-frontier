/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Adapter

/-!
# Composable subroutine call lowering

This module lowers a flat callee program `Cslib.WordRAM.AddressSpace.Program σ_c B r_c` into a
caller program over signature `σ_p`, basis `B`, and `r_p` registers using per-port virtual address
space adapters from `CslibFrontier.Computability.WordRAM.AddressSpace.Adapter`.

Non-interference (`Cslib.WordRAM.AddressSpace.AdaptersValid`) is stated semantically over owned
index sets on shared backing address spaces rather than forcing distinct backing indices. A caller
can therefore carve multiple disjoint writable fixed slices and a disjoint resizable tail slice out
of a single caller address space while also permitting unrestricted aliasing among read-only
adapters. Simulation soundness (`Cslib.WordRAM.AddressSpace.compileCall_sound`) composes directly in
`Cslib.WordRAM.AddressSpace.DemonicHaltsPeak`, preserving `Cslib.WordRAM.AddressSpace.CallFrame`
(including `AddressSpace.Bounded`) and tight per-address-space peak frontiers via
`Cslib.WordRAM.AddressSpace.CallPeak`.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec` and `Cslib.WordRAM.Resizable`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.AdaptersValid`: injectivity, register, scratch, and parameter
  disjointness, and disjointness of every writable adapter's owned region from all other adapters on
  the same address space (including read-only ones; read-only adapters may freely overlap).
* `Cslib.WordRAM.AddressSpace.CallFrame`: whole-call preservation relation on caller registers,
  untouched address spaces, cell widths, boundedness, non-resizable frontiers, and cells outside
  writable adapter regions.
* `Cslib.WordRAM.AddressSpace.CallPeak`: whole-call caller peak-frontier summary relating callee
  peaks and virtual frontier deltas to caller peaks.
* `Cslib.WordRAM.AddressSpace.compiledInstrWidth`: flat instruction width emitted for a single
  callee instruction under a given adapter family and register map.
* `Cslib.WordRAM.AddressSpace.compileCall`: flat subroutine lowering that clears the mapped callee
  register bank to `0`, expands each instruction via its adapter at cumulative offsets, appends a
  trailing self-loop trap for out-of-bounds control flow, and redirects `Instr.halt` to the exit
  address.

## Main results

* `Cslib.WordRAM.AddressSpace.length_compileCall`: exact instruction count emitted by `compileCall`,
  independent of `entryPc`.
* `Cslib.WordRAM.AddressSpace.compileCall_sound`: `DemonicHaltsPeak`-to-`DemonicHaltsPeak`
  simulation of a callee inside an enclosing caller program within
  `r_c + dilation * bound + contBound` steps, establishing the callee postcondition on final adapter
  views together with `CallFrame` and `CallPeak`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

/-! ## Call validity, frame preservation, and peak summary -/

/-- Well-formedness and region-disjointness side conditions for compiling a subroutine call with
`adapters` and `regMap` from initial caller register file `initRegs`. Read-only adapters may alias
arbitrarily; distinct adapters sharing a backing address space must own disjoint cell indices
whenever at least one is writable. -/
structure AdaptersValid {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (initRegs : Fin r_p → ℕ) : Prop where
  /-- Distinct callee registers occupy distinct caller registers. -/
  regMap_inj : Function.Injective regMap
  /-- Mapped callee registers do not collide with any adapter's scratch set. -/
  scratch_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).scratch
  /-- Mapped callee registers do not collide with any adapter's parameter registers. -/
  param_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).paramRegs
  /-- Adapter scratch sets do not overwrite any adapter's parameter registers. -/
  param_disjoint_scratch : ∀ i j {r}, r ∈ (adapters i).paramRegs → r ∉ (adapters j).scratch
  /-- Writable adapters are index-disjoint from all other adapters targeting the same address space.
  -/
  region_disjoint : ∀ i j, i ≠ j → (σ_c i).canWrite = true →
    (adapters i).target = (adapters j).target →
    ∀ idx, ¬ ((adapters i).owns initRegs idx ∧ (adapters j).owns initRegs idx)

/-- Whole-call frame preservation relating caller machine data `x` on entry to `y` on exit. -/
structure CallFrame {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (x y : Data ι_p r_p) : Prop where
  /-- Caller registers outside `Set.range regMap` and all adapter scratch sets are unchanged. -/
  regs_eq : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r
  /-- Caller address spaces not targeted by any writable adapter are completely unchanged. -/
  untouched_addressSpaces : ∀ t, (∀ i, (σ_c i).canWrite = true → (adapters i).target ≠ t) →
    y.addressSpaces t = x.addressSpaces t
  /-- Every caller address space retains its initial cell width. -/
  width_eq : ∀ t, (y.addressSpaces t).width = (x.addressSpaces t).width
  /-- Every caller address space remains bounded when it starts bounded. -/
  bounded : ∀ t, (x.addressSpaces t).Bounded → (y.addressSpaces t).Bounded
  /-- Every caller address space without a resizable adapter retains its initial frontier. -/
  frontier_eq : ∀ t,
    (∀ i, (adapters i).target = t → (σ_c i).canGrow = false ∧ (σ_c i).canShrink = false) →
    (y.addressSpaces t).frontier = (x.addressSpaces t).frontier
  /-- Cells outside every writable adapter's owned region on `t` retain their initial values. -/
  unowned_mem_eq : ∀ t idx,
    (∀ i, (σ_c i).canWrite = true → (adapters i).target = t → ¬ (adapters i).owns x.regs idx) →
    (y.addressSpaces t).mem idx = (x.addressSpaces t).mem idx

/-- Whole-call caller peak-frontier summary relating entry state `x`, exit state `y`, callee peak
frontiers `calleePeak`, and caller peak frontiers `callPeak`. -/
structure CallPeak {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
    (x y : Data ι_p r_p) (calleePeak : ι_c → ℕ) (callPeak : ι_p → ℕ) : Prop where
  /-- Each caller address space's call peak bounds both its entry frontier and its exit frontier. -/
  bounds : ∀ t,
    (x.addressSpaces t).frontier ≤ callPeak t ∧ (y.addressSpaces t).frontier ≤ callPeak t
  /-- Each caller address space lacking any growable adapter keeps its entry frontier as its peak.
  -/
  nonGrow_eq : ∀ t, (∀ i, (adapters i).target = t → (σ_c i).canGrow = false) →
    callPeak t = (x.addressSpaces t).frontier
  /-- When `i` is the sole resizable adapter targeting `t`, caller peak growth is bounded by `i`'s
  virtual peak increment above entry. -/
  unique_peak_le : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    callPeak t ≤ (x.addressSpaces t).frontier + (calleePeak i - ((adapters i).view x).frontier)
  /-- When `i` is the sole resizable adapter targeting `t`, the net caller frontier change equals
  `i`'s net virtual frontier change. -/
  unique_frontier_delta : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    (y.addressSpaces t).frontier + ((adapters i).view x).frontier =
      (x.addressSpaces t).frontier + ((adapters i).view y).frontier

/-! ## Flat call lowering -/

/-- Exact number of flat caller instructions emitted for a single callee instruction under
`adapters` and `regMap`. -/
@[expose] def compiledInstrWidth {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p) :
    Instr σ_c B r_c → ℕ
  | .op (.load d t a) => ((adapters t).load (regMap d) (regMap a)).size
  | .op (.store t ht a s) => ((adapters t).store ht (regMap a) (regMap s)).size
  | .op (.shrink t ht) => ((adapters t).shrink ht).size
  | .op (.addressSpaceLen d t) => ((adapters t).addressSpaceLen (regMap d)).size
  | .op (.addressSpaceWidth d t) => ((adapters t).addressSpaceWidth (regMap d)).size
  | .grow d t ht => ((adapters t).grow (regMap d) ht).size
  | _ => 1

section Lowering

variable {ι_c ι_p : Type*} {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis}
  {r_c r_p : ℕ}

private def clearRegs (regMap : Fin r_c → Fin r_p) : Program σ_p B r_p :=
  (List.finRange r_c).map fun i => .op (.const (regMap i) 0)

private def offsetAt (widths : List ℕ) (k : ℕ) : ℕ :=
  (widths.take k).sum

private theorem offsetAt_succ {α : Type*} (w : α → ℕ) {l : List α} {k : ℕ} {a : α}
    (hk : l[k]? = some a) :
    offsetAt (l.map w) (k + 1) = offsetAt (l.map w) k + w a := by
  simp [offsetAt, List.take_add_one, hk]

variable [DecidableEq ι_p] (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
variable (regMap : Fin r_c → Fin r_p) (targetPc : ℕ → ℕ) (exitPc : ℕ)

private def lowerInstr (slotPc : ℕ) : Instr σ_c B r_c → Program σ_p B r_p
  | .op (.const d v) => [.op (.const (regMap d) v)]
  | .op (.copy d s) => [.op (.copy (regMap d) (regMap s))]
  | .op (.alu f d args) => [.op (.alu f (regMap d) (regMap ∘ args))]
  | .op (.load d t a) => ((adapters t).load (regMap d) (regMap a)).assemble slotPc
  | .op (.store t ht a s) => ((adapters t).store ht (regMap a) (regMap s)).assemble slotPc
  | .op (.shrink t ht) => ((adapters t).shrink ht).assemble slotPc
  | .op (.addressSpaceLen d t) => ((adapters t).addressSpaceLen (regMap d)).assemble slotPc
  | .op (.addressSpaceWidth d t) => ((adapters t).addressSpaceWidth (regMap d)).assemble slotPc
  | .grow d t ht => ((adapters t).grow (regMap d) ht).assemble slotPc
  | .jump target => [.jump (targetPc target)]
  | .branch (.eq i j) target => [.branch (.eq (regMap i) (regMap j)) (targetPc target)]
  | .branch (.lt i j) target => [.branch (.lt (regMap i) (regMap j)) (targetPc target)]
  | .halt => [.jump exitPc]
  | .rand dst src => [.rand (regMap dst) (regMap src)]

private theorem length_lowerInstr (slotPc : ℕ) (instr : Instr σ_c B r_c) :
    (lowerInstr adapters regMap targetPc exitPc slotPc instr).length =
      compiledInstrWidth adapters regMap instr := by
  rcases instr with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _) | _ | _ <;>
    simp [lowerInstr, compiledInstrWidth]

private def lowerBody : ℕ → Program σ_c B r_c → Program σ_p B r_p
  | _, [] => []
  | curPc, instr :: rest =>
    lowerInstr adapters regMap targetPc exitPc curPc instr ++
      lowerBody (curPc + compiledInstrWidth adapters regMap instr) rest

private theorem length_lowerBody (curPc : ℕ) (l : Program σ_c B r_c) :
    (lowerBody adapters regMap targetPc exitPc curPc l).length =
      (l.map (compiledInstrWidth adapters regMap)).sum := by
  induction l generalizing curPc with
  | nil => rfl
  | cons instr rest ih =>
    simp [lowerBody, length_lowerInstr, ih]

private theorem contains_lowerBody (curPc k : ℕ) {l : Program σ_c B r_c} {instr : Instr σ_c B r_c}
    (hk : l[k]? = some instr) :
    Cslib.Program.Contains (lowerBody adapters regMap targetPc exitPc curPc l)
      (offsetAt (l.map (compiledInstrWidth adapters regMap)) k)
      (lowerInstr adapters regMap targetPc exitPc
        (curPc + offsetAt (l.map (compiledInstrWidth adapters regMap)) k) instr) := by
  induction l generalizing curPc k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      cases hk
      exact ⟨[], lowerBody adapters regMap targetPc exitPc
        (curPc + compiledInstrWidth adapters regMap instr) tl, by simp [lowerBody, offsetAt], rfl⟩
    | succ k =>
      obtain ⟨pre, post, hsplit, hlen⟩ := ih (curPc + compiledInstrWidth adapters regMap hd) k hk
      exact ⟨lowerInstr adapters regMap targetPc exitPc curPc hd ++ pre, post,
        by simp only [lowerBody, hsplit, List.append_assoc, List.map_cons, offsetAt,
          List.take_succ_cons, List.sum_cons, Nat.add_assoc],
        by simp [length_lowerInstr, hlen, offsetAt]⟩

end Lowering

/-- Compile callee program `callee` for inline execution at `entryPc` in a caller program. Emits a
prologue clearing `regMap 0, ..., regMap (r_c - 1)` to `0`, lowers each instruction using
`adapters`, relocates in-range jumps and branches via cumulative instruction offsets, and rewrites
`Instr.halt` to jump to `entryPc + (compileCall adapters regMap callee entryPc).length`.
Out-of-bounds targets, empty callees, and fall-through past the final instruction redirect to a
trailing self-loop `.jump faultPc` placed one slot before the exit address so they diverge instead
of entering the caller continuation. -/
def compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) : Program σ_p B r_p :=
  let widths := callee.map (compiledInstrWidth adapters regMap)
  let bodyPc := entryPc + r_c
  let faultPc := bodyPc + widths.sum
  let exitPc := faultPc + 1
  let targetPc k := if k < callee.length then bodyPc + offsetAt widths k else faultPc
  clearRegs regMap ++ lowerBody adapters regMap targetPc exitPc bodyPc callee ++ [.jump faultPc]

/-- Exact instruction count emitted by `compileCall`, matching the exit offset of
`compileCall_sound` and independent of `entryPc`. -/
theorem length_compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) :
    (compileCall adapters regMap callee entryPc).length =
      r_c + (callee.map (compiledInstrWidth adapters regMap)).sum + 1 := by
  simp [compileCall, clearRegs, length_lowerBody, Nat.add_assoc]

/-! ## Simulation soundness -/

private theorem contains_trans {α : Type*} {p q r : List α} {a b : ℕ}
    (hpq : Cslib.Program.Contains p a q) (hqr : Cslib.Program.Contains q b r) :
    Cslib.Program.Contains p (a + b) r := by
  obtain ⟨p₁, p₂, rfl, rfl⟩ := hpq
  obtain ⟨q₁, q₂, rfl, rfl⟩ := hqr
  exact ⟨p₁ ++ q₁, q₂ ++ p₂, by simp [List.append_assoc], by simp⟩

private theorem demonicHaltsPeak_pc_lt {ι : Type*} [DecidableEq ι] {w bound : ℕ}
    {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ} {p : Program σ B r} {s : State ι r}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} (h : DemonicHaltsPeak w p s post bound) :
    s.pc < p.length := by
  cases h with
  | halt hpc | op hpc | grow hpc | jump hpc | branch hpc =>
    exact (List.getElem?_eq_some_iff.mp hpc).1

private theorem eq_max_of_other {ι_p : Type*} {x y : AddressSpaceStore ι_p} {k : ι_p} {pk : ι_p → ℕ}
    (hother : ∀ t, t ≠ k → y t = x t) (hpk : ∀ t, pk t = (x t).frontier)
    (hle : (y k).frontier ≤ (x k).frontier) (t : ι_p) :
    pk t = max (x t).frontier (y t).frontier := by
  rcases eq_or_ne t k with rfl | hne
  · exact (hpk t).trans (Nat.max_eq_left hle).symm
  · rw [hpk t, hother t hne, Nat.max_self]

section SimHelpers

variable {ι_c ι_p : Type*} [DecidableEq ι_p] {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p}
variable {B : Basis} {r_c r_p w : ℕ}
variable {adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p} {regMap : Fin r_c → Fin r_p}

private theorem headroom_now [DecidableEq ι_c] {bound : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) {callee : Program σ_c B r_c}
    {s : State ι_c r_c} {regs : Fin r_p → ℕ} {post : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    (h : DemonicHaltsPeak w callee s
      (fun fin peak => post fin peak ∧ ∀ i, (adapters i).headroom w regs (peak i)) bound)
    (i : ι_c) : (adapters i).headroom w regs (s.data.addressSpaces i).frontier := by
  obtain ⟨_, peak, ⟨-, hh⟩, hle⟩ := h.le_peak.exists_post
  exact (adapters i).headroom_mono (hle i).1 (hh i)

private theorem callFrame_refl (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
    (regMap : Fin r_c → Fin r_p) (x : Data ι_p r_p) : CallFrame adapters regMap x x :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem callPeak_refl (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
    (x : Data ι_p r_p) :
    CallPeak adapters x x (fun i => ((adapters i).view x).frontier)
      (fun t => (x.addressSpaces t).frontier) :=
  ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, fun _ _ => Nat.le_add_right _ _, fun _ _ => rfl⟩

private theorem callPeak_of_eq {x y z : Data ι_p r_p} {cp₁ cp₂ : ι_c → ℕ} {pk₂ : ι_p → ℕ}
    (hstore : y.addressSpaces = x.addressSpaces)
    (hviews : (fun j => (adapters j).view y) = fun j => (adapters j).view x)
    (hcp : ∀ j, cp₂ j ≤ cp₁ j) (h₂ : CallPeak adapters y z cp₂ pk₂) :
    CallPeak adapters x z cp₁ pk₂ := by
  have hvi j : ((adapters j).view y).frontier = ((adapters j).view x).frontier := by
    rw [congrFun hviews j]
  refine ⟨fun t => by simpa [hstore] using h₂.bounds t,
    fun t hng => by simpa [hstore] using h₂.nonGrow_eq t hng, fun {t i} ht huniq => ?_,
    fun {t i} ht huniq => by simpa [hstore, hvi i] using h₂.unique_frontier_delta ht huniq⟩
  have h1 := h₂.unique_peak_le ht huniq
  have h2 := hcp i
  rw [hstore, hvi i] at h1
  omega

private theorem callPeak_step {k : ι_c} {x y z : Data ι_p r_p} {cp₂ : ι_c → ℕ} {pk₁ pk₂ : ι_p → ℕ}
    (hother_t : ∀ t, t ≠ (adapters k).target → y.addressSpaces t = x.addressSpaces t)
    (hother_v : ∀ j, j ≠ k → (adapters j).view y = (adapters j).view x)
    (hdelta : (y.addressSpaces (adapters k).target).frontier + ((adapters k).view x).frontier =
      (x.addressSpaces (adapters k).target).frontier + ((adapters k).view y).frontier)
    (hpk₁ : ∀ t, pk₁ t = max (x.addressSpaces t).frontier (y.addressSpaces t).frontier)
    (hgrow : (x.addressSpaces (adapters k).target).frontier <
      (y.addressSpaces (adapters k).target).frontier → (σ_c k).canGrow = true)
    (hres : (y.addressSpaces (adapters k).target).frontier ≠
      (x.addressSpaces (adapters k).target).frontier →
      (σ_c k).canGrow = true ∨ (σ_c k).canShrink = true)
    (hle : ((adapters k).view y).frontier ≤ cp₂ k) (h₂ : CallPeak adapters y z cp₂ pk₂) :
    CallPeak adapters x z (fun j => max ((adapters j).view x).frontier (cp₂ j))
      (fun t => max (pk₁ t) (pk₂ t)) := by
  have hstep {t i} (ht : (adapters i).target = t)
      (huniq : ∀ j, j ≠ i → (adapters j).target = t →
        (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) :
      (y.addressSpaces t).frontier + ((adapters i).view x).frontier =
        (x.addressSpaces t).frontier + ((adapters i).view y).frontier ∧
      (((adapters i).view y).frontier ≤ cp₂ i ∨
        (y.addressSpaces t).frontier = (x.addressSpaces t).frontier) := by
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨ht ▸ hdelta, Or.inl hle⟩
    · have hvf := congrArg AddressSpace.frontier (hother_v i hik)
      have htf : (y.addressSpaces t).frontier = (x.addressSpaces t).frontier := by
        rcases eq_or_ne t (adapters k).target with rfl | hne
        · have ⟨hg, hs⟩ := huniq k hik.symm rfl
          exact by_contra fun h => (hres h).elim (by simp [hg]) (by simp [hs])
        · exact congrArg AddressSpace.frontier (hother_t t hne)
      exact ⟨by omega, Or.inr htf⟩
  refine ⟨fun t => ?_, fun t hng => ?_, fun {t i} ht huniq => ?_, fun {t i} ht huniq => ?_⟩
  · have := h₂.bounds t
    have := hpk₁ t
    omega
  · have := h₂.nonGrow_eq t hng
    have := hpk₁ t
    have hle_f : (y.addressSpaces t).frontier ≤ (x.addressSpaces t).frontier := by
      rcases eq_or_ne t (adapters k).target with rfl | hne
      · exact le_of_not_gt fun h => Bool.false_ne_true ((hng k rfl).symm.trans (hgrow h))
      · exact (congrArg AddressSpace.frontier (hother_t t hne)).le
    omega
  · have := h₂.unique_peak_le ht huniq
    have := hpk₁ t
    have := hstep ht huniq
    omega
  · have := h₂.unique_frontier_delta ht huniq
    have := (hstep ht huniq).1
    omega

private theorem param_regs_eq {x y : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hfr : CallFrame adapters regMap x y) (i : ι_c) {r : Fin r_p}
    (hr : r ∈ (adapters i).paramRegs) : y.regs r = x.regs r :=
  hfr.regs_eq r (fun ⟨c, hc⟩ => hv.param_disjoint_regs i c (hc ▸ hr))
    (fun j => hv.param_disjoint_scratch i j hr)

private theorem callFrame_trans {x y z : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hxy : CallFrame adapters regMap x y) (hyz : CallFrame adapters regMap y z) :
    CallFrame adapters regMap x z := by
  refine ⟨fun r hr hs => (hyz.regs_eq r hr hs).trans (hxy.regs_eq r hr hs),
    fun t ht => (hyz.untouched_addressSpaces t ht).trans (hxy.untouched_addressSpaces t ht),
    fun t => (hyz.width_eq t).trans (hxy.width_eq t),
    fun t h => hyz.bounded t (hxy.bounded t h),
    fun t ht => (hyz.frontier_eq t ht).trans (hxy.frontier_eq t ht), fun t idx hi => ?_⟩
  refine (hyz.unowned_mem_eq t idx fun i hw ht hown => hi i hw ht ?_).trans
    (hxy.unowned_mem_eq t idx hi)
  exact ((adapters i).owns_congr (fun _ => param_regs_eq hv hxy i) idx).mpr hown

private theorem callFrame_of_regs {x y : Data ι_p r_p}
    (hreg : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r)
    (hstore : y.addressSpaces = x.addressSpaces) : CallFrame adapters regMap x y :=
  ⟨hreg, fun _ _ => by rw [hstore], fun _ => by rw [hstore], fun _ h => hstore ▸ h,
    fun _ _ => by rw [hstore], fun _ _ _ => by rw [hstore]⟩

private theorem callFrame_of_mutates {i : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hwi : (σ_c i).canWrite = true)
    (hfrLe : (σ_c i).canGrow = false →
      (y.addressSpaces (adapters i).target).frontier ≤
        (x.addressSpaces (adapters i).target).frontier)
    (hleFr : (σ_c i).canShrink = false →
      (x.addressSpaces (adapters i).target).frontier ≤
        (y.addressSpaces (adapters i).target).frontier)
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (adapters i).owns allowed x y) :
    CallFrame adapters regMap x y := by
  have onAddressSpace {P : Prop} (t : ι_p) (heq : t = (adapters i).target → P)
      (hne : y.addressSpaces t = x.addressSpaces t → P) : P :=
    (eq_or_ne t (adapters i).target).elim heq fun h => hne (hmut.other_addressSpaces t h)
  refine ⟨fun r hr hs => hmut.regs_eq r fun ha => (hallow r ha).elim hr (hs i),
    fun t ht => onAddressSpace t (fun h => absurd h.symm (ht i hwi)) id,
    fun t => onAddressSpace t (fun h => h ▸ hmut.width_eq) (congrArg _),
    fun t h => onAddressSpace t (fun h' => h' ▸ hmut.bounded (h' ▸ h)) (· ▸ h),
    fun t ht => onAddressSpace t (fun h => h ▸ le_antisymm (hfrLe (ht i h.symm).1)
      (hleFr (ht i h.symm).2)) (congrArg _),
    fun t idx hi => onAddressSpace t (fun h => h ▸ hmut.mem_eq idx (hi i hwi h.symm)) (· ▸ rfl)⟩

private theorem transport_valid {x y : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hframe : CallFrame adapters regMap x y) :
    AdaptersValid adapters regMap y.regs ∧
      ∀ i pk, (adapters i).headroom w x.regs pk → (adapters i).headroom w y.regs pk := by
  have hparam i r := param_regs_eq hv hframe i (r := r)
  refine ⟨⟨hv.regMap_inj, hv.scratch_disjoint_regs, hv.param_disjoint_regs,
    hv.param_disjoint_scratch, fun i j hij hwi ht idx ⟨hi, hj⟩ =>
      hv.region_disjoint i j hij hwi ht idx
        ⟨((adapters i).owns_congr (hparam i) idx).mpr hi,
         ((adapters j).owns_congr (hparam j) idx).mpr hj⟩⟩,
    fun i pk => (adapters i).headroom_congr (hparam i)⟩

private theorem other_adapter_preserved {i j : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hij : j ≠ i) (hwi : (σ_c i).canWrite = true) (hv : AdaptersValid adapters regMap x.regs)
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (adapters i).owns allowed x y) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) := by
  have hparam : ∀ r ∈ (adapters j).paramRegs, y.regs r = x.regs r := fun r hr =>
    hmut.regs_eq r fun ha => (hallow r ha).elim
      (fun ⟨c, hc⟩ => hv.param_disjoint_regs j c (hc ▸ hr))
      (hv.param_disjoint_scratch j i hr)
  rcases eq_or_ne (adapters i).target (adapters j).target with ht | ht
  · refine (adapters j).view_congr hparam (ht ▸ hmut.width_eq)
      (fun idx hj => ?_) (fun hne idx hj => ?_)
    · rw [← ht]
      exact hmut.mem_eq idx fun hi => hv.region_disjoint i j hij.symm hwi ht idx ⟨hi, hj⟩
    · by_contra hlt
      have hge : min (x.addressSpaces (adapters i).target).frontier
          (y.addressSpaces (adapters i).target).frontier ≤ idx := by
        rw [ht]
        omega
      exact hv.region_disjoint i j hij.symm hwi ht idx
        ⟨hmut.frontier_suffix (ht ▸ hne) idx hge, hj⟩
  · have heq : y.addressSpaces (adapters j).target = x.addressSpaces (adapters j).target :=
      hmut.other_addressSpaces _ (Ne.symm ht)
    exact (adapters j).view_congr hparam (by rw [heq]) (fun _ _ => by rw [heq])
      (fun hne => absurd (by rw [heq]) hne)

private theorem clearList_sound {pc contBound : ℕ} (regMap : Fin r_c → Fin r_p)
    {caller : Program σ_p B r_p} {l : List (Fin r_c)} {x : Data ι_p r_p}
    {post : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hnodup : l.Nodup) (hinj : Function.Injective regMap)
    (hp : Cslib.Program.Contains caller pc (l.map fun i => .op (.const (regMap i) 0)))
    (hcont : ∀ y, (∀ i ∈ l, y.regs (regMap i) = 0) →
      (∀ r, (∀ i ∈ l, r ≠ regMap i) → y.regs r = x.regs r) →
      y.addressSpaces = x.addressSpaces →
      DemonicHaltsPeak w caller ⟨pc + l.length, y⟩ post contBound) :
    DemonicHaltsPeak w caller ⟨pc, x⟩ post (l.length + contBound) := by
  induction l generalizing pc x with
  | nil => simpa using hcont x (fun _ h => nomatch h) (fun _ _ => rfl) rfl
  | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnodup
    rw [List.length_cons, Nat.add_right_comm]
    refine .op hp.head (Data.put_eq_some.mpr ⟨fits_zero w, rfl⟩)
      (DemonicHaltsPeak.max_init_frontier_iff.mpr
        (ih htl hp.cons_tail fun y hzero hkeep hstore => ?_))
    have hzAll i hi := (List.mem_cons.mp hi).elim
      (fun h => h ▸ by simpa [Data.set] using hkeep (regMap a) fun j hj he => ha (hinj he ▸ hj))
      (hzero i)
    have hkAll r (hr : ∀ i ∈ a :: tl, r ≠ regMap i) : y.regs r = x.regs r := by
      rw [hkeep r fun i hi => hr i (List.mem_cons_of_mem a hi)]
      simp [Data.set, Function.update_of_ne (hr a List.mem_cons_self)]
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcont y hzAll hkAll hstore

private theorem mul_step_le {a d b c : ℕ} (h : a ≤ d) : a + (d * b + c) ≤ d * (b + 1) + c := by
  rw [Nat.mul_succ]
  omega

private theorem mul_step_le_right {d b c : ℕ} (h : 1 ≤ d) : d * b + c + 1 ≤ d * (b + 1) + c := by
  rw [Nat.mul_succ]
  omega

private theorem views_of_frame_addressSpaces {x y : Data ι_p r_p}
    (hv : AdaptersValid adapters regMap x.regs)
    (hfr : CallFrame adapters regMap x y) (hstore : y.addressSpaces = x.addressSpaces) (j : ι_c) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) :=
  (adapters j).view_congr (fun _ => param_regs_eq hv hfr j)
    (by rw [hstore]) (fun _ _ => by rw [hstore]) (fun hne => absurd (by rw [hstore]) hne)

private theorem lift_read {slotPc nextPc stepBound dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {code : Code σ_p B r_p} {scratch : Set (Fin r_p)} {d : Fin r_c} {v : ℕ}
    {post : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hsteps : stepBound ≤ dilation) (hnextPc : slotPc + code.size = nextPc)
    (hscrSub : ∀ r ∈ scratch, ∃ i, r ∈ (adapters i).scratch)
    (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (hstore : (fun j => (adapters j).view x) = s.addressSpaces)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hc : Cslib.Program.Contains caller slotPc (code.assemble slotPc))
    (hex : CodeExecPeak w code x (fun y pk =>
      y.regs (regMap d) = v ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ regMap d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) stepBound)
    (hcont : ∀ z, (∀ c, z.regs (regMap c) = Function.update s.regs d v c) →
      (fun j => (adapters j).view z) = s.addressSpaces → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, (s.addressSpaces j).frontier ≤ cp₂ j) → CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.addressSpaces j).frontier (cp₂ j))
          (fun t => max (x.addressSpaces t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ => post fin (fun t => max (x.addressSpaces t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  refine (hex.assemble_sound hc fun z pk₁ ⟨hd, hzt, hkeep, hpk⟩ => ?_).mono (fun _ _ h => h)
    (mul_step_le hsteps)
  have hpkEq : pk₁ = fun t => (x.addressSpaces t).frontier := funext hpk
  subst hpkEq
  rw [hnextPc]
  have hframe := callFrame_of_regs (adapters := adapters) (regMap := regMap)
    (fun r hr hs => hkeep r (fun h => hr ⟨d, h.symm⟩) fun h =>
      let ⟨i, hi⟩ := hscrSub r h
      hs i hi) hzt
  have hvi := views_of_frame_addressSpaces hv hframe hzt
  have hveq : (fun j => (adapters j).view z) = fun j => (adapters j).view x :=
    funext fun j => (hvi j).1
  refine hcont z (fun c => ?_) (hveq.trans hstore) (fun j => (hvi j).2 (hinv j)) hframe
    fun _ _ _ _ h₂ => ?_
  · rcases eq_or_ne c d with rfl | hne
    · simpa using hd
    · rw [Function.update_of_ne hne, hkeep _ (hv.regMap_inj.ne hne) (fun h =>
        let ⟨i, hi⟩ := hscrSub _ h
        hv.scratch_disjoint_regs i c hi), hregs c]
  · rw [show (fun t => max (x.addressSpaces t).frontier _) = _ from
      funext fun t => Nat.max_eq_right (hzt ▸ (h₂.bounds t).1)]
    exact callPeak_of_eq hzt hveq (fun _ => le_max_right _ _) h₂

private theorem lift_mut [DecidableEq ι_c] {slotPc nextPc dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {code : Code σ_p B r_p} {i : ι_c} {dst : Option (Fin r_c × ℕ)}
    {stepRel : AddressSpace → Prop} {post : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hwi : (σ_c i).canWrite = true)
    (hgrowOk : (σ_c i).canGrow = false →
      ∀ t', stepRel t' → t'.frontier ≤ (s.addressSpaces i).frontier)
    (hshrinkOk : (σ_c i).canShrink = false →
      ∀ t', stepRel t' → (s.addressSpaces i).frontier ≤ t'.frontier)
    (hsteps : (adapters i).maxSteps ≤ dilation)
    (hnextPc : slotPc + code.size = nextPc) (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (hstore : (fun j => (adapters j).view x) = s.addressSpaces)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hc : Cslib.Program.Contains caller slotPc (code.assemble slotPc))
    (hex : CodeExecPeak w code x (fun y pk =>
      ∃ t', stepRel t' ∧ (adapters i).view y = t' ∧ (adapters i).inv y ∧
        (∀ dv, dst = some dv → y.regs (regMap dv.1) = dv.2) ∧
        MutatesOnly (adapters i).target (adapters i).owns
          (dst.elim (adapters i).scratch (fun dv => {regMap dv.1} ∪ (adapters i).scratch)) x y ∧
        (y.addressSpaces (adapters i).target).frontier + ((adapters i).view x).frontier =
          (x.addressSpaces (adapters i).target).frontier + t'.frontier ∧
        ∀ t, pk t = max (x.addressSpaces t).frontier (y.addressSpaces t).frontier)
        (adapters i).maxSteps)
    (hcont : ∀ t' z, stepRel t' →
      (∀ c, z.regs (regMap c) = dst.elim s.regs (fun dv => Function.update s.regs dv.1 dv.2) c) →
      (fun j => (adapters j).view z) = (s.setAddressSpace i t').addressSpaces →
      (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, ((s.setAddressSpace i t').addressSpaces j).frontier ≤ cp₂ j) →
        CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.addressSpaces j).frontier (cp₂ j))
          (fun t => max (max (x.addressSpaces t).frontier (z.addressSpaces t).frontier) (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ =>
          post fin (fun t =>
            max (max (x.addressSpaces t).frontier (z.addressSpaces t).frontier) (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  refine (hex.assemble_sound hc fun z pk₁ ⟨t', hrel, hvi, hinvi, hdst, hmut, hdelta, hpk⟩ =>
    ?_).mono (fun _ _ h => h) (mul_step_le hsteps)
  have hpkEq : pk₁ = _ := funext hpk
  subst hpkEq
  rw [hnextPc]
  have hallow : ∀ r ∈ dst.elim (adapters i).scratch
      (fun dv => {regMap dv.1} ∪ (adapters i).scratch),
      r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch := fun _ =>
    match dst with
    | none => .inr
    | some dv => fun h => h.elim (fun he => .inl ⟨dv.1, he.symm⟩) .inr
  have hoth {j} (hij : j ≠ i) := other_adapter_preserved hij hwi hv hallow hmut
  have hrz c :
      z.regs (regMap c) = dst.elim s.regs (fun dv => Function.update s.regs dv.1 dv.2) c :=
    match dst, hmut, hdst with
    | none, hm, _ => (hm.regs_eq _ (hv.scratch_disjoint_regs i c)).trans (hregs c)
    | some d, hm, hd => (eq_or_ne c d.1).elim (fun h => h ▸ by simpa using hd d rfl) fun hne => by
        rw [Option.elim_some, Function.update_of_ne hne]
        exact (hm.regs_eq _ fun h => h.elim (fun he => hne (hv.regMap_inj he))
          (hv.scratch_disjoint_regs i c)).trans (hregs c)
  have hfrLe (hng : (σ_c i).canGrow = false) :
      (z.addressSpaces (adapters i).target).frontier ≤
        (x.addressSpaces (adapters i).target).frontier := by
    have := congrArg AddressSpace.frontier (congrFun hstore i)
    have := hgrowOk hng t' hrel
    omega
  have hleFr (hns : (σ_c i).canShrink = false) :
      (x.addressSpaces (adapters i).target).frontier ≤
        (z.addressSpaces (adapters i).target).frontier := by
    have := congrArg AddressSpace.frontier (congrFun hstore i)
    have := hshrinkOk hns t' hrel
    omega
  refine hcont t' z hrel hrz (funext fun j => ?_)
    (fun j => (eq_or_ne j i).elim (fun h => h ▸ hinvi) fun hij => (hoth hij).2 (hinv j))
    (callFrame_of_mutates hwi hfrLe hleFr hallow hmut) fun _ cp₂ _ hle h₂ => ?_
  · rcases eq_or_ne j i with rfl | hij
    · simp [Data.setAddressSpace, hvi]
    · simpa only [Data.setAddressSpace, Function.update_of_ne hij, ← congrFun hstore j] using
        (hoth hij).1
  · have hgrow hlt := Bool.eq_true_of_not_eq_false fun h => not_le_of_gt hlt (hfrLe h)
    have hres (hne : (z.addressSpaces (adapters i).target).frontier ≠
        (x.addressSpaces (adapters i).target).frontier) :=
      by_contra fun h => hne (le_antisymm
        (hfrLe (Bool.eq_false_iff.mpr fun hg => h (Or.inl hg)))
        (hleFr (Bool.eq_false_iff.mpr fun hs => h (Or.inr hs))))
    simpa only [← hstore] using callPeak_step hmut.other_addressSpaces (fun _ hij => (hoth hij).1)
      (hvi ▸ hdelta) (fun _ => rfl) hgrow hres (by simpa [Data.setAddressSpace, hvi] using hle i) h₂

private theorem compileOp_sound [DecidableEq ι_c] {slotPc nextPc dilation bound contBound : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (targetPc : ℕ → ℕ) (exitPc : ℕ) {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    {s y : Data ι_c r_c} {o : Op σ_c B r_c} {post : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hnextPc : slotPc + compiledInstrWidth adapters regMap (.op o) = nextPc)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (hstore : (fun j => (adapters j).view x) = s.addressSpaces)
    (hhr : ∀ i, (adapters i).headroom w x.regs (s.addressSpaces i).frontier)
    (hc : Cslib.Program.Contains caller slotPc
      (lowerInstr adapters regMap targetPc exitPc slotPc (.op o)))
    (heval : o.eval w s = some y)
    (hcont : ∀ z (pk₁ : ι_p → ℕ), (∀ c, z.regs (regMap c) = y.regs c) →
      (fun j => (adapters j).view z) = y.addressSpaces → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, (y.addressSpaces j).frontier ≤ cp₂ j) → CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.addressSpaces j).frontier (cp₂ j))
          (fun t => max (pk₁ t) (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ => post fin (fun t => max (pk₁ t) (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  have hti := congrFun hstore
  have liftScalar {opP : Op σ_p B r_p} {d : Fin r_c} {v : ℕ}
      (hnp : slotPc + 1 = nextPc) (hcp : Cslib.Program.Contains caller slotPc [.op opP])
      (hev : opP.eval w x = some (x.set (regMap d) v)) (hy : y = s.set d v) :=
    lift_read (code := .op opP) (scratch := ∅) hdil hnp (fun _ => False.elim)
      hregs hstore hv hinv hcp (CodeExecPeak.op hev ⟨by simp [Data.set], rfl,
        fun _ hne _ => Function.update_of_ne hne _ _, fun _ => rfl⟩) (hy ▸ fun z => hcont z _)
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact liftScalar hnextPc hc (by simp [Op.eval, Data.put, hf]) rfl
  | copy d src =>
    exact liftScalar hnextPc hc (by simp [Op.eval, hregs]) (Option.some.inj heval).symm
  | alu f d args =>
    obtain ⟨v, ha, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    exact liftScalar hnextPc hc (by simp [Op.eval, show B.interp w f (x.regs ∘ regMap ∘ args) =
      some v by simpa [Function.comp_def, hregs] using ha, Data.put, hf]) rfl
  | load d i a =>
    obtain ⟨v, hr, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    exact lift_read (hsteps i) hnextPc (fun _ h => ⟨i, h⟩) hregs hstore hv hinv hc
      ((adapters i).load_spec (hv.scratch_disjoint_regs i d) (hv.param_disjoint_regs i d)
        (hv.scratch_disjoint_regs i a) (hinv i) (hti i ▸ hhr i)
        (by simpa [hregs, hti] using hr) hf) (fun z => hcont z _)
  | addressSpaceLen d i =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact lift_read (hsteps i) hnextPc (fun _ h => ⟨i, h⟩) hregs hstore hv hinv hc
      ((adapters i).addressSpaceLen_spec (hv.scratch_disjoint_regs i d) (hv.param_disjoint_regs i d)
        (hinv i) (hti i ▸ hhr i) (hti i ▸ hf))
      (fun z hrz => hcont z _ (by simpa [Data.set, hti] using hrz))
  | addressSpaceWidth d i =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact lift_read (hsteps i) hnextPc (fun _ h => ⟨i, h⟩) hregs hstore hv hinv hc
      ((adapters i).addressSpaceWidth_spec (hv.scratch_disjoint_regs i d)
        (hv.param_disjoint_regs i d) (hinv i) (hti i ▸ hf))
      (fun z hrz => hcont z _ (by simpa [Data.set, hti] using hrz))
  | store i ht a src =>
    obtain ⟨t', hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    have hwf := congrArg AddressSpace.frontier (AddressSpace.write?_eq_some.mp hw).2.2.symm
    exact lift_mut (dst := none) (stepRel := (· = t')) ht (fun _ _ h => (h ▸ hwf).le)
      (fun _ _ h => (h ▸ hwf).ge) (hsteps i) hnextPc hregs hstore hv hinv hc
      (((adapters i).store_spec (hv.scratch_disjoint_regs i a) (hv.scratch_disjoint_regs i src)
        (hinv i) (hti i ▸ hhr i) (by simpa [hregs, hti] using hw)).mono
        (fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨t', rfl, h1, h2, (fun _ h => nomatch h), h3,
          hwf ▸ hti i ▸ hf ▸ rfl, eq_max_of_other h3.other_addressSpaces hpk hf.le⟩) le_rfl)
      fun _ z (hr : _ = t') => hr ▸ hcont z _
  | shrink i ht =>
    obtain ⟨t', hp, rfl⟩ := Option.map_eq_some_iff.mp heval
    obtain ⟨hpos, htp⟩ := AddressSpace.pop?_eq_some.mp hp
    have hvf : t'.frontier + 1 = ((adapters i).view x).frontier :=
      hti i ▸ htp ▸ Nat.sub_add_cancel hpos
    exact lift_mut (dst := none) (stepRel := (· = t')) (AddressSpaceMode.canWrite_of_canShrink ht)
      (fun _ _ h => h ▸ htp ▸ Nat.sub_le _ 1) (fun hns => absurd ht (by simp [hns]))
      (hsteps i) hnextPc hregs hstore hv hinv hc
      (((adapters i).shrink_spec (hinv i) (hti i ▸ hhr i) (hti i ▸ hp)).mono
        (fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨t', rfl, h1, h2, (fun _ h => nomatch h), h3, by omega,
          eq_max_of_other h3.other_addressSpaces hpk (by omega)⟩) le_rfl)
      fun _ z (hr : _ = t') => hr ▸ hcont z _

private theorem headroom_post_eq (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
    (initRegs : Fin r_p → ℕ) (addressSpaces : AddressSpaceStore ι_c)
    (calleePost : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop) :
    (fun (fin : AddressSpaceStore ι_c) (pk : ι_c → ℕ) =>
      (calleePost fin (fun j => max (addressSpaces j).frontier (pk j)) ∧
        ∀ j, (adapters j).headroom w initRegs (max (addressSpaces j).frontier (pk j))) ∧
      ∀ j, (adapters j).headroom w initRegs (pk j)) =
    (fun fin pk =>
      calleePost fin (fun j => max (addressSpaces j).frontier (pk j)) ∧
        ∀ j, (adapters j).headroom w initRegs (max (addressSpaces j).frontier (pk j))) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨⟨hp, hh⟩, _⟩ => ⟨hp, hh⟩, fun ⟨hp, hh⟩ =>
      ⟨⟨hp, hh⟩, fun j => (adapters j).headroom_mono (le_max_right _ _) (hh j)⟩⟩

private theorem headroom_grow_next [DecidableEq ι_c] {bound : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) {callee : Program σ_c B r_c}
    {s : State ι_c r_c} {d : Fin r_c} {i : ι_c} {regs : Fin r_p → ℕ}
    {post : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    (hnextFn : ∀ v t', (s.data.addressSpaces i).push? v = some t' →
      DemonicHaltsPeak w callee
        ⟨s.pc + 1, (s.data.setAddressSpace i t').set d (s.data.addressSpaces i).frontier⟩
        (fun fin peak => post fin (fun j => max (s.data.addressSpaces j).frontier (peak j)) ∧
          ∀ j, (adapters j).headroom w regs
            (max (s.data.addressSpaces j).frontier (peak j))) bound) :
    (adapters i).headroom w regs ((s.data.addressSpaces i).frontier + 1) := by
  obtain ⟨t0, hp0⟩ : ∃ t0, (s.data.addressSpaces i).push? 0 = some t0 :=
    ⟨_, AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩⟩
  obtain ⟨_, pk, ⟨-, hpk⟩, hle⟩ := (hnextFn 0 t0 hp0).le_peak.exists_post
  have hi := (adapters i).headroom_mono (le_trans (hle i).1 (le_max_right _ _)) (hpk i)
  obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hp0
  simpa [Data.set, Data.setAddressSpace] using hi

private theorem transport_cont {exitPc contBound : ℕ} {caller : Program σ_p B r_p}
    {as₁ as₂ : AddressSpaceStore ι_c} {x y : Data ι_p r_p} {pk₁ : ι_p → ℕ}
    {calleePost : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hv : AdaptersValid adapters regMap x.regs) (hfy : CallFrame adapters regMap x y)
    (hcont : ∀ z cp pk, calleePost (fun i => (adapters i).view z) cp →
      (∀ i, (as₁ i).frontier ≤ cp i) → (∀ i, (adapters i).inv z) → CallFrame adapters regMap x z →
      CallPeak adapters x z cp pk → DemonicHaltsPeak w caller ⟨exitPc, z⟩
        (fun fin cp' => callerPost fin (fun t => max (pk t) (cp' t))) contBound)
    (hstep : ∀ z cp₂ pk₂, (∀ j, (as₂ j).frontier ≤ cp₂ j) → CallPeak adapters y z cp₂ pk₂ →
      CallPeak adapters x z (fun j => max (as₁ j).frontier (cp₂ j)) (fun t => max (pk₁ t) (pk₂ t)))
    {P : Prop} {z cp₂ pk₂}
    (hz : calleePost (fun i => (adapters i).view z) (fun j => max (as₁ j).frontier (cp₂ j)) ∧ P)
    (hle₂ : ∀ i, (as₂ i).frontier ≤ cp₂ i) (hiz : ∀ i, (adapters i).inv z)
    (hfz : CallFrame adapters regMap y z) (hpk₂ : CallPeak adapters y z cp₂ pk₂) :
    DemonicHaltsPeak w caller ⟨exitPc, z⟩
      (fun fin cp' => callerPost fin (fun t => max (pk₁ t) (max (pk₂ t) (cp' t)))) contBound := by
  simpa only [← Nat.max_assoc] using hcont z _ _ hz.1 (fun _ => le_max_left _ _) hiz
    (callFrame_trans hv hfy hfz) (hstep z cp₂ pk₂ hle₂ hpk₂)

private theorem compileBody_sound [DecidableEq ι_c]
    {bodyPc faultPc exitPc bound contBound dilation : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (initRegs : Fin r_p → ℕ) {callee : Program σ_c B r_c} {caller : Program σ_p B r_p}
    {s : State ι_c r_c} {x : Data ι_p r_p} {calleePost : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hbody : Cslib.Program.Contains caller bodyPc
      (lowerBody adapters regMap
        (fun k => if k < callee.length then
          bodyPc + offsetAt (callee.map (compiledInstrWidth adapters regMap)) k else faultPc)
        exitPc bodyPc callee))
    (hv : AdaptersValid adapters regMap x.regs)
    (hhrEq : ∀ i pk, (adapters i).headroom w initRegs pk → (adapters i).headroom w x.regs pk)
    (hinv : ∀ i, (adapters i).inv x) (hregs : ∀ c, x.regs (regMap c) = s.data.regs c)
    (hstore : (fun i => (adapters i).view x) = s.data.addressSpaces)
    (hcallee : DemonicHaltsPeak w callee s
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w initRegs (peak i)) bound)
    (hcont : ∀ y calleePeak callPeak,
      calleePost (fun i => (adapters i).view y) calleePeak →
      (∀ i, (s.data.addressSpaces i).frontier ≤ calleePeak i) →
      (∀ i, (adapters i).inv y) → CallFrame adapters regMap x y →
      CallPeak adapters x y calleePeak callPeak →
      DemonicHaltsPeak w caller ⟨exitPc, y⟩
        (fun fin contPeak => callerPost fin (fun t => max (callPeak t) (contPeak t))) contBound) :
    DemonicHaltsPeak w caller
      ⟨bodyPc + offsetAt (callee.map (compiledInstrWidth adapters regMap)) s.pc, x⟩
      callerPost (dilation * bound + contBound) := by
  let widths := callee.map (compiledInstrWidth adapters regMap)
  have slotAt {k instr} (h : callee[k]? = some instr) :=
    contains_trans hbody (contains_lowerBody adapters regMap _ exitPc bodyPc k h)
  generalize hpEq : (fun fin peak => calleePost fin peak ∧
    ∀ i, (adapters i).headroom w initRegs (peak i)) = fullPost at hcallee
  induction hcallee generalizing x calleePost callerPost with
  | @halt s _ bound hpc hp =>
    subst hpEq
    refine (DemonicHaltsPeak.jump (slotAt hpc).head (DemonicHaltsPeak.max_init_frontier_iff.mp
      (hcont x _ _ (by simpa [← hstore] using hp.1) (fun i => (congrArg _ (congrFun hstore i)).ge)
        hinv (callFrame_refl adapters regMap x) (callPeak_refl adapters x)))).mono (fun _ _ h => h)
      (Nat.add_comm contBound 1 ▸ Nat.add_le_add_right (Nat.mul_pos hdil (Nat.succ_pos bound)) _)
  | @jump s target _ _ hpc hnext ih =>
    subst hpEq
    refine DemonicHaltsPeak.mono (.jump (slotAt hpc).head ?_) (fun _ _ h => h)
      (mul_step_le_right hdil)
    simpa [demonicHaltsPeak_pc_lt hnext] using ih hv hhrEq hinv hregs hstore hcont rfl
  | @branch s cond target _ _ hpc hnext ih =>
    subst hpEq
    have hih := ih hv hhrEq hinv hregs hstore hcont rfl
    let cond' : Cond r_p := cond.casesOn (fun i j => .eq (regMap i) (regMap j))
      (fun i j => .lt (regMap i) (regMap j))
    have hcond : cond'.Holds ⟨x.regs, fun _ => 0⟩ ↔ cond.Holds ⟨s.data.regs, fun _ => 0⟩ := by
      cases cond <;> simp [cond', Cond.holds_eq, hregs]
    refine (DemonicHaltsPeak.branch (c := cond') (by cases cond <;> exact (slotAt hpc).head)
      ?_).mono (fun _ _ h => h) (mul_step_le_right hdil)
    by_cases hbr : cond.Holds ⟨s.data.regs, fun _ => 0⟩
    · simpa [hcond.mpr hbr, hbr, show target < callee.length by
        simpa [hbr] using demonicHaltsPeak_pc_lt hnext] using hih
    · simpa [mt hcond.mp hbr, hbr, offsetAt_succ (compiledInstrWidth adapters regMap) hpc,
        compiledInstrWidth, Nat.add_assoc] using hih
  | @grow s d i ht _ _ hpc hfit hnextFn ih =>
    subst hpEq
    have hti := congrFun hstore i
    refine lift_mut (dst := some (d, (s.data.addressSpaces i).frontier))
      (stepRel := fun t' => ∃ v, (s.data.addressSpaces i).push? v = some t')
      (AddressSpaceMode.canWrite_of_canGrow ht) (fun hng => absurd ht (by simp [hng]))
      (fun _ _ ⟨_, hp⟩ => (AddressSpace.push?_eq_some.mp hp).2 ▸ Nat.le_succ _) (hsteps i)
      (nextPc := bodyPc + offsetAt widths (s.pc + 1))
      (by simp only [widths, offsetAt_succ _ hpc, compiledInstrWidth, Nat.add_assoc]) hregs hstore
      hv hinv (slotAt hpc) (((adapters i).grow_spec (ht := ht) (hv.scratch_disjoint_regs i d)
        (hv.param_disjoint_regs i d) (hinv i) (hti ▸ hhrEq i _ (headroom_grow_next adapters
          hnextFn)) (hti ▸ hfit)).mono (fun _ _ ⟨v, t', hsp, hvi, hd, hinvi, hmut, hfr, hpk⟩ =>
          ⟨t', ⟨v, hti ▸ hsp⟩, hvi, hinvi, fun _ h => Option.some.inj h ▸ hd.trans (congrArg _ hti),
            hmut, (AddressSpace.push?_eq_some.mp hsp).2 ▸ hfr ▸ Nat.add_right_comm _ 1 _,
            fun t => Nat.max_comm _ _ ▸ eq_max_of_other
              (fun _ hs => (hmut.other_addressSpaces _ hs).symm) hpk (by omega) t⟩) le_rfl)
      fun _ _ ⟨v, hsp⟩ hry hty hiy hfy hs =>
        let ⟨hv', htr⟩ := transport_valid (w := w) hv hfy
        ih v _ hsp hv' (fun j p h => htr j p (hhrEq j p h)) hiy hry hty
          (fun _ _ _ => transport_cont hv hfy hcont hs) (headroom_post_eq ..)
  | @op s _ _ _ _ hpc heval hrest ih =>
    subst hpEq
    exact compileOp_sound adapters regMap _ exitPc hdil hsteps
      (nextPc := bodyPc + offsetAt widths (s.pc + 1))
      (by simp only [widths, offsetAt_succ _ hpc, Nat.add_assoc]) hv hinv hregs hstore
      (fun j => hhrEq j _ (headroom_now adapters (.op hpc heval hrest) j)) (slotAt hpc) heval
      fun _ _ hrz htz hiz hfz hstep =>
        let ⟨hv', htr⟩ := transport_valid (w := w) hv hfz
        ih hv' (fun j p h => htr j p (hhrEq j p h)) hiz hrz htz
          (fun _ _ _ => transport_cont hv hfz hcont hstep) (headroom_post_eq ..)

end SimHelpers

/-- **Subroutine call soundness.** If `caller` embeds `compileCall adapters regMap callee entryPc`
at `entryPc`, `adapters` and `regMap` satisfy `AdaptersValid`, each adapter starts satisfying `inv`,
and `callee` demonically halts from zeroed registers and the initial adapter views with peaks
satisfying each adapter's `headroom`, then `caller` transitions cleanly from `entryPc` to
`entryPc + (compileCall adapters regMap callee entryPc).length` in at most
`r_c + dilation * bound` steps while preserving `inv`, `CallFrame`, and `CallPeak`. -/
theorem compileCall_sound {ι_c ι_p : Type*} [DecidableEq ι_c] [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p w entryPc bound
      contBound dilation : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    {callee : Program σ_c B r_c} {caller : Program σ_p B r_p}
    {x : Data ι_p r_p} {calleePost : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hvalid : AdaptersValid adapters regMap x.regs) (hinv : ∀ i, (adapters i).inv x)
    (hcontProg : Cslib.Program.Contains caller entryPc (compileCall adapters regMap callee entryPc))
    (hcallee : DemonicHaltsPeak w callee (.init fun i => (adapters i).view x)
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w x.regs (peak i)) bound)
    (hcont : ∀ y calleePeak callPeak,
      calleePost (fun i => (adapters i).view y) calleePeak →
      (∀ i, (adapters i).inv y) →
      CallFrame adapters regMap x y →
      CallPeak adapters x y calleePeak callPeak →
      DemonicHaltsPeak w caller ⟨entryPc + (compileCall adapters regMap callee entryPc).length, y⟩
        (fun fin contPeak => callerPost fin (fun t => max (callPeak t) (contPeak t))) contBound) :
    DemonicHaltsPeak w caller ⟨entryPc, x⟩ callerPost (r_c + dilation * bound + contBound) := by
  have hbody := hcontProg.append_left.append_right
  have hlenCall := length_compileCall adapters regMap callee entryPc
  rw [show (clearRegs (σ_p := σ_p) (B := B) regMap).length = r_c by simp [clearRegs]] at hbody
  rw [Nat.add_assoc]
  simpa only [List.length_finRange] using clearList_sound (l := List.finRange r_c) regMap
    (List.nodup_finRange r_c) hvalid.regMap_inj hcontProg.append_left.append_left
    fun x₀ hzero hkeep hstore => by
      have hfr₀ := callFrame_of_regs (adapters := adapters) (regMap := regMap)
        (fun r hr _ => hkeep r fun i _ h => hr ⟨i, h.symm⟩) hstore
      obtain ⟨hv₀, hhr₀⟩ := transport_valid (w := w) hvalid hfr₀
      have hvi₀ := views_of_frame_addressSpaces hvalid hfr₀ hstore
      have hviews : (fun i => (adapters i).view x₀) = fun i => (adapters i).view x :=
        funext fun i => (hvi₀ i).1
      simpa only [List.length_finRange, offsetAt, State.init, List.take_zero, List.sum_nil,
        Nat.add_zero] using compileBody_sound adapters regMap x.regs hdil hsteps hbody hv₀ hhr₀
          (fun i => (hvi₀ i).2 (hinv i)) (fun c => hzero c (List.mem_finRange c)) hviews hcallee
          fun y cp pk hy _ hiy hfy hpk => by
            simpa only [hlenCall, Nat.add_assoc] using
              hcont y cp pk hy hiy (callFrame_trans hvalid hfr₀ hfy)
                (callPeak_of_eq hstore hviews (fun _ => le_rfl) hpk)

end Cslib.WordRAM.AddressSpace

end
