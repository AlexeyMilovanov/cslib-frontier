/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingWidth
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Admissible
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Slow
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.FinIndex

/-!
# Canonical native ordinary 3SUM visitor

The fixed program constructs each actual Chan–He node and calls the existing Convolution host
before pushing its children. Calls follow the exact finite preorder and multiplicity; Boolean
accumulation does not exit early. The host receives the runtime packed pointer and current
allocation endpoint. Its return frame preserves every lower-prefix cell needed by pending work,
while permitting arbitrary higher scratch writes.

The ordinary path neither publishes nor reads a packed-pointer table. After each node is consumed,
one native copy releases its packed/residue/histogram tail before pushing the children. Persistent
heavy-array allocation is monotone and retains the conservative old table-gap reservation.
Heavy-buffer capacities and count cells remain allocated; the dead tail is reused. The separately
computed polynomial value envelope bounds signed values and arithmetic width, rather than
selecting a workspace address. No improved total-space or callee high-water bound is asserted. The
existing register ABI, width threshold and charged cost envelope are retained.

Executable constructors accept only finite solver code. Execution and resource certificates are
separate consumers, so evaluating the program does not evaluate proof-only time metadata. Inputs
shorter than three positions return false directly; this verdict shortcut does not claim that
their exact mathematical preprocessing instance lists are empty.

This module also proves disjointness of the three register banks, charged execution of the
value-envelope exponentiation loop, uniform logarithmic physical-width fit bounds and exact
short-input boundary verdicts.

## Main definitions

* `registerCount`, `preprocessingRegisters`, `hostRegisters`, `controllerRegisters`: fixed banks.
* `readLength`, `power`: actual header and value-envelope instructions.
* `Visitor.consume`, `Visitor.releasePacked`: actual node consumption and one-copy tail release.
* `Visitor.oneRoot`, `Visitor.forest`: the native root and forest traversals.
* `program`, `flatProgram`: the single canonical controller and its raw Boolean-returning halt.

## Main results

* `preprocessing_injective`, `host_injective`, `controller_injective`: actual bank embeddings.
* `preprocessing_ne_host`, `controller_ne_host`, `controller_ne_preprocessing`: disjoint banks.
* `exec_power`: the complete native exponentiation loop and its charged frame.
* `preprocessing_width_le`, `margin_fits`, `callee_width`, `caller_fits`: uniform width bounds.
* `not_hasSolution_of_length_lt_three`, `exec_small`: exact short-input boundary verdicts.

These native control, layout and width proofs are original. Consumer modules prove initialized
execution, resources and the concrete ordinary 1.9992 endpoint.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision

open Cslib.WordRAM

/-- Fixed register count for preprocessing, one Convolution host/callee and sixteen controls. -/
abbrev registerCount (r : ℕ) : ℕ := 128 + (64 + (r + 7)) + 16

/-- The complete original preprocessing bank. -/
def preprocessingRegisters (r : ℕ) (i : Fin 128) : Fin (registerCount r) :=
  (i.castAdd (64 + (r + 7))).castAdd 16

/-- A disjoint bank for the actual Convolution host and supplied finite callee. -/
def hostRegisters (r : ℕ) (i : Fin (64 + (r + 7))) : Fin (registerCount r) :=
  (i.natAdd 128).castAdd 16

/-- Outer controls survive both preprocessing and every Convolution call. -/
def controllerRegisters (r : ℕ) (i : Fin 16) : Fin (registerCount r) :=
  i.natAdd (128 + (64 + (r + 7)))

/-- Saved actual input length. -/
abbrev inputLength : Fin 16 := 0
/-- Base `n+2` of the polynomial value bound. -/
abbrev scale : Fin 16 := 1
/-- Computed polynomial word envelope. -/
abbrev envelope : Fin 16 := 2
/-- Remaining native multiplications. -/
abbrev remaining : Fin 16 := 3
/-- Constant one. -/
abbrev one : Fin 16 := 4
/-- Constant two. -/
abbrev two : Fin 16 := 5
/-- Boundary-case threshold. -/
abbrev three : Fin 16 := 6
/-- Accumulated raw Boolean. -/
abbrev answer : Fin 16 := 11
/-- Load-address temporary. -/
abbrev address : Fin 16 := 13
/-- Constant zero. -/
abbrev zero : Fin 16 := 15

/-- Read only the ordinary raw length header and initialize the small-case verdict. -/
def readLength : Code .standard 16 := ram[
  address ← #0; inputLength ← *address; three ← #3; answer ← #0 ]

/-- Every multiplication and loop decrement is an actual charged instruction. -/
def powerBody : Code .standard 16 := ram[
  envelope ← envelope * scale; remaining ← remaining - one ]

/-- Compute the fixed-exponent value bound by native iteration. -/
def power : Code .standard 16 := .loop (.lt zero remaining) powerBody

namespace Visitor

/-- Copy actual current-node metadata into the disjoint Convolution host bank. -/
def prepareHost {r : ℕ} : Code .standard (registerCount r) :=
  let p := preprocessingRegisters r
  let m := controllerRegisters r
  let h := fun i => hostRegisters r (Host.hostRegisters (r := r + 7) i)
  let hLength := h Host.len
  let hUpper := h Host.upper
  let hBase := h Host.base
  let hWorkspace := h Host.matAB
  let pLength := p ChanHe.Preprocessing.packedLength
  let pPacked := p ChanHe.Traversal.packed
  let pHeap := p ChanHe.Traversal.heap
  let mEnvelope := m envelope
  ram[ hLength ← pLength; hUpper ← mEnvelope; hBase ← pPacked; hWorkspace ← pHeap ]

/-- OR the actual solver return into the existing Boolean accumulator. -/
def receive {r : ℕ} : Code .standard (registerCount r) :=
  let verdict := hostRegisters r (Host.hostRegisters (r := r + 7) Host.found)
  let mOne := controllerRegisters r one
  let mAnswer := controllerRegisters r answer
  ram[ if verdict = mOne then [ mAnswer ← mOne ] else [ mAnswer ← mAnswer ] ]

/-- The existing complete caller-owned host consumes this node immediately. -/
def consume {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  .seq prepareHost (.seq ((Host.bodyAt solver).rename (hostRegisters r)) receive)

/-- Release the consumed packed/residue/histogram tail, retaining all live heavy arrays. -/
def releasePacked {r : ℕ} : Code .standard (registerCount r) :=
  .op (.copy (preprocessingRegisters r ChanHe.Traversal.heap)
    (preprocessingRegisters r ChanHe.Traversal.packed))

/-- Construct, consume, release the dead packed tail and expand one actual live node. -/
def visit {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  .seq (ChanHe.Traversal.localVisit.rename (preprocessingRegisters r))
    (.seq (consume solver)
      (.seq releasePacked (ChanHe.Traversal.pushChildren.rename (preprocessingRegisters r))))

/-- Pop and apply the exact zero-fuel and three empty-column guards before a live visit. -/
def body {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  let p := preprocessingRegisters r
  .seq (ChanHe.Traversal.popFrame.rename p) (ChanHe.Traversal.dispatch p (visit solver))

/-- Initialize the actual native stack, then consume one root in preorder. -/
def oneRoot {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  let p := preprocessingRegisters r
  let z := p ChanHe.Traversal.zero
  let o := p ChanHe.Traversal.one
  let ptr := p (ChanHe.Traversal.registers ChanHe.Traversal.WordStack.ptr)
  let len := p (ChanHe.Traversal.registers ChanHe.Traversal.WordStack.len)
  let stack := p ChanHe.Traversal.stackBase
  .seq (ram[ z ← #0; o ← #1; ptr ← stack; len ← #0 ])
    (.seq (ChanHe.Traversal.pushFrame.rename p) (.loop (.lt z len) (body solver)))

/-- Visit the actual frontend forest without publishing or loading a packed-pointer table. -/
def forest {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  let p := preprocessingRegisters r
  let i := p ChanHe.Preprocessing.current
  let n := p ChanHe.Preprocessing.roots
  let o := p ChanHe.Preprocessing.one
  .loop (.lt i n) (.seq (ChanHe.Preprocessing.loadRoot.rename p)
    (.seq (oneRoot solver) (.op (.bin .add i i o))))

/-- Compute the input-global value envelope before entering the first actual node. -/
def prepareEnvelope {r : ℕ} (κ : ℕ) : Code .standard (registerCount r) :=
  let m := controllerRegisters r
  let mOne := m one
  let mTwo := m two
  let mZero := m zero
  let mScale := m scale
  let mInput := m inputLength
  let mEnvelope := m envelope
  let mRemaining := m remaining
  ram[ mOne ← #1; mTwo ← #2; mZero ← #0; mScale ← mInput + mTwo;
    mEnvelope ← #1; mRemaining ← #(envelopeExponent κ) ]

/-- Reuse the actual scalar snapshot, prime bitmap and traversal-layout initialization. -/
def prepareTraversal : Code .standard 128 :=
  .seq ChanHe.Preprocessing.snapshot
    (.seq (.seq ChanHe.Preprocessing.preparePrimes
      (PrimeTable.program.rename ChanHe.Preprocessing.primeRegisters))
      (.seq ChanHe.Preprocessing.setupTraversal
        (.seq ChanHe.Preprocessing.reserve ChanHe.Preprocessing.finishLayout)))

end Visitor

/-- Reuse native frontend/prime/layout initialization before the fused root forest. -/
def large {r : ℕ} (κ : ℕ) (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  let p := preprocessingRegisters r
  .seq ((Frontend.program κ).rename p)
    (.seq (Visitor.prepareTraversal.rename p)
      (.seq (Visitor.prepareEnvelope κ)
        (.seq (power.rename (controllerRegisters r)) (Visitor.forest solver))))

/-- One finite standard-code body per fixed input exponent and concrete finite callee. -/
def program {r : ℕ} (κ : ℕ) (solver : Code .standard (r + 7)) : Code .standard (registerCount r) :=
  .seq (readLength.rename (controllerRegisters r))
    (.branch (.lt (controllerRegisters r inputLength) (controllerRegisters r three))
      (.op (.copy (controllerRegisters r answer) (controllerRegisters r answer))) (large κ solver))

/-- The single final halt returns the raw accumulated Boolean. -/
def flatProgram {r : ℕ} (κ : ℕ) (solver : Code .standard (r + 7)) :
    Program .standard (registerCount r) :=
  (program κ solver).program (controllerRegisters r answer)

/-- Preprocessing occupies its original first 128 registers. -/
theorem preprocessing_injective (r : ℕ) : (preprocessingRegisters r).Injective :=
  (Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)

/-- The host/callee bank retains every original register separately. -/
theorem host_injective (r : ℕ) : (hostRegisters r).Injective :=
  (Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)

/-- The outer controls occupy sixteen distinct registers after both callees. -/
theorem controller_injective (r : ℕ) : (controllerRegisters r).Injective :=
  Fin.natAdd_injective _ _

/-- No live traversal register aliases a host or solver register. -/
theorem preprocessing_ne_host {r : ℕ} (i : Fin 128) (j : Fin (64 + (r + 7))) :
    preprocessingRegisters r i ≠ hostRegisters r j := by
  fin_index [preprocessingRegisters, hostRegisters]

/-- No outer control aliases a host or solver register. -/
theorem controller_ne_host {r : ℕ} (i : Fin 16) (j : Fin (64 + (r + 7))) :
    controllerRegisters r i ≠ hostRegisters r j := by
  fin_index [controllerRegisters, hostRegisters]

/-- No outer control aliases a preprocessing register. -/
theorem controller_ne_preprocessing {r : ℕ} (i : Fin 16) (j : Fin 128) :
    controllerRegisters r i ≠ preprocessingRegisters r j := by
  fin_index [controllerRegisters, preprocessingRegisters]

/-- Native exponentiation from the actual loop registers, with all multiplication work charged. -/
theorem exec_power {w B E : ℕ} (x : Data 16)
    (hB : 1 ≤ B) (hs : x.regs scale = B) (hc : x.regs remaining = E)
    (hv : x.regs envelope = 1) (ho : x.regs one = 1) (hz : x.regs zero = 0)
    (hfit : Fits w (B ^ E)) (hcount : Fits w E) :
    ∃ y, ExecWithin w power x y (4 * E + 2) ∧
      y.regs envelope = B ^ E ∧ y.regs remaining = 0 ∧
      (∀ i, i ≠ envelope → i ≠ remaining → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  unfold power
  wram_loop_invariant
    (fun y => y.regs remaining ≤ E ∧ y.regs envelope = B ^ (E - y.regs remaining) ∧ y.mem = x.mem)
    measure (fun y => y.regs remaining) cost 2 [hc, hv, hz, Nat.sub_self, pow_zero]
  · intro v m ⟨hyc, hyv, hym⟩ hlt
    have hexp : E - v remaining + 1 = E - (v remaining - 1) := by omega
    have hmul : Fits w (B ^ (E - v remaining) * B) := by
      rw [← pow_succ]
      exact hfit.of_le (Nat.pow_le_pow_right hB (by omega))
    wram_exec * [powerBody, hyv, hmul]
    exact ⟨⟨by wram_simp; omega, by wram_simp [hyv]; rw [← pow_succ, hexp],
      by wram_simp [hym]⟩, by wram_simp; omega⟩
  · intro v m ⟨hyc, hyv, hym⟩ hstop
    have hy0 : v remaining = 0 := by omega
    refine ⟨by omega, by simpa only [hy0, Nat.sub_zero] using hyv, hy0, fun i hie hir => ?_, hym⟩
    exact Data.havoc_regs_of_preserves
      ((by decide : ∀ i : Fin 16, i ≠ envelope → i ≠ remaining → powerBody.Preserves i)
        i hie hir) x v m

/-- This native width is positive for every length and exponent. -/
theorem width_pos (κ d n : ℕ) : 0 < width κ d n := by
  have hL : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  dsimp only [width, widthCoefficient]
  positivity

/-- The complete preprocessing's physical threshold is covered. -/
theorem preprocessing_width_le (κ d n : ℕ) : ChanHe.Preprocessing.width κ n ≤ width κ d n := by
  rw [ChanHe.Preprocessing.width_eq]
  exact Nat.mul_le_mul_right _ (by dsimp only [widthCoefficient]; omega)

/-- Enough physical bits remain for the signed compiler's two bits and its signed range. -/
theorem four_le_width (κ d n : ℕ) : 4 ≤ width κ d n := by
  have hL : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
  have hC : 4 ≤ widthCoefficient κ d := by dsimp only [widthCoefficient]; omega
  exact hC.trans (by
    simpa only [width, Nat.mul_one] using Nat.mul_le_mul_left (widthCoefficient κ d) hL)

/-- A polynomial envelope for every local caller arithmetic result fits with a signed margin. -/
theorem margin_fits {κ d n w : ℕ} (hw : width κ d n ≤ w) :
    Fits (w - 3) ((n + 2) ^ (envelopeExponent κ + 5)) := by
  let L := Nat.clog 2 (n + 2)
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hb : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hq : (n + 2) ^ (envelopeExponent κ + 5) ≤
      2 ^ ((envelopeExponent κ + 5) * L) := by
    simpa only [← pow_mul, Nat.mul_comm] using Nat.pow_le_pow_left hb (envelopeExponent κ + 5)
  have hwide : (envelopeExponent κ + 5) * L + 4 ≤ w := by
    have hC : envelopeExponent κ + 9 ≤ widthCoefficient κ d := by
      dsimp only [widthCoefficient]
      nlinarith
    have hh := Nat.mul_le_mul_right L hC
    change widthCoefficient κ d * L ≤ w at hw
    nlinarith
  exact hq.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Thirty-two times the value bound remains within the small extra polynomial margin. -/
theorem envelope_margin (κ n : ℕ) :
    32 * (n + 2) ^ envelopeExponent κ ≤ (n + 2) ^ (envelopeExponent κ + 5) := by
  rw [pow_add]
  have h5 : 32 ≤ (n + 2) ^ 5 := by
    exact (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 5
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ((n + 2) ^ envelopeExponent κ) h5

/-- The actual matrix arena, filler and side meet the finite callee's width guarantee. -/
theorem callee_width {κ d n N H w : ℕ} (hN : N < (n + 2) ^ envelopeExponent κ)
    (hH : H ≤ (n + 2) ^ envelopeExponent κ) (hw : width κ d n ≤ w) :
    d * Nat.clog 2 (H +
      3 * (Host.sideLength N * Host.sideLength N) +
      (2 * (n + 2) ^ envelopeExponent κ + 1) + Host.sideLength N + 2) ≤ w := by
  let V := (n + 2) ^ envelopeExponent κ
  let L := Nat.clog 2 (n + 2)
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have ha := Host.area_le N
  have ht : Host.sideLength N ≤ N + 1 := Nat.add_le_add_right (Nat.sqrt_le_self N) 1
  have hsize : H + 3 * (Host.sideLength N * Host.sideLength N) +
      (2 * V + 1) + Host.sideLength N + 2 ≤ 32 * V := by omega
  have hbound := hsize.trans (envelope_margin κ n)
  have hpow : (n + 2) ^ (envelopeExponent κ + 5) ≤
      2 ^ ((envelopeExponent κ + 5) * L) := by
    simpa only [← pow_mul, Nat.mul_comm] using
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (n + 2)) (envelopeExponent κ + 5)
  have hc := Nat.clog_le_of_le_pow (hbound.trans hpow)
  have hd : d * (envelopeExponent κ + 5) * L ≤ w := by
    have hC : d * (envelopeExponent κ + 5) ≤ widthCoefficient κ d := by
      dsimp only [widthCoefficient]
      nlinarith
    exact (Nat.mul_le_mul_right L hC).trans hw
  exact (Nat.mul_le_mul_left d hc).trans (by simpa only [Nat.mul_assoc] using hd)

/-- Every integer in the polynomial margin fits the signed source width. -/
theorem signed_margin {κ d n w : ℕ} (hw : width κ d n ≤ w) (z : ℤ)
    (hz : |z| ≤ ((n + 2) ^ (envelopeExponent κ + 5) : ℕ)) :
    Cslib.GenericRAM.Signed.Fits (w - 2) z := by
  have hw4 := (four_le_width κ d n).trans hw
  have hp : (((n + 2) ^ (envelopeExponent κ + 5) : ℕ) : ℤ) <
      (2 : ℤ) ^ (w - 3) := by exact_mod_cast margin_fits hw
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  dsimp only [Cslib.GenericRAM.Signed.Fits]
  rw [show w - 2 - 1 = w - 3 by omega]
  exact ⟨by omega, by omega, by omega⟩

/-- The runtime exponent and every power-loop result fit without an extra input premise. -/
theorem envelope_fits {κ d n w : ℕ} (hw : width κ d n ≤ w) :
    Fits w ((n + 2) ^ envelopeExponent κ) ∧ Fits w (envelopeExponent κ) ∧
      Fits w (n + 2) ∧ Fits w 3 := by
  let V := (n + 2) ^ envelopeExponent κ
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hE : envelopeExponent κ ≤ V :=
    (Nat.lt_two_pow_self (n := envelopeExponent κ)).le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
  have hB : n + 2 ≤ V :=
    (by simp : n + 2 = (n + 2) ^ 1) ▸
      Nat.pow_le_pow_right (by omega) (by dsimp only [envelopeExponent]; omega)
  have hf := (margin_fits hw).mono (show w - 3 ≤ w by omega)
  have hm := envelope_margin κ n
  exact ⟨hf.of_le (by omega), hf.of_le (by omega),
    hf.of_le (by omega), hf.of_le (by omega)⟩

/-- All local caller premises follow from the single global logarithmic threshold. -/
theorem caller_fits {κ d n N H w : ℕ} (hN : N < (n + 2) ^ envelopeExponent κ)
    (hH : H ≤ (n + 2) ^ envelopeExponent κ) (hw : width κ d n ≤ w) :
    let V := (n + 2) ^ envelopeExponent κ
    (∀ s < 2 * Host.sideLength N, Cslib.GenericRAM.Signed.Fits (w - 2)
      ((2 * (Host.sideLength N * Host.sideLength N) + s + 1 : ℕ) : ℤ)) ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) (2 * (V : ℤ) + 1) ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) (-(2 * (V : ℤ) + 1)) ∧
    (∀ z : ℤ, |z| ≤ (V : ℤ) → Cslib.GenericRAM.Signed.Fits (w - 2) z) ∧
    Fits w (H + 3 * (Host.sideLength N * Host.sideLength N)) ∧
    Fits w (4 * V + 2) ∧ Fits w (4 * N + 4) ∧ Fits w (2 * V) := by
  let V := (n + 2) ^ envelopeExponent κ
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have ha := Host.area_le N
  have ht : Host.sideLength N ≤ N + 1 := Nat.add_le_add_right (Nat.sqrt_le_self N) 1
  have hm := envelope_margin κ n
  have hf := (margin_fits hw).mono (show w - 3 ≤ w by omega)
  have hsm {z : ℤ} (h0 : 0 ≤ z) (hz : z ≤ ((n + 2) ^ (envelopeExponent κ + 5) : ℕ)) :
      Cslib.GenericRAM.Signed.Fits (w - 2) z :=
    signed_margin hw z ((abs_of_nonneg h0).trans_le hz)
  refine ⟨fun s hs => hsm (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)),
    hsm (by positivity) (by exact_mod_cast (show 2 * V + 1 ≤ _ by omega)),
    signed_margin hw _ ((abs_neg _).trans_le
      ((abs_of_nonneg (by positivity)).trans_le (by exact_mod_cast (show 2 * V + 1 ≤ _ by omega)))),
    fun z hz => signed_margin hw z (hz.trans (Nat.cast_le.mpr (by omega))),
    hf.of_le (by omega), hf.of_le (by omega), hf.of_le (by omega), hf.of_le (by omega)⟩

/-- Three distinct input positions require at least three entries. -/
theorem not_hasSolution_of_length_lt_three {n : ℕ} (x : Fin n → ℤ) (hn : n < 3) :
    ¬Cslib.Algorithms.ThreeSum.HasSolution x := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, hij, hjk, hik, _⟩
  simp only [ne_eq, Fin.mk.injEq] at hij hjk hik
  omega

/-- The length header and constants are read by actual native instructions. -/
private theorem exec_readLength {w : ℕ} (x : Data 16) (h3 : Fits w 3) :
    let y := x.set address 0 |>.set inputLength (x.mem 0) |>.set three 3 |>.set answer 0
    ExecWithin w readLength x y 4 := by
  dsimp only
  wram_exec [readLength]

/-- Header initialization exposes its three controls, preserves the preprocessing input, and
maintains word-boundedness when the encoded input fits in `w`-bit words. -/
theorem exec_readLength_init {w r : ℕ} (input : List ℤ) (h3 : Fits w 3)
    (hi : InputFits w (input.map Signed.encode)) :
    ∃ y, ExecWithin w (readLength.rename (controllerRegisters r))
        (Data.init (input.map Signed.encode)) y 4 ∧
      y.regs (controllerRegisters r answer) = 0 ∧
      y.regs (controllerRegisters r inputLength) = input.length ∧
      y.regs (controllerRegisters r three) = 3 ∧
      y.comap (preprocessingRegisters r) = Data.init (input.map Signed.encode) ∧
      y.Bounded w := by
  let x : Data (registerCount r) := Data.init (input.map Signed.encode)
  let a := (x.comap (controllerRegisters r)).set address 0
    |>.set inputLength input.length |>.set three 3 |>.set answer 0
  have hcall : ∃ a, ExecWithin w readLength (x.comap (controllerRegisters r)) a 4 ∧
      a.regs answer = 0 ∧ a.regs inputLength = input.length ∧ a.regs three = 3 ∧
      a.mem = x.mem := by
    refine ⟨a, ?_, ?_, ?_, ?_, rfl⟩
    · simpa only [Data.comap_mem, x, Data.init_mem_zero, List.length_map] using
        exec_readLength (x.comap (controllerRegisters r)) h3
    all_goals simp +decide [a, answer, three, inputLength, address]
  obtain ⟨y, hy, ⟨ha, hn, ht, hm⟩, hframe⟩ :=
    ExecWithin.rename_post (controller_injective r) hcall
  refine ⟨y, hy, ha, hn, ht, Data.ext (funext fun i => ?_) hm, hy.bounded (.init hi)⟩
  exact hframe _ (fun j => controller_ne_preprocessing j i)

/-- Every word-fitting empty, singleton or two-entry input follows the actual false-verdict path
and terminates in a word-bounded state. -/
theorem exec_small {κ w r : ℕ} (input : List ℤ) (c : Host.Callee r)
    (hn : input.length < 3) (h3 : Fits w 3)
    (hi : InputFits w (input.map Signed.encode)) :
    ∃ y, ExecWithin w (program κ c.code) (Data.init (input.map Signed.encode)) y 6 ∧
      y.regs (controllerRegisters r answer) = 0 ∧
      ¬Cslib.Algorithms.ThreeSum.HasSolution (fun i : Fin input.length => input[i]) ∧
      y.Bounded w := by
  obtain ⟨y, hr, ha, hlen, ht, _, hyb⟩ := exec_readLength_init (r := r) input h3 hi
  have hcopy : ExecWithin (B := .standard) w
      (.op (.copy (controllerRegisters r answer) (controllerRegisters r answer))) y y 1 :=
    ExecWithin.copy_self
  refine ⟨y, ?_, ha, not_hasSolution_of_length_lt_three _ hn, hyb⟩
  simpa only [program] using hr.seq (hcopy.branch_pos (neg := large κ c.code)
    (by simpa only [Cond.holds_lt, hlen, ht] using hn))

end Cslib.Algorithms.WordRAM.ThreeSum.Decision
