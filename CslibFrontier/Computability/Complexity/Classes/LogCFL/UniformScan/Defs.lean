/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions and Circuit Glue for the Uniform Min-Isolation Scan

Defines the shared semantic predicates, bit-stack helpers, fixed-input circuit abbreviations, and
basic circuit/machine correspondence lemmas used across the `UniformScan` verification modules.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.RunsTo`: combined halting and exact accepting-branch count
  specification for a `Turing.CountingStackMachine`.
* `Cslib.Complexity.LogCFL.UniformScan.bitsOfNat`,
  `Cslib.Complexity.LogCFL.UniformScan.pushEncodedNat`: MSB-first binary encoding of gate indices
  on the pushdown bit stack.
* `Cslib.Complexity.LogCFL.UniformScan.initScanState`,
  `Cslib.Complexity.LogCFL.UniformScan.mkScanRet`,
  `Cslib.Complexity.LogCFL.UniformScan.stepNextStack`: named fixed-input state and transition
  abbreviations.
* `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isDet`: classifier for non-halting,
  non-branching machine phases.
* `Cslib.Complexity.LogCFL.UniformScan.LayerCtx`: outer layer-summary invariant preserved across
  OR-gate scans and outer sweeps.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.gateKind_circuitW`,
  `Cslib.Complexity.LogCFL.UniformScan.orChildBool_query_eq`,
  `Cslib.Complexity.LogCFL.UniformScan.evalGateWeight_eq_wt`: exact agreement between the
  machine's local gate-kind, OR-child, and Justesen weight queries and `circuitW` / `weightW`.
* `Cslib.Complexity.LogCFL.UniformScan.scan_det_le`: deterministic single-step lifting lemma for
  `RunsTo` on `scanMachine`.

## Implementation notes

The fixed-input parameter shorthands (`sN`, `surfW`, `roundsW`, `gatesW`, `seedLenW`, `cfgW`,
`circuitW`, `weightW`, `maxGateW`, `maxDfsW`) are declared as `abbrev`s so definitional
unfolding works seamlessly across the DFS, OR-scan, outer-loop, state-bound, and compilation
modules.

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM

/-! ### Generic `CountingStackMachine` step-composition helpers -/

section StackHelpers

/-- Combined halting and exact accepting-branch count specification for a
`CountingStackMachine`. -/
structure RunsTo {σ : Type*} (M : CountingStackMachine σ) (w : List Bool)
    (t : ℕ) (s : σ) (stk : List BitStackSym) (K : ℕ) : Prop where
  /-- Every branch from `(s, stk)` on input `w` halts within `t` steps. -/
  haltsIn : M.HaltsIn w t s stk
  /-- The total number of accepting branches within `t` steps equals `K`. -/
  countAccept_eq : M.countAccept w t s stk = K

variable {σ : Type*} {M : CountingStackMachine σ} {w : List Bool}

theorem RunsTo.halt {t : ℕ} {s : σ} {stk : List BitStackSym} (hh : M.halted s = true) :
    RunsTo M w t s stk (if M.accept s then 1 else 0) where
  haltsIn := .halt hh
  countAccept_eq := by
    unfold CountingStackMachine.countAccept
    cases t <;> simp [hh]

theorem RunsTo.mono {t t' K : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') :
    RunsTo M w t' s stk K where
  haltsIn := CountingStackMachine.HaltsIn.mono M w h.haltsIn hle
  countAccept_eq :=
    (CountingStackMachine.HaltsIn.countAccept_eq M w h.haltsIn hle).trans h.countAccept_eq

theorem RunsTo.mono_eq {t t' K K' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') (hK : K = K') :
    RunsTo M w t' s stk K' :=
  hK ▸ h.mono hle

theorem RunsTo.det {t K : ℕ} {s s' : σ} {stk stk' : List BitStackSym}
    (hlive : M.halted s = false) (hdet : M.branches s = false)
    (hstep : M.stepState w s stk false = s')
    (hstk : applySafeStackOp (M.stackOp s') stk = stk')
    (hnext : RunsTo M w t s' stk' K) :
    RunsTo M w (t + 1) s stk K where
  haltsIn := .det hlive hdet (by
    rw [hstep, hstk]
    exact hnext.haltsIn)
  countAccept_eq := by
    simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hdet]
    rw [hstep, hstk]
    exact hnext.countAccept_eq

theorem RunsTo.branch {t K0 K1 : ℕ} {s s0 s1 : σ} {stk stk0 stk1 : List BitStackSym}
    (hlive : M.halted s = false) (hbr : M.branches s = true)
    (hstep0 : M.stepState w s stk false = s0)
    (hstk0 : applySafeStackOp (M.stackOp s0) stk = stk0)
    (h0 : RunsTo M w t s0 stk0 K0)
    (hstep1 : M.stepState w s stk true = s1)
    (hstk1 : applySafeStackOp (M.stackOp s1) stk = stk1)
    (h1 : RunsTo M w t s1 stk1 K1) :
    RunsTo M w (t + 1) s stk (K0 + K1) where
  haltsIn := .branch hlive hbr fun b => by
    cases b
    · rw [hstep0, hstk0]
      exact h0.haltsIn
    · rw [hstep1, hstk1]
      exact h1.haltsIn
  countAccept_eq := by
    simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hbr]
    rw [hstep0, hstk0, hstep1, hstk1, h0.countAccept_eq, h1.countAccept_eq]

/-- Next stack produced by applying the stack operation of the successor state of `(st, stk)`. -/
abbrev stepNextStack (M : CountingStackMachine σ) (w : List Bool)
    (st : σ) (stk : List BitStackSym) (b : Bool) : List BitStackSym :=
  applySafeStackOp (M.stackOp (M.stepState w st stk b)) stk

end StackHelpers

/-! ### Binary bit-stack encoding (`bitsOfNat` / `pushEncodedNat`) -/

section BitStack

/-- MSB-first binary bits of `n` (`0 => []`), reusing `Nat.bits`. -/
abbrev bitsOfNat (n : ℕ) : List Bool := n.bits.reverse

theorem bitsOfNat_succ (m : ℕ) :
    bitsOfNat (m + 1) = bitsOfNat ((m + 1) / 2) ++ [decide ((m + 1) % 2 = 1)] := by
  have hbit : Nat.bit (decide ((m + 1) % 2 = 1)) ((m + 1) / 2) = m + 1 := by
    rw [Nat.bit_val]
    by_cases h : (m + 1) % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      omega
  have hcons : (m + 1).bits = decide ((m + 1) % 2 = 1) :: ((m + 1) / 2).bits := by
    conv_lhs => rw [← hbit]
    exact Nat.bits_append_bit ((m + 1) / 2) (decide ((m + 1) % 2 = 1)) fun _ =>
      decide_eq_true (by omega)
  simp only [bitsOfNat, hcons, List.reverse_cons]

theorem bitsOfNat_length (n : ℕ) : (bitsOfNat n).length = Nat.size n := by
  rw [bitsOfNat, List.length_reverse, ← Nat.size_eq_bits_len]

theorem le_foldl_bitsOfNat (bs : List Bool) (acc : ℕ) :
    acc ≤ bs.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih => exact (by omega : acc ≤ 2 * acc + b.toNat).trans (ih _)

theorem foldl_bitsOfNat (n : ℕ) :
    (bitsOfNat n).foldl (fun a b => 2 * a + b.toNat) 0 = n :=
  Cslib.BitString.binaryValue_reverse_bits n

/-- Push `r` onto `stk` as `bitsOfNat r` (MSB on top) terminated by frame delimiter `none`. -/
@[expose] def pushEncodedNat (r : ℕ) (stk : List BitStackSym) : List BitStackSym :=
  (bitsOfNat r).map some ++ (none :: stk)

end BitStack

/-! ### Phase classifier and fixed-input circuit shorthands -/

section FixedInputDefs

attribute [local instance low] Classical.propDecidable

/-- Classifier for deterministic non-halting phases (neither halting nor branching). -/
@[expose] def ScanPhase.isDet : ScanPhase → Bool
  | .haltReject | .haltDone | .scanBranch | .dfsGuessOr => false
  | _ => true

private theorem scanHalted_eq_false_of_isDet {st : ScanState} (h : st.phase.isDet = true) :
    scanHalted st = false := by
  cases hph : st.phase <;> simp [ScanPhase.isDet, scanHalted, hph] at h ⊢

private theorem scanBranches_eq_false_of_isDet {st : ScanState} (h : st.phase.isDet = true) :
    scanBranches st = false := by
  cases hph : st.phase <;> simp [ScanPhase.isDet, scanBranches, hph] at h ⊢

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

/-- Logarithmic work-space bound `cSpace * (log₂ |w| + 1)` on input `w`. -/
abbrev sN (cSpace : ℕ) (w : List Bool) : ℕ := cSpace * (Nat.log2 w.length + 1)

/-- Number of surface configurations of `M.withEmptyStackHalt` on input `w` in space `sN`. -/
noncomputable abbrev surfW (_M : AuxPDA k Bool StackSym State) (cSpace : ℕ)
    (w : List Bool) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length (sN cSpace w)

/-- Number of balanced-contraction rounds for polynomial time `At * (|w| + 1) ^ Dt`. -/
abbrev roundsW (At Dt : ℕ) (w : List Bool) : ℕ :=
  roundsForSize (4 * (At * (w.length + 1) ^ Dt) + 3)

/-- Total gate count of the balanced contraction circuit `circuitW` on input `w`. -/
noncomputable abbrev gatesW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  balancedGateCount (surfW M cSpace w) (roundsW At Dt w)

/-- Justesen seed bit-length `codeLength gatesW 0` for `circuitW`. -/
noncomputable abbrev seedLenW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  codeLength (gatesW M cSpace At Dt w) 0

/-- Initial `ScanConfig` constructed by `scanStart` for input `w`. -/
noncomputable abbrev cfgW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ScanConfig :=
  scanStartConfig M cSpace At Dt w.length

/-- Initial `ScanState` at `.initSeed` with zeroed registers and configuration `cfgW`. -/
noncomputable abbrev initScanState (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ScanState :=
  { cfg := cfgW M cSpace At Dt w
    phase := .initSeed
    resultAccept := false
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }

/-- Ruzzo–Venkateswaran balanced contraction circuit on `Fin (gatesW ...)` for input `w`. -/
noncomputable abbrev circuitW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : LayeredSemiUnboundedCircuit (Fin (gatesW M cSpace At Dt w)) :=
  balancedCircuitFin
    (⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
      startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩ : Fin (surfW M cSpace w))
    (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
      w.length (sN cSpace w) v.val = true)
    (fun a b => staySurfBool M.withEmptyStackHalt w.length (sN cSpace w) a.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false) = true)
    (fun a a' b' b => pushPopSurfBool M.withEmptyStackHalt w.length (sN cSpace w)
      a.val a'.val b'.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false)
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) b'.val) false) = true)
    (roundsW At Dt w)

/-- Justesen-generated gate weighting of `circuitW` indexed by `seed < 2 ^ seedLenW`. -/
noncomputable abbrev weightW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) (seed : ℕ) (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) :
    Fin (gatesW M cSpace At Dt w) → ℕ :=
  (circuitW M cSpace At Dt w).generatedGateWeight ((BitString.equivFin _).symm ⟨seed, hseed⟩)

/-- Uniform upper bound on any single Justesen-generated gate weight in `circuitW`. -/
noncomputable abbrev maxGateW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  generatedGateWeightBound (gatesW M cSpace At Dt w) (roundsW At Dt w + 2)

/-- Uniform upper bound on accumulated DFS proof-tree weight across any path in `circuitW`. -/
noncomputable abbrev maxDfsW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  2 ^ (2 * roundsW At Dt w + 5) * maxGateW M cSpace At Dt w

/-- State reached upon entering `.scanReturn` with scan summary `res` and final DFS registers
`dFin`. -/
abbrev mkScanRet (N : ℕ) (st : ScanState) (res : ScanOrResult) (dFin : DfsState) :
    ScanState :=
  { st with
    phase := .scanReturn
    scan := { st.scan with
      candU := N, seenCount := st.outer.curCount, seenSum := st.outer.curSum,
      gFound := res.found, gMinW := res.minW, gTie := res.tie }
    dfs := dFin }

variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

theorem circuitW_inNormalForm : (circuitW M cSpace At Dt w).InNormalForm :=
  balancedCircuitFin_inNormalForm _ _ _ _ _

theorem gateKind_circuitW (g : Fin (gatesW M cSpace At Dt w)) :
    match (circuitW M cSpace At Dt w).kind g with
    | .leaf true => gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 0
    | .leaf false => False
    | .and (.unary c) =>
        gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 1 ∧
        gateChild1 (surfW M cSpace w) (roundsW At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = c.val
    | .and (.binary l r) =>
        gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 2 ∧
        gateChild1 (surfW M cSpace w) (roundsW At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = l.val ∧
        gateChild2 (surfW M cSpace w) (roundsW At Dt w) g.val = r.val
    | .or => gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 3 := by
  have h := gateKind_eq (S := surfW M cSpace w) (R := roundsW At Dt w)
    (start := ⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
      startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩)
    (accept := fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
      w.length (sN cSpace w) v.val = true)
    (stay := fun a b => staySurfBool M.withEmptyStackHalt w.length (sN cSpace w) a.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false) = true)
    (pushPop := fun a a' b' b => pushPopSurfBool M.withEmptyStackHalt w.length (sN cSpace w)
      a.val a'.val b'.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false)
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) b'.val) false) = true) g
  generalize hk : (circuitW M cSpace At Dt w).kind g = knd
  dsimp only [circuitW] at hk
  rw [hk] at h
  rcases knd with (_ | _) | (_ | _) | _ <;> exact h

theorem gateChild1_circuitW_le (g : Fin (gatesW M cSpace At Dt w))
    (htag : gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 1 ∨
      gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 2) :
    gateChild1 (surfW M cSpace w) (roundsW At Dt w)
      (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val ≤
      gatesW M cSpace At Dt w := by
  have hgk := gateKind_circuitW M cSpace At Dt w g
  cases hk : (circuitW M cSpace At Dt w).kind g with
  | leaf b =>
    cases b
    · rw [hk] at hgk
      exact hgk.elim
    · rw [hk] at hgk
      rcases htag with h | h <;> rw [hgk] at h <;> cases h
  | or =>
    rw [hk] at hgk
    rcases htag with h | h <;> rw [hgk] at h <;> cases h
  | and inp =>
    cases inp with
    | unary c =>
      rw [hk] at hgk
      rw [hgk.2]
      exact c.isLt.le
    | binary l _ =>
      rw [hk] at hgk
      obtain ⟨_, hl, _⟩ := hgk
      rw [hl]
      exact l.isLt.le

theorem haltReject_run (t : ℕ) (st : ScanState) (stk : List BitStackSym)
    (hph : st.phase = .haltReject) :
    RunsTo (scanMachine M cSpace targetAccept) w t st stk 0 := by
  have h := RunsTo.halt (M := scanMachine M cSpace targetAccept) (w := w) (t := t)
    (s := st) (stk := stk)
    (by simp only [scanMachine, scanHalted, hph, decide_true, Bool.true_or])
  exact h.mono_eq le_rfl (by
    simp only [scanMachine, scanAccept, hph, reduceCtorEq, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte])

theorem scan_det_le {t t' K : ℕ} {st st' : ScanState} {stk stk' : List BitStackSym}
    (hdet : st.phase.isDet = true)
    (hstep : (scanMachine M cSpace targetAccept).stepState w st stk false = st')
    (hstk : applySafeStackOp ((scanMachine M cSpace targetAccept).stackOp st') stk = stk')
    (hnext : RunsTo (scanMachine M cSpace targetAccept) w t st' stk' K)
    (hle : t + 1 ≤ t' := by exact le_rfl) :
    RunsTo (scanMachine M cSpace targetAccept) w t' st stk K :=
  (RunsTo.det
    (scanHalted_eq_false_of_isDet hdet)
    (scanBranches_eq_false_of_isDet hdet)
    hstep hstk hnext).mono hle

lemma cfgW_fields :
    (cfgW M cSpace At Dt w).inputLen = w.length ∧
    (cfgW M cSpace At Dt w).surfCount = surfW M cSpace w ∧
    (cfgW M cSpace At Dt w).rounds = roundsW At Dt w ∧
    (cfgW M cSpace At Dt w).gateCount = gatesW M cSpace At Dt w ∧
    (cfgW M cSpace At Dt w).startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) ∧
    (cfgW M cSpace At Dt w).seedLen = seedLenW M cSpace At Dt w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem orChildBool_query_eq (g c : Fin (gatesW M cSpace At Dt w)) :
    orChildBool M.withEmptyStackHalt (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
      g.val c.val
      ((w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
        (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) g.val]?).getD false)
      ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
        (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) g.val]?).getD false) =
      decide ((circuitW M cSpace At Dt w).orChild g c) := by
  have hiff := orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (roundsW At Dt w) g c
  simp only [List.getD_eq_getElem?_getD] at hiff
  by_cases h : (circuitW M cSpace At Dt w).orChild g c
  · simp [h, hiff.mpr h]
  · simp [h, Bool.eq_false_iff.mpr (mt hiff.mp h)]

/-- Shared layer-`m` outer-context invariant carried through OR-gate scans and outer sweeps. -/
structure LayerCtx {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (m : ℕ)
    (st : ScanState) : Prop where
  /-- Machine configuration equals `cfgW`. -/
  cfg_eq : st.cfg = cfgW M cSpace At Dt w
  /-- Current Justesen seed register equals `seed`. -/
  seed_eq : st.outer.seed = seed
  /-- Current AND-layer index equals `m`. -/
  layerM_eq : st.outer.layerM = m
  /-- Count of satisfied AND gates at layer `2 * m + 1` matches `layerSummary`. -/
  curCount_eq : st.outer.curCount =
    ((circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m).count
  /-- Sum of minimum proof-tree weights at layer `2 * m + 1` matches `layerSummary`. -/
  curSum_eq : st.outer.curSum =
    ((circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m).sum

lemma LayerCtx.of_eq {seed : ℕ} {hseed : seed < 2 ^ seedLenW M cSpace At Dt w} {m : ℕ}
    {st st' : ScanState} (h : LayerCtx M cSpace At Dt w hseed m st)
    (hcfg : st'.cfg = st.cfg := by rfl)
    (hsd : st'.outer.seed = st.outer.seed := by rfl)
    (hm : st'.outer.layerM = st.outer.layerM := by rfl)
    (hcc : st'.outer.curCount = st.outer.curCount := by rfl)
    (hcs : st'.outer.curSum = st.outer.curSum := by rfl) :
    LayerCtx M cSpace At Dt w hseed m st' :=
  ⟨hcfg.trans h.cfg_eq, hsd.trans h.seed_eq, hm.trans h.layerM_eq,
    hcc.trans h.curCount_eq, hcs.trans h.curSum_eq⟩

theorem maxGateW_pos : 0 < maxGateW M cSpace At Dt w := by
  unfold maxGateW generatedGateWeightBound
  positivity

theorem evalGateWeight_eq_wt {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    evalGateWeight (cfgW M cSpace At Dt w) seed g.val =
      weightW M cSpace At Dt w seed hseed g := by
  unfold evalGateWeight cfgW scanStartConfig
  dsimp only
  have hlay : gateLayer (surfW M cSpace w) (roundsW At Dt w) g.val =
      (circuitW M cSpace At Dt w).layer g :=
    gateLayer_eq g
  have hsz : Nat.size (2 ^ (seedLenW M cSpace At Dt w + roundsW At Dt w + 2)) =
      seedLenW M cSpace At Dt w + roundsW At Dt w + 3 := Nat.size_pow
  have hminW : min (seedLenW M cSpace At Dt w) (Nat.size (2 ^
    (seedLenW M cSpace At Dt w + roundsW At Dt w + 2))) =
      seedLenW M cSpace At Dt w := by
    rw [hsz]
    omega
  have handLe : (circuitW M cSpace At Dt w).andLevel g ≤ roundsW At Dt w + 2 :=
    balancedCircuitFin_andLevel_le _ _ _ _ _ g
  have hminL : min (gateLayer (surfW M cSpace w) (roundsW At Dt w) g.val / 2)
      (Nat.size (2 ^ (seedLenW M cSpace At Dt w + roundsW At Dt w + 2))) =
      (circuitW M cSpace At Dt w).andLevel g := by
    rw [hlay, hsz]
    change min ((circuitW M cSpace At Dt w).andLevel g) _ = _
    omega
  have hisAnd : decide (gateLayer (surfW M cSpace w) (roundsW At Dt w) g.val % 2 = 1) =
      (circuitW M cSpace At Dt w).isAndGate g := by
    rw [hlay]
    have hnorm := circuitW_inNormalForm M cSpace At Dt w
    unfold LayeredSemiUnboundedCircuit.isAndGate
    cases hk : (circuitW M cSpace At Dt w).kind g with
    | leaf b =>
      have h0 := hnorm.layer_zero_of_leaf hk
      simp [h0]
    | and inp =>
      obtain ⟨m, hm⟩ := hnorm.odd_of_and hk
      simp [hm]
    | or =>
      obtain ⟨_, m, hm⟩ := hnorm.pos_even_of_or hk
      simp [hm, show (m + m) % 2 ≠ 1 by omega]
  rw [hminW, hminL, hisAnd]
  exact WeightGenerator.gateWeightRank_justesen_eq (circuitW M cSpace At Dt w) ⟨seed, hseed⟩ g

private theorem wt_lt_maxGateW {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    weightW M cSpace At Dt w seed hseed g < maxGateW M cSpace At Dt w :=
  (circuitW M cSpace At Dt w).generatedGateWeight_lt_bound _ g
    (balancedCircuitFin_andLevel_le _ _ _ _ _ g)

theorem evalGateWeight_lt_maxGateW {st : ScanState}
    (hcfg : st.cfg = cfgW M cSpace At Dt w) (hseed : st.outer.seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    evalGateWeight st.cfg st.outer.seed g.val < maxGateW M cSpace At Dt w := by
  rw [hcfg, evalGateWeight_eq_wt M cSpace At Dt w hseed g]
  exact wt_lt_maxGateW M cSpace At Dt w hseed g

theorem wt_leaf_zero {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) (b : Bool)
    (hk : (circuitW M cSpace At Dt w).kind g = .leaf b) :
    weightW M cSpace At Dt w seed hseed g = 0 := by
  simp [weightW, generatedGateWeight, seededGateWeight, hk]

theorem wt_or_zero {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w))
    (hk : (circuitW M cSpace At Dt w).kind g = .or) :
    weightW M cSpace At Dt w seed hseed g = 0 := by
  simp [weightW, generatedGateWeight, seededGateWeight, hk]

end FixedInputDefs

end Cslib.Complexity.LogCFL.UniformScan
