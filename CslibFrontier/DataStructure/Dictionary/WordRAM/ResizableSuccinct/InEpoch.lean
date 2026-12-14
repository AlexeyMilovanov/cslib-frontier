/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.MetaSync
public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# In-Epoch Resizable Succinct Compacted Representation and Primitives

This module formalizes the compacted epoch representation and live invariants of the resizable
succinct dynamic dictionary on a `Unit`-indexed single resizable address space
(`AddressSpace.singleResizableSig`), together with `SingleBounded` and deterministic `SingleExec`
wrappers over `AddressSpace.CodeExecPeak`.

It establishes:
1. **Static `1 · OPT` compacted epoch footprint bounds** (`compactedEpochWords_le_succinctWords`,
   `w_mul_compactedEpochWords_le_bits`): under `EpochValid U n N`, the live compacted epoch
   footprint formula is at most `Dynamic.succinctWords 1355 441 U V w n` words (`1 · OPT`,
   never `2 · OPT`). The constant `1355` decomposes algebraically as `11 + 1344`, where
   `11 = 5 + 6` bounds the quotient-bit slack (5 from Feistel quotient/val vs `optBits` and
   6 from `quotientBits U N ≤ quotientBits U n + 6` via `N ≤ 4 * n`), and `1344 = 16 * 84`
   bounds the `84 * N * logLogFactor N` metadata arrays via `N ≤ 4 * n` and
   `logLogFactor N ≤ 4 * logLogFactor n`.
2. **Dense key reconstruction and live representation invariants** (`reconstructKeyAt_spec`,
   `CompactedSplitRep`, `CompactedRep`, `compactedRep_empty`): every dense slot $d < n$
   reconstructs a live $(u, v)$ in $s_{\mathrm{abs}}$ injectively and surjectively.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.SData`, `SCode`, `SingleBounded`,
  `SingleExec`: `Unit`-port address-space abbreviations, width-and-frontier boundedness invariant,
  and peak-bounded deterministic `CodeExecPeak` wrappers used throughout `ResizableSuccinct`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.CompactedSplitRep`:
  active epoch representation at arbitrary `(metaBase, itemBase)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.CompactedRep`:
  live resting invariant on `SData r` at `frontier = base + compactedEpochWords`.

## Main results

* `compactedEpochWords_le_succinctWords`: live epoch words bounded by succinct words.
* `w_mul_compactedEpochWords_le_bits`: word-multiplied `1 · OPT` bit-space bound.
* `reconstructKeyAt_spec`: exact bijective key/value reconstruction on live dense slots.
* `compactedRep_empty`: initial empty dictionary representation certificate.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select*, SODA 2026,
  Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecPeak growZeroCode growZeroPost shrinkCode shrinkPost
  singleResizableSig)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open scoped BigOperators ENNReal
attribute [local wram_arith] epochHashSpace epochQBits epochHashB hashSpace qBits hashB
attribute [scoped simp] AddressSpace.Data.set_regs AddressSpace.Data.set_addressSpaces

/-! ## Section 0: Single-Port `AddressSpace` Abbreviations and Deterministic Helpers -/

/-- `Unit`-indexed address-space machine state with `r` registers. -/
abbrev SData (r : ℕ) := AddressSpace.Data Unit r

namespace SData

/-- Backing memory map of the unique port `()` of an `SData r` state. -/
abbrev mem {r : ℕ} (x : SData r) : ℕ → ℕ := (x.addressSpaces ()).mem

/-- Allocated frontier of the unique port `()` of an `SData r` state. -/
abbrev frontier {r : ℕ} (x : SData r) : ℕ := (x.addressSpaces ()).frontier

/-- Cell width of the unique port `()` of an `SData r` state. -/
abbrev width {r : ℕ} (x : SData r) : ℕ := (x.addressSpaces ()).width

theorem set_mem {r : ℕ} (x : SData r) (i : Fin r) (v : ℕ) :
    SData.mem (x.set i v) = x.mem := rfl

theorem set_frontier {r : ℕ} (x : SData r) (i : Fin r) (v : ℕ) :
    SData.frontier (x.set i v) = x.frontier := rfl

theorem set_width {r : ℕ} (x : SData r) (i : Fin r) (v : ℕ) :
    SData.width (x.set i v) = x.width := rfl

theorem write_mem {r : ℕ} (x : SData r) (a v : ℕ) :
    SData.mem (x.write () a v) = Function.update x.mem a v := rfl

theorem write_frontier {r : ℕ} (x : SData r) (a v : ℕ) :
    SData.frontier (x.write () a v) = x.frontier := rfl

theorem write_width {r : ℕ} (x : SData r) (a v : ℕ) :
    SData.width (x.write () a v) = x.width := rfl

theorem growZeroPost_mem {r : ℕ} (count result cur idx zero one : Fin r) (x : SData r) :
    SData.mem (growZeroPost () count result cur idx zero one x) = x.mem := rfl

theorem growZeroPost_frontier {r : ℕ} (count result cur idx zero one : Fin r) (x : SData r) :
    SData.frontier (growZeroPost () count result cur idx zero one x) =
      x.frontier + x.regs count := rfl

theorem growZeroPost_width {r : ℕ} (count result cur idx zero one : Fin r) (x : SData r) :
    SData.width (growZeroPost () count result cur idx zero one x) = x.width := rfl

theorem shrinkPost_mem {r : ℕ} (count idx one : Fin r) (x : SData r) :
    SData.mem (shrinkPost () count idx one x) =
      clear x.mem (x.frontier - x.regs count) (x.regs count) := rfl

theorem shrinkPost_frontier {r : ℕ} (count idx one : Fin r) (x : SData r) :
    SData.frontier (shrinkPost () count idx one x) = x.frontier - x.regs count := rfl

theorem shrinkPost_width {r : ℕ} (count idx one : Fin r) (x : SData r) :
    SData.width (shrinkPost () count idx one x) = x.width := rfl

theorem comap_mem {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (x : SData r₂) :
    SData.mem (x.comap f) = x.mem := rfl

theorem comap_frontier {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (x : SData r₂) :
    SData.frontier (x.comap f) = x.frontier := rfl

theorem extend_mem {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (u : SData r₁) (x : SData r₂) :
    SData.mem (u.extend f x) = u.mem := rfl

theorem extend_frontier {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (u : SData r₁) (x : SData r₂) :
    SData.frontier (u.extend f x) = u.frontier := rfl

theorem toWordRAMData_regs {r : ℕ} (x : SData r) :
    (x.toWordRAMData ()).regs = x.regs := rfl

theorem toWordRAMData_mem {r : ℕ} (x : SData r) :
    (x.toWordRAMData ()).mem = x.mem := rfl

end SData

attribute [scoped simp] SData.set_mem SData.set_frontier SData.set_width
  SData.write_mem SData.write_frontier SData.write_width
  SData.growZeroPost_mem SData.growZeroPost_frontier SData.growZeroPost_width
  SData.shrinkPost_mem SData.shrinkPost_frontier SData.shrinkPost_width
  SData.comap_mem SData.comap_frontier SData.extend_mem SData.extend_frontier
  SData.toWordRAMData_regs SData.toWordRAMData_mem

/-- Exact-basis structured code over `singleResizableSig` with `r` registers. -/
abbrev SCode (r : ℕ) := AddressSpace.Code singleResizableSig .exact r

/-- `singleResizableSig ()` permits writes (named so `simp`/`rw` avoid `rfl` proof abstraction). -/
theorem sCanWrite : (singleResizableSig ()).canWrite = true := rfl

/-- `singleResizableSig ()` permits growing. -/
theorem sCanGrow : (singleResizableSig ()).canGrow = true := rfl

/-- `singleResizableSig ()` permits shrinking. -/
theorem sCanShrink : (singleResizableSig ()).canShrink = true := rfl

/-- Boundedness and shape invariant for `SData r` at CPU width `w`: registers and the sole bank are
bounded, `()` has cell width `w`, and `x.frontier` fits in `w` bits. -/
structure SingleBounded {r : ℕ} (w : ℕ) (x : SData r) : Prop where
  /-- Registers fit `w` bits and every port is `AddressSpace.Bounded`. -/
  bdd : x.Bounded w
  /-- Port `()` has cell width equal to the CPU width `w`. -/
  width_eq : x.width = w
  /-- Port `()`'s frontier fits in `w` bits. -/
  frontier_fits : Fits w x.frontier

namespace SingleBounded

variable {r r₁ r₂ w : ℕ} {x : SData r}

theorem regs_fits (hx : SingleBounded w x) (i : Fin r) : Fits w (x.regs i) := hx.bdd.1 i

theorem mem_fits (hx : SingleBounded w x) (a : ℕ) : Fits w (x.mem a) :=
  hx.width_eq ▸ (hx.bdd.2 ()).mem_fits a

theorem zero_above (hx : SingleBounded w x) {a : ℕ} (ha : x.frontier ≤ a) : x.mem a = 0 :=
  (hx.bdd.2 ()).zero_above ha

theorem set (hx : SingleBounded w x) {i : Fin r} {v : ℕ} (hv : Fits w v) :
    SingleBounded w (x.set i v) :=
  ⟨hx.bdd.set hv, hx.width_eq, hx.frontier_fits⟩

theorem write (hx : SingleBounded w x) {a v : ℕ} (ha : a < x.frontier) (hv : Fits w v) :
    SingleBounded w (x.write () a v) :=
  ⟨hx.bdd.write ha (hv.mono hx.width_eq.ge), hx.width_eq, hx.frontier_fits⟩

theorem comap {x : SData r₂} (hx : SingleBounded w x) (f : Fin r₁ → Fin r₂) :
    SingleBounded w (x.comap f) :=
  ⟨hx.bdd.comap f, hx.width_eq, hx.frontier_fits⟩

theorem extend {f : Fin r₁ → Fin r₂} {u : SData r₁} {x : SData r₂}
    (hu : SingleBounded w u) (hx : ∀ j, Fits w (x.regs j)) : SingleBounded w (u.extend f x) :=
  ⟨hu.bdd.extend fun j _ => hx j, hu.width_eq, hu.frontier_fits⟩

theorem growZeroPost {count result cur idx zero one : Fin r} (hx : SingleBounded w x)
    (h1 : Fits w 1) (hfit : Fits w (x.frontier + x.regs count)) :
    SingleBounded w (AddressSpace.growZeroPost () count result cur idx zero one x) :=
  ⟨AddressSpace.growZeroPost_bounded hx.bdd h1 hx.frontier_fits, hx.width_eq, hfit⟩

theorem shrinkPost {count idx one : Fin r} (hx : SingleBounded w x) (h1 : Fits w 1) :
    SingleBounded w (AddressSpace.shrinkPost () count idx one x) :=
  ⟨AddressSpace.shrinkPost_bounded hx.bdd h1, hx.width_eq,
    hx.frontier_fits.of_le (Nat.sub_le _ _)⟩

end SingleBounded

/-- Deterministic demonic `CodeExecPeak` on `SCode r` with uniform `Unit` peak bound `L`. -/
abbrev SingleExec {r : ℕ} (w L : ℕ) (c : SCode r) (x : SData r) (T : ℕ)
    (P : SData r → Prop) : Prop :=
  CodeExecPeak w c x (fun z pk => P z ∧ ∀ u, pk u ≤ L) T

namespace SingleExec

variable {r w L : ℕ} {x : SData r}

theorem mono {c : SCode r} {T₁ T₂ : ℕ} {P Q : SData r → Prop}
    (h : SingleExec w L c x T₁ P) (hT : T₁ ≤ T₂) (hPQ : ∀ z, P z → Q z) :
    SingleExec w L c x T₂ Q :=
  CodeExecPeak.mono h (fun z _ ⟨hp, hpk⟩ => ⟨hPQ z hp, hpk⟩) hT

theorem mono_peak {L₁ L₂ T : ℕ} {c : SCode r} {P : SData r → Prop}
    (hL : L₁ ≤ L₂) (h : SingleExec w L₁ c x T P) : SingleExec w L₂ c x T P :=
  CodeExecPeak.mono h (fun _ _ ⟨hp, hpk⟩ => ⟨hp, fun u => (hpk u).trans hL⟩) le_rfl

theorem seq_eq {c₁ c₂ : SCode r} {y : SData r} {T₁ T₂ : ℕ} {P : SData r → Prop}
    (h₁ : SingleExec w L c₁ x T₁ (· = y)) (h₂ : SingleExec w L c₂ y T₂ P) :
    SingleExec w L (.seq c₁ c₂) x (T₁ + T₂) P :=
  CodeExecPeak.seq h₁ fun _ _ ⟨hz, hp₁⟩ =>
    hz ▸ CodeExecPeak.mono h₂ (fun _ _ ⟨hp, hp₂⟩ =>
      ⟨hp, fun u => Nat.max_le.mpr ⟨hp₁ u, hp₂ u⟩⟩) le_rfl

theorem branch_pos {c : Cond r} {pos neg : SCode r} {T : ℕ} {P : SData r → Prop}
    (hc : c.Holds ⟨x.regs, fun _ => 0⟩) (h : SingleExec w L pos x T P) :
    SingleExec w L (.branch c pos neg) x (T + 1) P :=
  CodeExecPeak.branch_pos hc h

theorem branch_neg {c : Cond r} {pos neg : SCode r} {T : ℕ} {P : SData r → Prop}
    (hc : ¬c.Holds ⟨x.regs, fun _ => 0⟩) (h : SingleExec w L neg x T P) :
    SingleExec w L (.branch c pos neg) x (T + 2) P :=
  CodeExecPeak.branch_neg hc h

theorem of_eq_frontier {c : SCode r} {y : SData r} {T : ℕ} (hL : x.frontier ≤ L)
    (h : CodeExecPeak w c x
      (fun z pk => z = y ∧ ∀ u, pk u = (x.addressSpaces u).frontier) T) :
    SingleExec w L c x T (· = y) :=
  h.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun () => (hp ()).le.trans hL⟩) le_rfl

theorem const {d : Fin r} {v : ℕ} (hL : x.frontier ≤ L) (hv : Fits w v) :
    SingleExec w L (.op (.const d v)) x 1 (· = x.set d v) :=
  of_eq_frontier hL (CodeExecPeak.const hv)

theorem copy {d s : Fin r} (hL : x.frontier ≤ L) :
    SingleExec w L (.op (.copy d s)) x 1 (· = x.set d (x.regs s)) :=
  of_eq_frontier hL CodeExecPeak.copy

theorem load {d a : Fin r} (hL : x.frontier ≤ L) (ha : x.regs a < x.frontier)
    (hv : Fits w (x.mem (x.regs a))) :
    SingleExec w L (.op (.load d () a)) x 1 (· = x.set d (x.mem (x.regs a))) :=
  of_eq_frontier hL (CodeExecPeak.load ha hv)

theorem store {a s : Fin r} (hL : x.frontier ≤ L) (ha : x.regs a < x.frontier)
    (hv : Fits x.width (x.regs s)) :
    SingleExec w L (.op (.store () sCanWrite a s)) x 1 (· = x.write () (x.regs a) (x.regs s)) :=
  of_eq_frontier hL (CodeExecPeak.store ha hv)

theorem exactBin {f : BinOp} {d i j : Fin r} (hL : x.frontier ≤ L) {v : ℕ}
    (hev : f.evalExact (x.regs i) (x.regs j) = some v) (hfit : Fits w v) :
    SingleExec w L (.op (.exactBin f d i j)) x 1 (· = x.set d v) :=
  of_eq_frontier hL (CodeExecPeak.exactBin hev hfit)

theorem const_bdd (d : Fin r) (v : ℕ) (hx : SingleBounded w x) (hL : x.frontier ≤ L)
    (hv : Fits w v) :
    SingleExec w L (.op (.const d v)) x 1 (· = x.set d v) ∧ SingleBounded w (x.set d v) :=
  ⟨const hL hv, hx.set hv⟩

theorem copy_bdd (d s : Fin r) (v : ℕ) (hx : SingleBounded w x) (hL : x.frontier ≤ L)
    (hv : x.regs s = v) :
    SingleExec w L (.op (.copy d s)) x 1 (· = x.set d v) ∧ SingleBounded w (x.set d v) :=
  ⟨hv ▸ copy (w := w) hL, hx.set (hv ▸ hx.regs_fits s)⟩

theorem add_bdd (d i j : Fin r) (v : ℕ) (hx : SingleBounded w x) (hL : x.frontier ≤ L)
    (hv : x.regs i + x.regs j = v) (hfit : Fits w v) :
    SingleExec w L (.op (.exactBin .add d i j)) x 1 (· = x.set d v) ∧
      SingleBounded w (x.set d v) :=
  ⟨exactBin hL (congrArg some hv) hfit, hx.set hfit⟩

theorem sub_bdd (d i j : Fin r) (v : ℕ) (hx : SingleBounded w x) (hL : x.frontier ≤ L)
    (hle : x.regs j ≤ x.regs i) (hv : x.regs i - x.regs j = v) :
    SingleExec w L (.op (.exactBin .sub d i j)) x 1 (· = x.set d v) ∧
      SingleBounded w (x.set d v) :=
  let hfit : Fits w v := (hx.regs_fits i).of_le (hv ▸ Nat.sub_le _ _)
  ⟨exactBin hL (by simp [BinOp.evalExact, hle, hv]) hfit, hx.set hfit⟩

theorem growZero {count result cur idx zero one : Fin r} (hx : SingleBounded w x)
    (hd : [count, result, cur, idx, zero, one].Nodup) (h1 : Fits w 1)
    (hL : x.frontier + x.regs count ≤ L) (hfit : Fits w (x.frontier + x.regs count)) :
    SingleExec w L (growZeroCode () sCanGrow count result cur idx zero one) x
      (5 * x.regs count + 7) (· = growZeroPost () count result cur idx zero one x) :=
  (AddressSpace.growZeroCode_exec (fun _ ha => hx.zero_above ha) hd h1 hfit).mono
    (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun () => (hp ()).le.trans hL⟩) le_rfl

theorem shrink {count idx one : Fin r} (hx : SingleBounded w x)
    (hd : [count, idx, one].Nodup) (h1 : Fits w 1) (hL : x.frontier ≤ L)
    (hk_le : x.regs count ≤ x.frontier) :
    SingleExec w L (shrinkCode () sCanShrink count idx one) x (4 * x.regs count + 4)
      (· = shrinkPost () count idx one x) :=
  of_eq_frontier hL (AddressSpace.shrinkCode_exec hd h1 (hx.regs_fits count) hk_le)

end SingleExec

/-! ## Section 1: Compacted Epoch `1 · OPT` Word-Space and Bit-Space Bounds -/

private theorem compactedEpochWords_pos_le_div_add {U V w N n : ℕ}
    (hw : 0 < w) (hNU : N ≤ U) (hU : U ≤ 2 ^ w) :
    offCompItems U w N + compactedItemWords U V w N n ≤
      (n * (quotientBits U N + valBits V) + localMetaLen N * effBucketPosBits N +
        globalMetaLen N * globalPtrBits N + (2 * maxTailItems N) * globalPtrBits N +
        (2 * N) * 1 + w - 1) / w + 441 := by
  have hlm_eq : 9 * totalMicroBuckets N = localMetaLen N := by
    unfold localMetaLen effBucketCap totalMicroBuckets totalMicroBits numBuckets numMicroPerBucket
    rw [Nat.pow_add]; ring
  have hh := hashSpace_le hw hNU hU
  have h1 := div_add_mul_packedWords_le 9
    (n * (quotientBits U N + valBits V)) 2 (totalMicroBuckets N) (effBucketPosBits N) w
  rw [hlm_eq] at h1
  have h2 := div_add_packedWords_le
    (n * (quotientBits U N + valBits V) + localMetaLen N * effBucketPosBits N) 29
    (globalMetaLen N) (globalPtrBits N) w
  have h3 := div_add_mul_packedWords_le 2
    (n * (quotientBits U N + valBits V) + localMetaLen N * effBucketPosBits N +
      globalMetaLen N * globalPtrBits N) 32 (maxTailItems N) (globalPtrBits N) w
  have h4 := div_add_packedWords_le
    (n * (quotientBits U N + valBits V) + localMetaLen N * effBucketPosBits N +
      globalMetaLen N * globalPtrBits N + (2 * maxTailItems N) * globalPtrBits N) 38
    (2 * N) 1 w
  wram_omega

/-- **Static `1 · OPT` word-space bound (`compactedEpochWords_le_succinctWords`):**
whenever `EpochValid U n N` (`n = 0 ∧ N = 0` or `1 ≤ n ≤ N ≤ 4 * n ∧ N ≤ U`), the live compacted
footprint `compactedEpochWords U V w N n` is at most `Dynamic.succinctWords 1355 441 U V w n`. -/
theorem compactedEpochWords_le_succinctWords {U V w N n : ℕ}
    (hw : 0 < w) (hU : Fits w U) (_hU_pos : 0 < U) (_hV_pos : 0 < V) (hev : EpochValid U n N) :
    compactedEpochWords U V w N n ≤ Dynamic.succinctWords 1355 441 U V w n := by
  rcases hev with ⟨rfl, rfl⟩ | ⟨_, hnN, hN4, hNU⟩
  · simp only [compactedEpochWords, rootHdrWords, Dynamic.succinctWords, ↓reduceIte]
    exact (by decide : 8 ≤ 441).trans (Nat.le_add_left 441 _)
  · rw [compactedEpochWords, ite_eq_right (by omega)]
    have hbase := compactedEpochWords_pos_le_div_add (V := V) (n := n) hw hNU hU.le
    have hq6 := quotientBits_le_add_six_of_le_four_mul U hnN hN4
    have hqv_opt := quotient_val_bits_le_optBits (U := U) (V := V) (n := n)
    have hll_n := Dynamic.one_le_logLogFactor n
    have hll_N : Dynamic.logLogFactor N ≤ 4 * Dynamic.logLogFactor n :=
      (Dynamic.logLogFactor_mono hN4).trans (Dynamic.logLogFactor_four_mul_le n)
    have hlm := localMetaLen_mul_effBucketPosBits_le N
    have hgm := globalMetaLen_mul_globalPtrBits_le N
    have htail := maxTailItems_mul_globalPtrBits_le N
    have hitem_bits :
        n * (quotientBits U N + valBits V) ≤
          Dynamic.optBits U V n + 11 * n * Dynamic.logLogFactor n := by
      calc n * (quotientBits U N + valBits V)
          ≤ n * (quotientBits U n + 6 + valBits V) := Nat.mul_le_mul_left n (by omega)
        _ = n * (quotientBits U n + valBits V) + 6 * n := by ring
        _ ≤ (Dynamic.optBits U V n + 5 * n * Dynamic.logLogFactor n) +
              6 * n * Dynamic.logLogFactor n :=
            Nat.add_le_add hqv_opt (Nat.le_mul_of_pos_right _ hll_n)
        _ = Dynamic.optBits U V n + 11 * n * Dynamic.logLogFactor n := by ring
    have hmeta_bits :
        localMetaLen N * effBucketPosBits N + globalMetaLen N * globalPtrBits N +
          (2 * maxTailItems N) * globalPtrBits N + (2 * N) * 1 ≤
          1344 * n * Dynamic.logLogFactor n := by
      have h10N : (2 * maxTailItems N) * globalPtrBits N + (2 * N) * 1 ≤
          10 * N * Dynamic.logLogFactor N := by
        calc (2 * maxTailItems N) * globalPtrBits N + (2 * N) * 1
            = 2 * (maxTailItems N * globalPtrBits N) + 2 * N := by ring
          _ ≤ 2 * (4 * N) + 2 * N := Nat.add_le_add (Nat.mul_le_mul_left 2 htail) le_rfl
          _ = 10 * N := by ring
          _ ≤ 10 * N * Dynamic.logLogFactor N :=
              Nat.le_mul_of_pos_right _ (Dynamic.one_le_logLogFactor N)
      calc localMetaLen N * effBucketPosBits N + globalMetaLen N * globalPtrBits N +
            (2 * maxTailItems N) * globalPtrBits N + (2 * N) * 1
          ≤ 54 * N * Dynamic.logLogFactor N + 20 * N * Dynamic.logLogFactor N +
              10 * N * Dynamic.logLogFactor N := by omega
        _ = 84 * (N * Dynamic.logLogFactor N) := by ring
        _ ≤ 84 * ((4 * n) * (4 * Dynamic.logLogFactor n)) :=
            Nat.mul_le_mul_left 84 (Nat.mul_le_mul hN4 hll_N)
        _ = 1344 * n * Dynamic.logLogFactor n := by ring
    have hnum :
        n * (quotientBits U N + valBits V) + localMetaLen N * effBucketPosBits N +
          globalMetaLen N * globalPtrBits N + (2 * maxTailItems N) * globalPtrBits N +
          (2 * N) * 1 + w - 1 ≤
        Dynamic.optBits U V n + 1355 * n * Dynamic.logLogFactor n + w - 1 :=
      Nat.sub_le_sub_right (by linarith only [hitem_bits, hmeta_bits]) 1
    have hdiv := Nat.div_le_div_right (c := w) hnum
    simp only [Dynamic.succinctWords]; omega

/-- **Static `1 · OPT` bit-space bound (`w_mul_compactedEpochWords_le_bits`):**
multiplying `compactedEpochWords U V w N n` by `w` yields at most
`Dynamic.optBits U V n + 1355 * n * Dynamic.logLogFactor n + 442 * w` bits across every valid
epoch (`EpochValid U n N`). -/
theorem w_mul_compactedEpochWords_le_bits {U V w N n : ℕ}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V) (hev : EpochValid U n N) :
    w * compactedEpochWords U V w N n ≤
      Dynamic.optBits U V n + 1355 * n * Dynamic.logLogFactor n + 442 * w := by
  calc w * compactedEpochWords U V w N n
      ≤ w * Dynamic.succinctWords 1355 441 U V w n :=
        Nat.mul_le_mul_left w (compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos hev)
    _ ≤ Dynamic.optBits U V n + 1355 * n * Dynamic.logLogFactor n + (441 + 1) * w :=
        succinctWords_mul_w_le_bits 1355 441 U V w n

/-! ## Section 2: Key Reconstruction and Compacted Representation Invariants -/

/-- Every dense slot `d < n` reconstructs a live `(u, v)` in `s_abs`
injectively and surjectively. -/
theorem reconstructKeyAt_spec {metaBase itemBase U V w N n : ℕ} {θ : QuotHashSeed U N}
    {s_abs : Dictionary.State U} {s_fix s : Memory.State}
    (hvals : Dictionary.ValuesBounded V s_abs) (hNU : N ≤ U)
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hn : totalSlots N (compGmAt metaBase U w N s.mem) = n) :
    (∀ d < n, ∃ hu : reconstructKeyAt metaBase itemBase U V w N n θ s.mem d < U,
      s_abs ⟨reconstructKeyAt metaBase itemBase U V w N n θ s.mem d, hu⟩ =
        some (compValAt itemBase U V w N n s.mem d) ∧
      compValAt itemBase U V w N n s.mem d < V) ∧
    (∀ d₁ < n, ∀ d₂ < n,
      reconstructKeyAt metaBase itemBase U V w N n θ s.mem d₁ =
      reconstructKeyAt metaBase itemBase U V w N n θ s.mem d₂ → d₁ = d₂) ∧
    (∀ u : Fin U, (s_abs u).isSome →
      ∃ d < n, reconstructKeyAt metaBase itemBase U V w N n θ s.mem d = u.val) := by
  obtain ⟨L, hbucket⟩ := hinv.hbucket
  set gm := compGmAt metaBase U w N s.mem
  set td := compTDAt metaBase U w N s.mem
  set dt := compDTAt metaBase U w N s.mem
  set wg := ghostW w
  have hgm_eq : gmAt 0 U V wg N (hashSpace U wg N) s_fix.mem = gm := hcpl.gm_eq.symm
  have hslot : SlotStoreInv N gm := hgm_eq ▸ hbucket.hslot
  have htd : 0 < bucketBits N → TailDenseInv N (gm 0) (gm 1) td dt := fun hb => by
    have hwin := hcpl.win_inv; simp only [Nat.ne_of_gt hb, ↓reduceIte] at hwin; exact hwin
  have hqv_slot {d b j} (hd : d < totalSlots N gm)
      (hphys : physOfDense N gm dt d = slotOf N gm b j) :
      compQuotAt itemBase U V w N n s.mem d =
        quotAt 0 U wg N (hashSpace U wg N) s_fix.mem (slotOf N gm b j) ∧
      compValAt itemBase U V w N n s.mem d =
        valAt 0 U V wg N (hashSpace U wg N) s_fix.mem (slotOf N gm b j) := by
    rw [← hn, ← hphys]
    exact ⟨hcpl.quot_eq d hd, hcpl.val_eq d hd⟩
  have howner : ∀ d < n,
      let b := ownerBucketOfDense N gm dt d
      let j := logicalIdxOfDense N gm dt d
      let key := reconstructKeyAt metaBase itemBase U V w N n θ s.mem d
      b < numBuckets N ∧
      j < bCount N (gmAt 0 U V wg N (hashSpace U wg N) s_fix.mem) b ∧
      denseOfPhys N gm td (slotOf N gm b j) = d ∧
      feistelBucket (bucketBits N) (hValOfSeed U N θ) key = b ∧
      keyQuotient (bucketBits N) key = compQuotAt itemBase U V w N n s.mem d ∧
      compQuotAt itemBase U V w N n s.mem d =
        quotAt 0 U wg N (hashSpace U wg N) s_fix.mem (slotOf N gm b j) ∧
      compValAt itemBase U V w N n s.mem d =
        valAt 0 U V wg N (hashSpace U wg N) s_fix.mem (slotOf N gm b j) := fun d hd => by
    have hd_tot : d < totalSlots N gm := hn ▸ hd
    obtain ⟨hb_lt, hj_lt, hd_eq⟩ := ownerBucketOfDense_lt_and_slotOf hslot htd hd_tot
    obtain ⟨hq_d, hv_d⟩ := hqv_slot hd_tot (physOfDense_eq_slotOf_owner hslot htd hd_tot)
    obtain ⟨hfb_b, hfb_q⟩ := feistelBucket_feistelReconstruct (hValOfSeed U N θ) hb_lt
      (compQuotAt itemBase U V w N n s.mem d)
    exact ⟨hb_lt, hgm_eq.symm ▸ hj_lt, hd_eq, hfb_b, hfb_q, hq_d, hv_d⟩
  refine ⟨fun d hd => ?_, fun d₁ hd₁ d₂ hd₂ heq => ?_, fun u hu => ?_⟩
  · obtain ⟨hb_lt, hj_lt, -, -, -, hq_d, hv_d⟩ := howner d hd
    have hmap := hbucket.hmap_some _ hb_lt _ hj_lt
    simp only [hgm_eq, ← hq_d, ← hv_d, bucketMapOfState] at hmap
    split_ifs at hmap with hcond
    exact ⟨hcond.1, hmap, hvals _ _ hmap⟩
  · obtain ⟨hb₁_lt, hj₁_lt, hd₁_eq, hfb₁_b, hfb₁_q, hq₁, -⟩ := howner d₁ hd₁
    obtain ⟨-, hj₂_lt, hd₂_eq, hfb₂_b, hfb₂_q, hq₂, -⟩ := howner d₂ hd₂
    have hb_eq : ownerBucketOfDense N gm dt d₁ = ownerBucketOfDense N gm dt d₂ := by
      rw [← hfb₁_b, heq, hfb₂_b]
    have hj_eq := hbucket.hnodup_q _ hb₁_lt _ hj₁_lt _ (hb_eq ▸ hj₂_lt) (by
      rw [hgm_eq, ← hq₁, hb_eq, ← hq₂, ← hfb₁_q, heq, hfb₂_q])
    rw [← hd₁_eq, ← hd₂_eq, hb_eq, hj_eq]
  · set b := feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val
    set q := keyQuotient (bucketBits N) u.val
    have hb_lt : b < numBuckets N := feistelBucket_lt (bucketBits N) (hValOfSeed U N θ) u.val
    have hbm_eq := bucketMapOfState_feistelBucket hNU (hValOfSeed U N θ) s_abs u
    obtain ⟨j, hj_lt', hq_j⟩ := (hbucket.hmap_dom b hb_lt q).mp (by rwa [hbm_eq])
    have hj_lt : j < bCount N gm b := hgm_eq ▸ hj_lt'
    obtain ⟨hd_lt, hb_inv, _⟩ := denseOfPhys_slotOf_lt_and_inv hslot htd hb_lt hj_lt
    have hq_d := (hqv_slot hd_lt (physOfDense_denseOfPhys_slotOf hslot htd hb_lt hj_lt)).1
    refine ⟨_, hd_lt.trans_eq hn, ?_⟩
    unfold reconstructKeyAt; dsimp only
    rw [hb_inv, hq_d, ← hgm_eq, hq_j]
    exact feistelReconstruct_feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val

/-- Active compacted epoch invariant at arbitrary `(metaBase, itemBase)` (`s : Memory.State`). -/
structure CompactedSplitRep (metaBase itemBase U V w N n n_init : ℕ)
    (θ : QuotHashSeed U N) (s_abs : Dictionary.State U) (s : Memory.State) : Prop where
  root_hdr : RootHeaderValid U V w N n n_init metaBase s.mem
  params_stored : EpochParamsStored U V w N metaBase s.mem
  hash_rep : ReducedKWise.Rep (metaBase + epochHdrWords) w (qBits U N) (hashB N)
    (totalMicroBits N) 3 θ s.mem
  card_eq : (Dictionary.dom s_abs).card = n
  vals_lt : Dictionary.ValuesBounded V s_abs
  coupled : ∃ s_fix : Memory.State,
    DictStateInv U V (ghostW w) N 0 θ s_abs s_fix ∧
    totalSlots N (compGmAt metaBase U w N s.mem) = n ∧
    FixedCoupled metaBase itemBase U V w N s_fix s

/-- Live resting representation invariant on `SData r` (`metaBase = base`, exact `x.frontier`). -/
structure CompactedRep {r : ℕ} (U V w N n n_init base : ℕ)
    (s_abs : Dictionary.State U) (x : SData r) : Prop where
  bounded : SingleBounded w x
  frontier_eq : x.frontier = base + compactedEpochWords U V w N n
  root_hdr : RootHeaderValid U V w N n n_init base x.mem
  fits_U : Fits w U
  pos_U : 0 < U
  pos_V : 0 < V
  card_eq : (Dictionary.dom s_abs).card = n
  vals_lt : Dictionary.ValuesBounded V s_abs
  epoch_inv : EpochValid U n N
  active_inv : 0 < n → ∃ θ : QuotHashSeed U N,
    CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩

/-- An empty dictionary state (`n = 0`, `N = 0`) satisfies `CompactedRep`. -/
theorem compactedRep_empty {r : ℕ} {U V w base : ℕ} {x : SData r}
    (hx : SingleBounded w x) (hfr : x.frontier = base + 8)
    (hhdr : RootHeaderValid U V w 0 0 0 base x.mem) :
    CompactedRep U V w 0 0 0 base (Dictionary.empty U) x :=
  ⟨hx, by simp [compactedEpochWords, rootHdrWords, hfr], hhdr, hhdr.fits_U, hhdr.pos_U, hhdr.pos_V,
    by simp only [Dictionary.dom_empty, Finset.card_empty], (fun _ _ h => nomatch h),
    Or.inl ⟨rfl, rfl⟩, fun hn0 => (Nat.not_lt_zero 0 hn0).elim⟩

/-- An active compacted epoch split representation yields a resting `CompactedRep`. -/
theorem compactedRep_of_split {r : ℕ} {U V w N n n_init base : ℕ} {θ : QuotHashSeed U N}
    {s_abs : Dictionary.State U} {x : SData r}
    (hx : SingleBounded w x)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hepoch : EpochValid U n N)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩) :
    CompactedRep U V w N n n_init base s_abs x :=
  ⟨hx, hfr, hsplit.root_hdr, hsplit.root_hdr.fits_U, hsplit.root_hdr.pos_U, hsplit.root_hdr.pos_V,
    hsplit.card_eq, hsplit.vals_lt, hepoch, fun _ => ⟨θ, hsplit⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
