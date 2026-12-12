/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Cycle
import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Realize
import CslibFrontier.Tactic.Realize

/-!
# Bit-Packed Specialization of Two-Pass Value Permutation (`permutePackedProg`)

Instantiates the generic higher-order `twoPassValPermProg` routine for permuting a bit-packed
value array `valsBase` (of capacity `cap`, width `valBits`) according to a bit-packed destination
index table `dstBase` (of length `len`, width `idxBits`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PackedPermEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.encPackedPermEnv`: 7-word layout of the packed value and
  destination arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PermutePackedPre`: specialized `Memory.Prog` and
  exact-basis realization precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg_framedTriple`: framed triple with
  cost `a.doneWords + 84 * a.len` and frame `a.doneReg ∪ p.valsReg`.
* `Cslib.DataStructure.Dictionary.WordRAM.realizes_permutePackedProg`: uniform exact-basis
  realization of `permutePackedProg`.

## Implementation notes

* When `valBits = 0`, both `valsReg` and `dstReg` collapse to `∅` and both slot operations become
  no-ops (`pure 0` / `pure ()`), allowing zero-width payloads without requiring disjointness or
  frontier bounds on unused bases.
* Slot reader and writer safety preconditions (`PermReadSafe`, `PermWriteSafe`) are modeled as
  `Prop`-valued structures with named fields.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Environment for permuting a bit-packed value array using a packed `dst` index table. -/
structure PackedPermEnv where
  /-- Base address of the packed value array of capacity `cap`. -/
  valsBase : ℕ
  /-- Base address of the packed destination-index array of length `len`. -/
  dstBase : ℕ
  /-- Number of value slots in `valsBase` (`len ≤ cap`). -/
  cap : ℕ
  /-- Number of active items to permute. -/
  len : ℕ
  /-- Bit-width per value (`≤ w`; when `0`, value I/O is skipped). -/
  valBits : ℕ
  /-- Bit-width per destination index (`≤ w`). -/
  idxBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 7-word encoding of `PackedPermEnv`. -/
word_enc_structure encPackedPermEnv : PackedPermEnv where
  valsBase : wordWords,
  dstBase : wordWords,
  cap : wordWords,
  len : wordWords,
  valBits : wordWords,
  idxBits : wordWords,
  w : wordWords

instance : WordEncoding PackedPermEnv := ⟨7, encPackedPermEnv⟩

namespace PackedPermEnv

/-- Word region occupied by `valsBase` (empty when `valBits = 0`). -/
@[expose, region_simps] def valsReg (p : PackedPermEnv) : Set ℕ :=
  if 0 < p.valBits then Set.Ico p.valsBase (p.valsBase + packedWords p.cap p.valBits p.w) else ∅

/-- Word region occupied by `dstBase` (empty when `valBits = 0`). -/
@[expose, region_simps] def dstReg (p : PackedPermEnv) : Set ℕ :=
  if 0 < p.valBits then Set.Ico p.dstBase (p.dstBase + packedWords p.len p.idxBits p.w) else ∅

end PackedPermEnv

private def permReadProg (x : PackedPermEnv × ℕ) : Memory.Prog ℕ :=
  if 0 < x.1.valBits then
    readPackedGenProg (((x.1.valsBase, 0), (x.1.valBits, x.1.w)), x.2)
  else
    pure 0

private def permWriteProg (x : (PackedPermEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  if 0 < x.1.1.valBits then do
    let d ← readPackedGenProg (((x.1.1.dstBase, 0), (x.1.1.idxBits, x.1.1.w)), x.1.2)
    writePackedGenProg ((((x.1.1.valsBase, 0), (x.1.1.valBits, x.1.1.w)), d), x.2)
  else
    pure ()

private structure PermReadSafe (w : ℕ) (x : PackedPermEnv × ℕ) (s : Memory.State) : Prop where
  w_eq : 0 < x.1.valBits → x.1.w = w
  w_pos : 0 < x.1.valBits → 0 < w
  valBits_le : 0 < x.1.valBits → x.1.valBits ≤ w
  idx_lt : 0 < x.1.valBits → x.2 < x.1.cap
  vals_le_frontier : 0 < x.1.valBits →
    x.1.valsBase + packedWords x.1.cap x.1.valBits w ≤ s.frontier

private structure PermWriteSafe (w : ℕ) (x : (PackedPermEnv × ℕ) × ℕ) (s : Memory.State) :
    Prop where
  w_eq : 0 < x.1.1.valBits → x.1.1.w = w
  w_pos : 0 < x.1.1.valBits → 0 < w
  idxBits_le : 0 < x.1.1.valBits → x.1.1.idxBits ≤ w
  valBits_le : 0 < x.1.1.valBits → x.1.1.valBits ≤ w
  idx_lt : 0 < x.1.1.valBits → x.1.2 < x.1.1.len
  dst_lt : 0 < x.1.1.valBits → readPacked x.1.1.dstBase x.1.1.idxBits w s.mem x.1.2 < x.1.1.cap
  dst_le_frontier : 0 < x.1.1.valBits →
    x.1.1.dstBase + packedWords x.1.1.len x.1.1.idxBits w ≤ s.frontier
  vals_le_frontier : 0 < x.1.1.valBits →
    x.1.1.valsBase + packedWords x.1.1.cap x.1.1.valBits w ≤ s.frontier

/-- In-place permutation of bit-packed values at `p.valsBase` along `p.dstBase`. -/
def permutePackedProg (d : ValPermArrays × PackedPermEnv) : Memory.Prog Unit :=
  twoPassValPermProg permReadProg permWriteProg d

/-- Precondition of `permutePackedProg` for exact-basis realization. -/
def PermutePackedPre (w : ℕ) (d : ValPermArrays × PackedPermEnv) (s : Memory.State) : Prop :=
  TwoPassValPermPre permReadProg permWriteProg PermReadSafe PermWriteSafe w d s

section PackedProofs

private theorem realizes_permReadProg :
    Realizes .exact permReadProg WordEncoding.encode WordEncoding.encode PermReadSafe
      (fun _ _ => 0) := by
  unfold permReadProg
  realize [realizes_readPackedGen]
  rcases d with ⟨p, idx⟩
  have hv0 : 0 < p.valBits := by omega
  exact ⟨p.cap, (h.w_eq hv0).symm, h.w_pos hv0, h.valBits_le hv0, h.idx_lt hv0,
    hmem.frontier_fits.of_le (h.vals_le_frontier hv0)⟩

private theorem realizes_permWriteProg :
    Realizes .exact permWriteProg WordEncoding.encode WordEncoding.encode PermWriteSafe
      (fun _ _ => 0) := by
  unfold permWriteProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨p, idx⟩, val⟩
    have hv0 : 0 < p.valBits := by omega
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact ⟨p.len, (h.w_eq hv0).symm, h.w_pos hv0, h.idxBits_le hv0, h.idx_lt hv0,
        hmem.frontier_fits.of_le (h.dst_le_frontier hv0)⟩
    | exact ⟨p.cap, (h.w_eq hv0).symm, h.w_pos hv0, h.valBits_le hv0, (h.w_eq hv0) ▸ h.dst_lt hv0,
        hmem.frontier_fits.of_le (h.vals_le_frontier hv0)⟩

variable {w : ℕ} {s₀ : Memory.State} {a : ValPermArrays} {nF : Fin a.len → Option (Fin a.len)}
  {p : PackedPermEnv} {dstIdx : Fin p.len → Fin p.cap}

private theorem permutePacked_write_spec
    (hl : a.len = p.len) (hw : p.w = w) (hw_pos : 0 < w)
    (hvB : p.valBits ≤ w) (hiB : p.idxBits ≤ w) (hinj : Function.Injective dstIdx)
    (hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier)
    (hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier)
    (hv_d : Disjoint p.valsReg p.dstReg)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val)
    {t : Memory.State} (i : Fin a.len) (v : ℕ)
    (htfr : t.frontier = s₀.frontier) (hwt : Memory.WellFormed w t)
    (hdst_t : 0 < p.valBits → ∀ j : Fin p.len,
      readPacked p.dstBase p.idxBits w t.mem j.val = (dstIdx j).val)
    (hv_ok : v < 2 ^ p.valBits) :
    PermWriteSafe w ((p, i.val), v) t ∧
    Memory.FramedTriple w t (permWriteProg ((p, i.val), v)) 6 p.valsReg fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed w t') ∧
      (t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (0 < p.valBits → ∀ j : Fin p.len,
          readPacked p.dstBase p.idxBits w t'.mem j.val = (dstIdx j).val)) ∧
      readPacked p.valsBase p.valBits w t'.mem (dstIdx (i.cast hl)).val = v ∧
      (∀ j ≠ i, readPacked p.valsBase p.valBits w t'.mem (dstIdx (j.cast hl)).val =
        readPacked p.valsBase p.valBits w t.mem (dstIdx (j.cast hl)).val) ∧
      (∀ j, nF i ≠ some j → readPacked p.valsBase p.valBits w t'.mem j.val =
        readPacked p.valsBase p.valBits w t.mem j.val) := by
  refine ⟨⟨fun _ => hw, fun _ => hw_pos, fun _ => hiB, fun _ => hvB, fun _ => hl ▸ i.isLt,
      fun hv0 => (hdst_t hv0 (i.cast hl)) ▸ (dstIdx (i.cast hl)).isLt,
      fun hv0 => htfr.symm ▸ hdst_fr hv0, fun hv0 => htfr.symm ▸ hvals_fr hv0⟩, ?_⟩
  unfold permWriteProg
  dsimp only
  by_cases hv0 : 0 < p.valBits
  · -- Positive value width: read `dst[i]`, write `v` into `vals[dst[i]]`, and verify frame
    rw [ite_eq_left hv0, hw]
    have hr_d := framedTriple_readPacked0 (base := p.dstBase) (k := p.idxBits)
      (s := t) (N := p.len) (idx := i.val) hw_pos (hl ▸ i.isLt) (htfr.symm ▸ hdst_fr hv0)
    have hidx_eq : readPacked p.dstBase p.idxBits w t.mem i.val =
        (dstIdx (i.cast hl)).val := hdst_t hv0 (i.cast hl)
    have hw_v : Memory.FramedTriple w t
        (writePackedGenProg ((((p.valsBase, 0), (p.valBits, w)), (dstIdx (i.cast hl)).val), v))
        4 p.valsReg fun r t' =>
          r = () ∧ t' = ⟨writePacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val v,
            t.frontier⟩ :=
      (framedTriple_writePacked0 (base := p.valsBase) (k := p.valBits)
        (S := p.valsReg) (s := t) (N := p.cap) (idx := (dstIdx (i.cast hl)).val) (val := v)
        hw_pos hvB (dstIdx (i.cast hl)).isLt hwt (htfr.symm ▸ hvals_fr hv0)
        (fun x hx => by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)).mono le_rfl
        fun _ _ h => ⟨rfl, h.2⟩
    framed_walk [hidx_eq]
    refine ⟨⟨rfl, hwt.frontier_fits, writePacked_lt_two_pow hvB hwt.mem_fits _ _⟩,
      ⟨htfr, ⟨hwt.frontier_fits, writePacked_lt_two_pow hvB hwt.mem_fits _ _⟩, fun _ j => ?_⟩,
      ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [readPacked_writePacked_ico_disjoint hw_pos j.isLt (dstIdx (i.cast hl)).isLt
        (by simpa [PackedPermEnv.dstReg, PackedPermEnv.valsReg, hv0, hw] using hv_d.symm),
        hdst_t hv0 j]
    · exact readPacked_writePacked_self _ _ _ _ _ hv_ok
    · refine readPacked_writePacked_of_ne hw_pos _ (fun heq => hj ?_) _
      exact Fin.ext (by simpa using congrArg Fin.val (hinj (Fin.ext heq)))
    · refine readPacked_writePacked_of_ne hw_pos _ (fun heq => hj ?_) _
      exact (hnF (i.cast hl) j).mpr heq.symm
  · -- Zero value width: write is a no-op and every 0-bit read equals `0`
    rw [ite_eq_right hv0]
    have hv0' : p.valBits = 0 := by omega
    have hv_zero : v = 0 := by simpa [hv0'] using hv_ok
    have h0 : readPacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val = 0 := by
      rw [hv0', readPacked_zero_bits]
    exact .pure ⟨⟨rfl, hwt⟩, ⟨htfr, hwt, fun h => absurd h hv0⟩,
      by rw [hv_zero, h0], fun _ _ => rfl, fun _ _ => rfl⟩

private theorem permutePacked_slotRelocSpec
    (hl : a.len = p.len) (hw : p.w = w) (hw_pos : 0 < w)
    (hc : p.len ≤ p.cap) (hvB : p.valBits ≤ w) (hiB : p.idxBits ≤ w)
    (hinj : Function.Injective dstIdx)
    (hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier)
    (hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier)
    (hfr : ∀ x ∈ p.valsReg ∪ p.dstReg, x < s₀.frontier)
    (hdisj_arr : Disjoint p.valsReg a.arrReg) (hv_d : Disjoint p.valsReg p.dstReg)
    (hv_dn : Disjoint p.valsReg a.doneReg) (hd_dn : Disjoint p.dstReg a.doneReg)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val) :
    SlotRelocSpec permReadProg permWriteProg PermReadSafe PermWriteSafe
      w a p nF p.valsReg
      (fun t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (0 < p.valBits → ∀ i : Fin p.len,
          readPacked p.dstBase p.idxBits w t.mem i.val = (dstIdx i).val))
      (fun v => v < 2 ^ p.valBits)
      (fun i t => readPacked p.valsBase p.valBits w t.mem i.val)
      (fun i t => readPacked p.valsBase p.valBits w t.mem (dstIdx (i.cast hl)).val) 2 6 := by
  refine ⟨hdisj_arr, ?_, ?_, ?_⟩
  · -- Modifying `doneReg` preserves `dst`, `oV`, and `nV` by region disjointness
    intro t t' ⟨htfr, _, hdst_t⟩ hwt' ht'fr hmod
    refine ⟨⟨ht'fr.trans htfr, hwt', fun hv0 i => ?_⟩, fun i => ?_, fun i => ?_⟩
    · rw [← hdst_t hv0 i]
      exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hd_dn.symm
        (htfr ▸ hfr x (Or.inr (by simpa [PackedPermEnv.dstReg, hv0, hw] using hx)))
        (by simpa [PackedPermEnv.dstReg, hv0, hw] using hx)) i.isLt
    · rcases Nat.eq_zero_or_pos p.valBits with hv0 | hv0
      · simp [hv0, readPacked_zero_bits]
      · exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hv_dn.symm
          (htfr ▸ hfr x (Or.inl (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)))
          (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)) (i.isLt.trans_le (hl ▸ hc))
    · rcases Nat.eq_zero_or_pos p.valBits with hv0 | hv0
      · simp [hv0, readPacked_zero_bits]
      · exact readPacked_congr hw_pos (fun x hx => hmod.mem_eq_of_disjoint hv_dn.symm
          (htfr ▸ hfr x (Or.inl (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)))
          (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)) (dstIdx (i.cast hl)).isLt
  · -- Read specification for `permReadProg`
    intro t i ⟨htfr, _, _⟩ _
    refine ⟨⟨fun _ => hw, fun _ => hw_pos, fun _ => hvB,
      fun _ => Nat.lt_of_lt_of_le (hl ▸ i.isLt) hc, fun hv0 => htfr.symm ▸ hvals_fr hv0⟩, ?_⟩
    unfold permReadProg
    dsimp only
    by_cases hv0 : 0 < p.valBits
    · rw [ite_eq_left hv0, hw]
      exact framedTriple_readPacked0 (base := p.valsBase) (k := p.valBits)
        (N := p.cap) hw_pos (Nat.lt_of_lt_of_le (hl ▸ i.isLt) hc) (htfr.symm ▸ hvals_fr hv0)
    · rw [ite_eq_right hv0]
      have hv0' : p.valBits = 0 := by omega
      have h0 : readPacked p.valsBase p.valBits w t.mem i.val = 0 := by
        rw [hv0', readPacked_zero_bits]
      exact .pure ⟨h0.symm, rfl⟩
  · -- Write specification delegates to `permutePacked_write_spec`
    intro t i v ⟨htfr, hwt, hdst_t⟩ _ hv_ok
    exact permutePacked_write_spec hl hw hw_pos hvB hiB hinj hvals_fr hdst_fr hv_d hnF i v
      htfr hwt hdst_t hv_ok

end PackedProofs

/-- Framed correctness-and-cost triple for `permutePackedProg`. -/
theorem permutePackedProg_framedTriple {w : ℕ} {s₀ : Memory.State}
    {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    (hwf : Memory.WellFormed w s₀) (ha : ValPermArraysValid w a nF pF s₀)
    (hg : ValPermGraph a.len nF pF) {p : PackedPermEnv} {dstIdx : Fin p.len → Fin p.cap}
    (hl : a.len = p.len) (hw : p.w = w) (hvB : p.valBits ≤ w)
    (hiB : p.idxBits ≤ w) (hinj : Function.Injective dstIdx)
    (hfr : ∀ x ∈ p.valsReg ∪ p.dstReg, x < s₀.frontier)
    (hv_d : Disjoint p.valsReg p.dstReg) (hv_arr : Disjoint p.valsReg a.arrReg)
    (hd_dn : Disjoint p.dstReg a.doneReg)
    (hdst : 0 < p.valBits → ∀ i : Fin p.len,
      readPacked p.dstBase p.idxBits w s₀.mem i.val = (dstIdx i).val)
    (hnF : ∀ i j, nF (i.cast hl.symm) = some j ↔ (dstIdx i).val = j.val) :
    PermutePackedPre w (a, p) s₀ ∧
    Memory.FramedTriple w s₀ (permutePackedProg (a, p)) (a.doneWords + 84 * a.len)
      (a.doneReg ∪ p.valsReg) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        ∀ i : Fin p.len,
          readPacked p.valsBase p.valBits w t.mem (dstIdx i).val =
            readPacked p.valsBase p.valBits w s₀.mem i.val := by
  have hc : p.len ≤ p.cap := by simpa using Fintype.card_le_of_injective dstIdx hinj
  have hv_dn : Disjoint p.valsReg a.doneReg :=
    Disjoint.mono_right (fun _ h => Or.inr h) hv_arr
  have hvals_fr : 0 < p.valBits → p.valsBase + packedWords p.cap p.valBits w ≤ s₀.frontier :=
    fun hv0 => packedWords_add_le_of_subset
      (fun _ hx => Or.inl (by simpa [PackedPermEnv.valsReg, hv0, hw] using hx)) hfr
  have hdst_fr : 0 < p.valBits → p.dstBase + packedWords p.len p.idxBits w ≤ s₀.frontier :=
    fun hv0 => packedWords_add_le_of_subset
      (fun _ hx => Or.inr (by simpa [PackedPermEnv.dstReg, hv0, hw] using hx)) hfr
  have hspec := permutePacked_slotRelocSpec hl hw ha.w_pos hc hvB hiB hinj hvals_fr hdst_fr
    hfr hv_arr hv_d hv_dn hd_dn hnF
  obtain ⟨hpre, hft⟩ := twoPassValPermProg_framedTriple hwf ha hg ⟨rfl, hwf, hdst⟩
    (fun i => readPacked_lt _ _ _ _ _) hspec
  refine ⟨hpre, hft.mono (by omega) fun _ t ⟨htp, _, hres⟩ => ⟨htp, fun i => ?_⟩⟩
  simpa using hres (i.cast hl.symm)

/-- Uniform exact-basis realization of `permutePackedProg`. -/
theorem realizes_permutePackedProg :
    Realizes .exact permutePackedProg WordEncoding.encode WordEncoding.encode PermutePackedPre
      (fun _ _ => 0) :=
  realizes_twoPassValPermProg encPackedPermEnv realizes_permReadProg realizes_permWriteProg

end Cslib.DataStructure.Dictionary.WordRAM

end
