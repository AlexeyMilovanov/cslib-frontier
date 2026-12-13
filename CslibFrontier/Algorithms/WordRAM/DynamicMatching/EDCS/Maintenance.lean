/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.EdgeUpdate

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.OverfullScan
import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.ScanGEdges
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Lazy-Scan EDCS Maintenance Subroutines on the Word RAM

This module assembles the outer lazy-scan Edge-Degree Constrained Subgraph (EDCS) maintenance loop
(`maintainCode`) on top of the modular Word-RAM maintenance subroutines and re-exports the edge
update surface (`MaintMod`, `MaintFrame`, `addToHCode`, `exec_addToHCode`, `removeFromHCode`,
`exec_removeFromHCode`) with exact integer potential accounting against `memPotMaint`.

## Submodules

* `EDCS.Maintenance.AdjH`: fixed-stride `H`-adjacency insertion/deletion and conditional lazy-scan
  queueing (`AdjSideInv`, `adjHAddSideCode`, `adjHRemSideCode`, `maybePushScCode`).
* `EDCS.Maintenance.EdgeUpdate`: `MaintMod`, `MaintFrame`, `addToHCode`, `removeFromHCode`, and
  their execution and potential certificates (`exec_addToHCode`, `exec_removeFromHCode`).
* `EDCS.Maintenance.ScanStack`: shared work-stack pop (`popWorkStackCode`), register bundle
  (`MaintRegs`), endpoint degree-sum load, and `EDCSMaintInv` transport across stack pops.
* `EDCS.Maintenance.OverfullScan`: overfull-vertex queue drain (`overfullScanSideCode`).
* `EDCS.Maintenance.ScanGEdges`: lazy `G`-incident edge scan (`scanGEdgesSideCode`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.maintainCode`: outer lazy-scan EDCS maintenance
  loop draining all four work stacks.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_maintainCode`: termination, invariant
  restoration, empty-stack postcondition, and amortized potential bound for `maintainCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

attribute [local wram_arith] Params.space Params.wordBound
  sOvLLen sOvRLen sScLLen sScRLen aLeftBase aRightBase aAdjHL aAdjHR aHK

/-- Compute `rWork := ovLLen + ovRLen + scLLen + scRLen` (`15` insts). -/
private def calcWorkCode : Code .standard 48 :=
  .seq (loadHdr rWork sOvLLen)
    (.seq (loadHdr rVal sOvRLen)
      (.seq (ram[ rWork ← rWork + rVal ])
        (.seq (loadHdr rVal sScLLen)
          (.seq (ram[ rWork ← rWork + rVal ])
            (.seq (loadHdr rVal sScRLen)
              (ram[ rWork ← rWork + rVal ]))))))

private def maintainBody : Code .standard 48 :=
  .seq (loadHdr rVal sOvLLen)
    (.seq (.branch (.lt rZero rVal) (overfullScanSideCode true)
      (.seq (loadHdr rVal sOvRLen)
        (.branch (.lt rZero rVal) (overfullScanSideCode false)
          (.seq (loadHdr rVal sScLLen)
            (.branch (.lt rZero rVal) (scanGEdgesSideCode true)
              (scanGEdgesSideCode false))))))
      calcWorkCode)

/-- Full lazy-scan EDCS maintenance loop draining all four work stacks. -/
def maintainCode : Code .standard 48 :=
  .seq (loadHdr rBeta sBeta)
    (.seq (loadHdr rBetaScan sBetaScan)
      (.seq (loadHdr rGamma sGamma)
        (.seq calcWorkCode
          (.loop (.lt rZero rWork) maintainBody))))

private theorem exec_calcWorkCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hs : SubgraphInv P base x.mem) :
    ∃ y, ExecWithin w calcWorkCode x y 15 ∧ y.mem = x.mem ∧ y.regs rBase = base ∧
      y.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
        x.mem (base + sScLLen) + x.mem (base + sScRLen) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → y.regs i = x.regs i) := by
  have h1 := hs.ovLLen_le
  have h2 := hs.ovRLen_le
  have h3 := hs.scLLen_le
  have h4 := hs.scRLen_le
  have hfk := fits_aHK hw
  have hfit_sum : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
      x.mem (base + sScLLen) + x.mem (base + sScRLen)) := by wram_omega
  have hadd (slot acc : ℕ) (s : Data 48) (hsb : s.regs rBase = base) (hsw : s.regs rWork = acc)
      (hsm : s.mem = x.mem) (hslot : slot < 64)
      (hfit_acc : Fits w (acc + x.mem (base + slot))) :
      ∃ s1 s2, ExecWithin w (loadHdr rVal slot) s s1 3 ∧
        ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) s1 s2 1 ∧
        s2.mem = x.mem ∧ s2.regs rBase = base ∧ s2.regs rWork = acc + x.mem (base + slot) ∧
        (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → s2.regs i = s.regs i) := by
    obtain ⟨s1, e1, m1, b1, rv1, rr1⟩ :=
      exec_loadHdr_step (dst := rVal) (slot := slot) (by decide) hsb (fits_hdr hw hslot)
    rw [hsm] at rv1
    have e2 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) s1
        (s1.set rWork (acc + x.mem (base + slot))) 1 := by
      refine WP.execWithin ?_
      have hrw : s1.regs rWork = acc := (rr1 rWork (by decide) (by decide)).trans hsw
      wram_exec [hrw, rv1, hfit_acc]
      rfl
    refine ⟨s1, _, e1, e2, m1.trans hsm, by wram_simp [b1], by wram_simp, fun i h1' h2' h3' => ?_⟩
    simp only [Data.set]
    update_simp
    exact rr1 i h1' h2'
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ :=
    exec_loadHdr_step (dst := rWork) (slot := sOvLLen) (by decide) hb (fits_hdr hw (by decide))
  obtain ⟨x2, x3, e2, e3, m3, b3, rw3, rr3⟩ :=
    hadd sOvRLen _ x1 b1 rv1 m1 (by decide) (by fits)
  obtain ⟨x4, x5, e4, e5, m5, b5, rw5, rr5⟩ :=
    hadd sScLLen _ x3 b3 rw3 m3 (by decide) (by fits)
  obtain ⟨x6, x7, e6, e7, m7, b7, rw7, rr7⟩ := hadd sScRLen _ x5 b5 rw5 m5 (by decide) hfit_sum
  exact ⟨x7, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), m7, b7, rw7,
    fun i h1' h2' h3' =>
      (rr7 i h1' h2' h3').trans ((rr5 i h1' h2' h3').trans
        ((rr3 i h1' h2' h3').trans (rr1 i h1' h3')))⟩

private theorem exec_maintainLoop {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x₀ : Data 48} (hregs₀ : MaintRegs P base x₀)
    (hwk₀ : x₀.regs rWork = x₀.mem (base + sOvLLen) + x₀.mem (base + sOvRLen) +
      x₀.mem (base + sScLLen) + x₀.mem (base + sScRLen))
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hm₀ : EDCSMaintInv P base x₀.mem) :
    ∃ y T, ExecWithin w (.loop (.lt rZero rWork) maintainBody) x₀ y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      MaintFrame P base x₀.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x₀.mem + 2 := by
  let I : Data 48 → Prop := fun s =>
    MaintRegs P base s ∧
    s.regs rWork = s.mem (base + sOvLLen) + s.mem (base + sOvRLen) +
      s.mem (base + sScLLen) + s.mem (base + sScRLen) ∧
    MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧ EDCSMaintInv P base s.mem
  let Φ : Data 48 → ℕ := fun s => memPotMaint P base s.mem
  have hbody : ∀ x, I x → (Cond.lt rZero rWork).Holds x →
      ∃ y T, ExecWithin w maintainBody x y T ∧ I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x ⟨hregs, hwk, hmf₀, hs, hm⟩ hc_loop
    have hhdr := hmf₀.hdr hhdr₀
    have hp := hmf₀.pool hp₀
    rw [Cond.holds_lt, hregs.h0] at hc_loop
    have hload_slot (slot : ℕ) (hsl : slot < 64) {s : Data 48} (hms : s.mem = x.mem)
        (hbs' : s.regs rBase = base)
        (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i) :
        ∃ s', ExecWithin w (loadHdr rVal slot) s s' 3 ∧ s'.mem = x.mem ∧ s'.regs rBase = base ∧
          s'.regs rVal = x.mem (base + slot) ∧ s'.regs rZero = 0 ∧
          (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s'.regs i = x.regs i) := by
      obtain ⟨s', es, ms, bs, rvs, rrs⟩ := exec_loadHdr_step (w := w) (base := base)
        (slot := slot) (dst := rVal) (x := s) (by decide) hbs' (fits_hdr hw hsl)
      have hrrs' : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s'.regs i = x.regs i :=
        fun i h1' h2' => (rrs i h1' h2').trans (hrrs i h1' h2')
      exact ⟨s', es, ms.trans hms, bs, hms ▸ rvs,
        (hrrs' rZero (by decide) (by decide)).trans hregs.h0, hrrs'⟩
    obtain ⟨x1, e1, m1, b1, rv1, h0_1, rr1⟩ :=
      hload_slot sOvLLen (by decide) rfl hregs.hb (fun _ _ _ => rfl)
    let Post : Data 48 → Prop := fun z =>
      MaintRegs P base z ∧ MaintFrame P base x.mem z.mem ∧ SubgraphInv P base z.mem ∧
      EDCSMaintInv P base z.mem
    have hdisp_call (isOv isLeft : Bool) {s : Data 48} (hms : s.mem = x.mem)
        (hbs' : s.regs rBase = base)
        (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i)
        (hpos : 0 < x.mem (base + stackLenSlot isOv isLeft)) :
        ∃ z Tz, ExecWithin w
            (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) s z Tz ∧
          Post z ∧ Tz + 35 + memPotMaint P base z.mem ≤ memPotMaint P base x.mem := by
      have hrs := hregs.of_eq hbs' fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hrrs _ (by decide) (by decide)
      cases isOv
      · obtain ⟨z, Tz, ez, hrz, hmfz, hsz, hmz, hpotz⟩ := exec_scanGEdgesSideCode
          (isLeft := isLeft) hw hrs (hms ▸ hhdr) (hms ▸ hp) (hms ▸ hs) (hms ▸ hm) (hms ▸ hpos)
        exact ⟨z, Tz, ez, ⟨hrz, hms ▸ hmfz, hsz, hmz⟩, hms ▸ hpotz⟩
      · obtain ⟨z, Tz, ez, hrz, hmfz, hsz, hmz, hpotz⟩ := exec_overfullScanSideCode
          (isLeft := isLeft) hw hrs (hms ▸ hhdr) (hms ▸ hp) (hms ▸ hs) (hms ▸ hm) (hms ▸ hpos)
        exact ⟨z, Tz, ez, ⟨hrz, hms ▸ hmfz, hsz, hmz⟩, hms ▸ hpotz⟩
    have htry_disp (isOv isLeft : Bool) (b : ℕ) (hb_le : b + 2 ≤ 35)
        {s : Data 48} {cElse : Code .standard 48} (hms : s.mem = x.mem)
        (hbs' : s.regs rBase = base)
        (hrv : s.regs rVal = x.mem (base + stackLenSlot isOv isLeft)) (h0s : s.regs rZero = 0)
        (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i)
        (helse : ¬0 < x.mem (base + stackLenSlot isOv isLeft) →
          ∃ z Tz, ExecWithin w cElse s z Tz ∧ Post z ∧
            Tz + (b + 2) + memPotMaint P base z.mem ≤ memPotMaint P base x.mem) :
        ∃ z Tz, ExecWithin w (.branch (.lt rZero rVal)
            (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) cElse)
            s z Tz ∧
          Post z ∧ Tz + b + memPotMaint P base z.mem ≤ memPotMaint P base x.mem := by
      by_cases hp' : 0 < x.mem (base + stackLenSlot isOv isLeft)
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := hdisp_call isOv isLeft hms hbs' hrrs hp'
        exact ⟨z, Tz + 1, ez.branch_pos ((Cond.holds_lt ..).mpr (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := helse hp'
        exact ⟨z, Tz + 2, ez.branch_neg (mt (Cond.holds_lt ..).mp (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
    obtain ⟨x2, T2, e2, ⟨hregs2, hmf2, hs2, hm2⟩, hpot2⟩ :=
      htry_disp true true 20 (by omega) m1 b1 rv1 h0_1 rr1 fun h1p => by
        obtain ⟨x2, e2, hm2, b2, rv2, h0_2, hrr2⟩ := hload_slot sOvRLen (by decide) m1 b1 rr1
        obtain ⟨z, Tz, ez, hpz, hpotz⟩ :=
          htry_disp true false 25 (by omega) hm2 b2 rv2 h0_2 hrr2 fun h2p => by
            obtain ⟨x3, e3, hm3, b3, rv3, h0_3, hrr3⟩ :=
              hload_slot sScLLen (by decide) hm2 b2 hrr2
            obtain ⟨z, Tz, ez, hpz, hpotz⟩ :=
              htry_disp false true 30 (by omega) hm3 b3 rv3 h0_3 hrr3 fun h3p => by
                obtain ⟨z, Tz, ez, hpz, hpotz⟩ := hdisp_call false false hm3 b3 hrr3 (by
                  dsimp only [stackLenSlot] at h1p h2p h3p ⊢
                  rw [hwk] at hc_loop
                  omega)
                exact ⟨z, Tz, ez, hpz, by omega⟩
            exact ⟨z, 3 + Tz, e3.seq ez, hpz, by omega⟩
        exact ⟨z, 3 + Tz, e2.seq ez, hpz, by omega⟩
    obtain ⟨x3, e3, m3, b3, hwk3, rr3⟩ := exec_calcWorkCode hw hregs2.hb hs2
    exact ⟨x3, 3 + (T2 + 15), e1.seq (e2.seq e3),
      ⟨hregs2.of_eq b3 fun i hi => by
         rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact rr3 _ (by decide) (by decide)
           (by decide),
       m3.symm ▸ hwk3, m3.symm ▸ hmf₀.trans hmf2, m3 ▸ hs2, m3 ▸ hm2⟩,
      by
        dsimp only [Φ]
        rw [m3]
        omega⟩
  obtain ⟨y, T, he_loop, ⟨hyregs, hywk, hymf, hys, hym⟩, hnc, hΦ⟩ :=
    ExecWithin.loop_potential_retain I Φ hbody
      ⟨hregs₀, hwk₀, MaintFrame.refl, hs₀, hm₀⟩
  rw [Cond.holds_lt, hyregs.h0] at hnc
  exact ⟨y, T, he_loop, hyregs.hb, hyregs.h0, hyregs.h1, hymf, hys, hym,
    by omega, by omega, by omega, by omega, by
      dsimp only [Φ] at hΦ
      omega⟩

/-- Execution certificate for `maintainCode`: terminates and drains all four lazy-scan maintenance
work stacks (`ovStackL/R`, `scStackL/R`) while preserving `MaintFrame`, `SubgraphInv`, and
`EDCSMaintInv`, with total step count `T` satisfying
`T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26`. -/
theorem exec_maintainCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hm : EDCSMaintInv P base x.mem) :
    ∃ y T, ExecWithin w maintainCode x y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26 := by
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sBeta) (dst := rBeta) (by decide) hb (fits_hdr hw (by decide))
  rw [hhdr.hBeta] at rv1
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sBetaScan) (dst := rBetaScan) (by decide) b1 (fits_hdr hw (by decide))
  rw [m1, hhdr.hBetaScan] at rv2
  obtain ⟨x3, e3, m3, b3, rv3, rr3⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sGamma) (dst := rGamma) (by decide) b2 (fits_hdr hw (by decide))
  rw [m2, m1, hhdr.hGamma] at rv3
  have hm3 : x3.mem = x.mem := m3.trans (m2.trans m1)
  obtain ⟨x4, e4, m4, b4, hwk4, rr4⟩ := exec_calcWorkCode hw b3 (hm3 ▸ hs)
  have hm4 : x4.mem = x.mem := m4.trans hm3
  have hregs4 : MaintRegs P base x4 :=
    { hb := b4
      h0 := (rr4 rZero (by decide) (by decide) (by decide)).trans ((rr3 rZero (by decide)
        (by decide)).trans ((rr2 rZero (by decide) (by decide)).trans ((rr1 rZero (by decide)
          (by decide)).trans h0)))
      h1 := (rr4 rOne (by decide) (by decide) (by decide)).trans ((rr3 rOne (by decide)
        (by decide)).trans ((rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide)
          (by decide)).trans h1)))
      hbt := (rr4 rBeta (by decide) (by decide) (by decide)).trans ((rr3 rBeta (by decide)
        (by decide)).trans ((rr2 rBeta (by decide) (by decide)).trans rv1))
      hbs := (rr4 rBetaScan (by decide) (by decide) (by decide)).trans ((rr3 rBetaScan (by decide)
        (by decide)).trans rv2)
      hg := (rr4 rGamma (by decide) (by decide) (by decide)).trans rv3 }
  obtain ⟨y, T, e5, by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, hpoty⟩ :=
    exec_maintainLoop hw hregs4 (m4.symm ▸ hwk4) (hm4 ▸ hhdr) (hm4 ▸ hp) (hm4 ▸ hs) (hm4 ▸ hm)
  rw [hm4] at hmfy hpoty
  exact ⟨y, 3 + (3 + (3 + (15 + T))), e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by_, h0y, h1y, hmfy, hsy, hmy, he1, he2, he3, he4, by omega⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
