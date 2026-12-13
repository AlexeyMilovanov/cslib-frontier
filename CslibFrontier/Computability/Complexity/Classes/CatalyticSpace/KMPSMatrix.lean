/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSQuery
import CslibFrontier.Computability.Catalytic.TransparentProgram.StackMachine
import Mathlib.Tactic.Ring

/-!
# Macro-step reachability for KMPS `ZMod (2 ^ m)` matrix arithmetic and powering (`modes 25..32`)

Formalizes the region `C` matrix register file view and compositional `KMPSReaches` theorems for
`kmpsStepMat` (`modes 25..32`):

- Single-bit ripple-carry / ripple-borrow arithmetic on region `C` entries.
- Matrix entry addition via `reaches_queryEntry`.
- Schoolbook bitwise matrix multiply-accumulate over `ZMod (2 ^ m)`.
- Iterative base-37 stack-machine simulation of `matPowIterStep` (`reaches_matPowPass`), updating
  matrix register `0` by `± A ^ (2 ^ d)` while restoring registers `1..2d` and preserving regions
  `A` and `B` bit-for-bit.

Consumed directly by `CompressOrCompute.lean` for the streaming threshold solver and catalytic
class collapses.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Fast aligned-step dispatchers and region `C` matrix register file -/

private theorem kmpsStep_aligned_mat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 25 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 32)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepMat x := by
  unfold kmpsStep
  have h0 : ¬ x.state.head.mode = 0 := by omega
  have h4 : ¬ x.state.head.mode ≤ 4 := by omega
  have h13 : ¬ x.state.head.mode ≤ 13 := by omega
  have h17 : ¬ x.state.head.mode ≤ 17 := by omega
  have h24 : ¬ x.state.head.mode ≤ 24 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h13, h17, h24, h2, ↓reduceIte]

private theorem reaches_align_mat_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepMat
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_mat M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_mat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepMat
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) :=
  kmpsSingle_aligned M eS dM pM
    ((kmpsStep_aligned_mat M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_mat_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepMat
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_mat M eS dM pM h1 h2 hi hc hstep hB hcat hin' hcat'

private theorem kmpsStepMat_mode25 (x : StepInput KMPSState) (h : x.state.head.mode = 25) :
    kmpsStepMat x =
      if x.state.rip.pos < x.state.params.bitW then
        .cont { x.state with head := { x.state.head with
          mode := 26, tgtCat := x.state.rip.base + x.state.rip.pos } } .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := x.state.rip.ret } }
        .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, ↓reduceIte]

private theorem kmpsStepMat_mode26 (x : StepInput KMPSState) (h : x.state.head.mode = 26) :
    kmpsStepMat x =
      let bit := x.catSym.getD false
      let contRip := if x.state.rip.sign then bit else !bit
      .cont { x.state with
        head := { x.state.head with mode := if contRip then 25 else x.state.rip.ret },
        rip := { x.state.rip with pos := x.state.rip.pos + 1 } } .stay true .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(26 = 25) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode27 (x : StepInput KMPSState) (h : x.state.head.mode = 27) :
    kmpsStepMat x =
      if 0 < x.state.query.val then
        let base := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
          x.state.params.bitW x.state.pow.dst x.state.pow.u x.state.pow.v 0
        .cont { x.state with
          head := { x.state.head with mode := 25 },
          query := { x.state.query with val := x.state.query.val - 1 },
          rip := KMPSRip.mk base 0 x.state.pow.sign 27 } .stay false .stay
      else .cont { x.state with
        head := { x.state.head with mode := 28 },
        pow := { x.state.pow with v := x.state.pow.v + 1 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(27 = 25) by decide, show ¬(27 = 26) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode28 (x : StepInput KMPSState) (h : x.state.head.mode = 28) :
    kmpsStepMat x =
      if x.state.pow.u < x.state.params.kThr + 1 then
        if x.state.pow.v < x.state.params.kThr + 1 then
          .cont { x.state with
            head := { x.state.head with mode := 18 },
            query := { x.state.query with u := x.state.pow.u, v := x.state.pow.v } }
            .stay false .stay
        else .cont { x.state with pow := { x.state.pow with u := x.state.pow.u + 1, v := 0 } }
          .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := 32 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(28 = 25) by decide, show ¬(28 = 26) by decide, show ¬(28 = 27) by decide,
    ↓reduceIte]

private theorem kmpsStepMat_mode29 (x : StepInput KMPSState) (h : x.state.head.mode = 29) :
    kmpsStepMat x =
      if x.state.pow.u = x.state.params.kThr + 1 then
        .cont { x.state with head := { x.state.head with mode := 32 } } .stay false .stay
      else if x.state.pow.v = x.state.params.kThr + 1 then
        .cont { x.state with pow := { x.state.pow with u := x.state.pow.u + 1, v := 0 } }
          .stay false .stay
      else if x.state.pow.w = x.state.params.kThr + 1 then
        .cont { x.state with pow := { x.state.pow with v := x.state.pow.v + 1, w := 0 } }
          .stay false .stay
      else if x.state.pow.bi = x.state.params.bitW then
        .cont { x.state with pow := { x.state.pow with w := x.state.pow.w + 1, bi := 0 } }
          .stay false .stay
      else if x.state.pow.bj = x.state.params.bitW then
        .cont { x.state with pow := { x.state.pow with bi := x.state.pow.bi + 1, bj := 0 } }
          .stay false .stay
      else
        let addrA := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
          x.state.params.bitW x.state.pow.regA x.state.pow.u x.state.pow.w x.state.pow.bi
        .cont { x.state with head := { x.state.head with mode := 30, tgtCat := addrA } }
          .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(29 = 25) by decide, show ¬(29 = 26) by decide, show ¬(29 = 27) by decide,
    show ¬(29 = 28) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode30 (x : StepInput KMPSState) (h : x.state.head.mode = 30) :
    kmpsStepMat x =
      if x.catSym.getD false then
        let addrB := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
          x.state.params.bitW x.state.pow.regB x.state.pow.w x.state.pow.v x.state.pow.bj
        .cont { x.state with head := { x.state.head with mode := 31, tgtCat := addrB } }
          .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 29 },
          pow := { x.state.pow with bi := x.state.pow.bi + 1, bj := 0 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(30 = 25) by decide, show ¬(30 = 26) by decide, show ¬(30 = 27) by decide,
    show ¬(30 = 28) by decide, show ¬(30 = 29) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode31 (x : StepInput KMPSState) (h : x.state.head.mode = 31) :
    kmpsStepMat x =
      if x.catSym.getD false then
        let base := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
          x.state.params.bitW x.state.pow.dst x.state.pow.u x.state.pow.v 0
        .cont { x.state with
          head := { x.state.head with mode := 25 },
          pow := { x.state.pow with bj := x.state.pow.bj + 1 },
          rip := KMPSRip.mk base (x.state.pow.bi + x.state.pow.bj) x.state.pow.sign 29 }
          .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 29 },
          pow := { x.state.pow with bj := x.state.pow.bj + 1 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(31 = 25) by decide, show ¬(31 = 26) by decide, show ¬(31 = 27) by decide,
    show ¬(31 = 28) by decide, show ¬(31 = 29) by decide, show ¬(31 = 30) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode32 (x : StepInput KMPSState) (h : x.state.head.mode = 32) :
    kmpsStepMat x = kmpsStepMatMode32 x := by
  unfold kmpsStepMat
  simp only [h, show ¬(32 = 25) by decide, show ¬(32 = 26) by decide, show ¬(32 = 27) by decide,
    show ¬(32 = 28) by decide, show ¬(32 = 29) by decide, show ¬(32 = 30) by decide,
    show ¬(32 = 31) by decide, ↓reduceIte]

private theorem flatMatAddr_le_cNeed {extraBase kThr dPow bitW reg u v : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) :
    flatMatAddr extraBase (kThr + 1) bitW reg u v 0 + bitW ≤
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  have h := flatMatAddr_le_end (base := extraBase) (n := kThr + 1) (d := dPow) (m := bitW) hr hu hv
  have hsq : (2 * dPow + 1) * (kThr + 1) * (kThr + 1) * bitW + extraBase =
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by ring
  omega

/-- Strict region-`C` upper bound for `flatMatAddr` with `n = kThr + 1`. -/
theorem flatMatAddr_lt_cNeed {extraBase kThr dPow bitW reg u v j : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) (hj : j < bitW) :
    flatMatAddr extraBase (kThr + 1) bitW reg u v j <
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  have hle := flatMatAddr_le_cNeed (extraBase := extraBase) (dPow := dPow) (bitW := bitW) hr hu hv
  change flatMatAddr extraBase (kThr + 1) bitW reg u v 0 + j < _
  omega

private theorem flatMatAddr_not_in_entry_range {base n m r₁ u₁ v₁ j₁ r₂ u₂ v₂ : ℕ}
    (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hj₁ : j₁ < m) (hu₂ : u₂ < n) (hv₂ : v₂ < n)
    (hne : ¬(r₁ = r₂ ∧ u₁ = u₂ ∧ v₁ = v₂)) :
    flatMatAddr base n m r₁ u₁ v₁ j₁ < flatMatAddr base n m r₂ u₂ v₂ 0 ∨
    flatMatAddr base n m r₂ u₂ v₂ 0 + m ≤ flatMatAddr base n m r₁ u₁ v₁ j₁ := by
  by_contra hmid
  push Not at hmid
  have hdiff : flatMatAddr base n m r₁ u₁ v₁ j₁ - flatMatAddr base n m r₂ u₂ v₂ 0 < m := by omega
  have heq : flatMatAddr base n m r₁ u₁ v₁ j₁ =
      flatMatAddr base n m r₂ u₂ v₂
        (flatMatAddr base n m r₁ u₁ v₁ j₁ - flatMatAddr base n m r₂ u₂ v₂ 0) := by
    change _ = flatMatAddr base n m r₂ u₂ v₂ 0 + _
    omega
  obtain ⟨hr, hu, hv, _⟩ := flatMatAddr_inj hu₁ hv₁ hj₁ hu₂ hv₂ hdiff heq
  exact hne ⟨hr, hu, hv⟩

/-- Agreement of two catalytic tapes everywhere outside region `C = [extraBase .. cNeed)`. -/
@[expose] def SameOutsideRegionC (extraBase cNeed cTot : ℕ) (cat₁ cat₂ : List Bool) : Prop :=
  ∀ j < cTot, (j < extraBase ∨ cNeed ≤ j) → cat₁.getD j false = cat₂.getD j false

private theorem SameOutsideRegionC.refl {extraBase cNeed cTot : ℕ} (cat : List Bool) :
    SameOutsideRegionC extraBase cNeed cTot cat cat :=
  fun _ _ _ => rfl

theorem SameOutsideRegionC.trans {extraBase cNeed cTot : ℕ} {c₁ c₂ c₃ : List Bool}
    (h₁ : SameOutsideRegionC extraBase cNeed cTot c₁ c₂)
    (h₂ : SameOutsideRegionC extraBase cNeed cTot c₂ c₃) :
    SameOutsideRegionC extraBase cNeed cTot c₁ c₃ :=
  fun j hj hout => (h₁ j hj hout).trans (h₂ j hj hout)

theorem SameOutsideRegionC.catSlice_eq {extraBase cNeed cTot off c : ℕ}
    {cat₁ cat₂ : List Bool} (h : SameOutsideRegionC extraBase cNeed cTot cat₁ cat₂)
    (hoff : off + c ≤ extraBase) (hbound : off + c ≤ cTot) :
    catSlice cat₁ off c = catSlice cat₂ off c := by
  funext i
  exact h (off + i.val) (by omega) (Or.inl (by omega))

/-- Derived parameter inequalities for matrix arithmetic and streaming phases. -/
theorem kmpsParams_mat_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    0 < (kmpsParams M eS dM pM w).bitW ∧
    (kmpsParams M eS dM pM w).kThr + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).dPow + 2 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).dPow + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).mSteps ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).c ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).extraBase ≤ kmpsCNeed k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).lPow - 2 < (kmpsParams M eS dM pM w).bitW := by
  obtain ⟨hb1, _, _, _, _, hcNeed_eq, hcNeed_B, _, h37, _, _, _, h2kC, h2bwC, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hbw_def : (kmpsParams M eS dM pM w).bitW =
      (kmpsParams M eS dM pM w).lPow * ((kmpsParams M eS dM pM w).dPow + 1) +
        (kmpsParams M eS dM pM w).lPow + 2 := by
    rw [kmpsParams_bitW_eq, ptmBitWidth]
    dsimp only
    rw [← kmpsParams_dPow_eq, ← kmpsParams_lPow_eq]
  have hd_lt : (kmpsParams M eS dM pM w).dPow < 37 ^ (kmpsParams M eS dM pM w).dPow :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h37_pos : 1 ≤ 37 ^ (kmpsParams M eS dM pM w).dPow := Nat.one_le_pow _ _ (by decide)
  have h37_succ : 37 ^ ((kmpsParams M eS dM pM w).dPow + 1) =
      37 * 37 ^ (kmpsParams M eS dM pM w).dPow := by rw [pow_succ, mul_comm]
  have hm_le : (kmpsParams M eS dM pM w).mSteps ≤
      (kmpsParams M eS dM pM w).mSteps * (kmpsParams M eS dM pM w).b :=
    Nat.le_mul_of_pos_right _ hb1
  have hex_def := kmpsParams_extraBase_eq M eS dM pM w
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-! ### Ripple-carry / ripple-borrow arithmetic (`modes 25..26`) -/

private theorem reaches_ripple_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW) (hlt : st.rip.pos < bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let addr := st.rip.base + st.rip.pos
    let bit := cat.getD addr false
    let contRip := if st.rip.sign then bit else !bit
    let cat1 := flipBitList cat addr
    let st1 : KMPSState :=
      { st with
        head := { st.head with
          mode := if contRip then 25 else st.rip.ret,
          inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
        rip := { st.rip with pos := st.rip.pos + 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
      st1.Bounded B := by
  intro addr bit contRip cat1 st1
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hrbB, _, hrrB⟩ := hB.rip_le
  have haddr_lt : addr < cTot := by
    dsimp only [addr]
    omega
  have haddrB : addr ≤ B := by
    dsimp only [addr]
    omega
  let st26a : KMPSState :=
    { st with head := { st.head with
      mode := 26, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := addr } }
  have hr25 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st26a)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rw [kmpsStepMat_mode25 _ hmode]
      simp [st26a, hbw, hlt, addr]) rfl rfl
  have hB26a : st26a.Bounded B :=
    hB.with_head ((by decide : 26 ≤ 64).trans h64) htiB htiB htcB haddrB
  let st26b : KMPSState := { st26a with head := { st26a.head with catPos := addr } }
  have hB26b : st26b.Bounded B := hB26a.with_head_align
  have hr26 := (reaches_align M eS dM pM st26a cat (by dsimp only [st26a]; decide) hB26a
    htgtIn htgtIn htgtCat haddr_lt.le).trans
    (kmpsSingle_mat M eS dM pM (w := w) (st := st26b) (st' := st1) (hin := htgtIn) (cat := cat)
      (fl := true) (by dsimp only [st26b, st26a]; omega) (by dsimp only [st26b, st26a]; omega)
      rfl rfl
      (by
        rw [kmpsStepMat_mode26 _ rfl]
        simp only [st26b, st26a, st1, catalyticTape_at_nat (hlenCat.symm ▸ haddr_lt),
          Option.getD_some]
        rfl) hB26b haddr_lt.le rfl rfl)
  have hB1 : st1.Bounded B := by
    have hmB : (if contRip then 25 else st.rip.ret) ≤ B := by
      cases contRip
      · exact hrrB
      · exact (by decide : 25 ≤ 64).trans h64
    exact (hB26b.with_head_mode hmB).with_rip hrbB (by omega) hrrB
  exact ⟨hr25.trans hr26, hB1⟩

private theorem reaches_ripple {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let bits0 : Fin bitW → Bool := fun j => cat.getD (st.rip.base + j.val) false
    let bits1 : Fin bitW → Bool :=
      if st.rip.sign then rippleAddBit bitW st.rip.pos bits0
      else rippleSubBit bitW st.rip.pos bits0
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j : Fin bitW, cat'.getD (st.rip.base + j.val) false = bits1 j) ∧
      (∀ j < cTot, (j < st.rip.base ∨ st.rip.base + bitW ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  generalize hrem : bitW - st.rip.pos = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.rip.pos < bitW := by omega
    let stOut : KMPSState :=
      { st with head := { st.head with
        mode := st.rip.ret, inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    have hr25 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode25 _ hmode]
        simp [stOut, hbw, hge]) rfl rfl
    refine ⟨cat, st.rip.pos, st.head.tgtCat, hlenCat, htgtCat, fun j => ?_, fun _ _ _ => rfl,
      hr25, hB.with_head_align.with_head_mode hB.rip_le.2.2⟩
    cases st.rip.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rippleSubBit_eq, dite_eq_right hge]
    · simp only [↓reduceIte]
      rw [rippleAddBit_eq, dite_eq_right hge]
  | succ r ih =>
    have hlt : st.rip.pos < bitW := by omega
    obtain ⟨hreach1, hB1⟩ := reaches_ripple_step M eS dM pM st cat hlenCat hmode hbw hlt hbase
      hbaseB hB h64 hin htgtIn hcat htgtCat
    let addr := st.rip.base + st.rip.pos
    let bit := cat.getD addr false
    let contRip := if st.rip.sign then bit else !bit
    let cat1 := flipBitList cat addr
    have haddr_lt : addr < cTot := by
      dsimp only [addr]
      omega
    have hcat1_in : (fun j : Fin bitW => cat1.getD (st.rip.base + j.val) false) =
        Function.update (fun i : Fin bitW => cat.getD (st.rip.base + i.val) false)
          ⟨st.rip.pos, hlt⟩ (!bit) := by
      funext j
      rw [getD_flipBitList (hlenCat.symm ▸ haddr_lt)]
      by_cases hj : j = ⟨st.rip.pos, hlt⟩
      · subst hj
        simp [addr, bit]
      · have hjv : j.val ≠ st.rip.pos := fun h => hj (Fin.ext h)
        have hne : st.rip.base + j.val ≠ addr := by
          dsimp only [addr]
          omega
        simp [hne, hj]
    have hcat1_out : ∀ j < cTot, (j < st.rip.base ∨ st.rip.base + bitW ≤ j) →
        cat1.getD j false = cat.getD j false := fun j _ hout => by
      rw [getD_flipBitList (hlenCat.symm ▸ haddr_lt)]
      have hne : j ≠ addr := by
        dsimp only [addr]
        omega
      simp [hne]
    have hstep_rip := rippleAddSub_step_eq hlt st.rip.sign
      (fun i : Fin bitW => cat.getD (st.rip.base + i.val) false)
    dsimp only at hstep_rip
    rw [← hcat1_in] at hstep_rip
    have hcr_eq : (cat.getD addr false == st.rip.sign) = contRip := by
      dsimp only [contRip, bit]
      cases st.rip.sign <;> cases cat.getD addr false <;> rfl
    have hcr_iff : (cat.getD addr false = st.rip.sign) ↔ contRip = true := by
      rw [← hcr_eq, beq_iff_eq]
    cases hcr : contRip
    · have hneq : ¬ (cat.getD addr false = st.rip.sign) := by rw [hcr_iff, hcr]; decide
      dsimp only [contRip, bit, addr] at hcr
      refine ⟨cat1, st.rip.pos + 1, addr, by simp [cat1, hlenCat], haddr_lt.le, fun j => ?_,
        hcat1_out, by simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using hreach1,
        by simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using hB1⟩
      have hsr := congrFun hstep_rip j
      simpa only [addr, hneq, ↓reduceIte] using hsr.symm
    · have heq : cat.getD addr false = st.rip.sign := hcr_iff.mpr hcr
      dsimp only [contRip, bit, addr] at hcr
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 25, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          rip := { st.rip with pos := st.rip.pos + 1 } }
      obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach2, hB2⟩ :=
        ih st1 cat1 (by simp [cat1, hlenCat]) rfl hbw hbase hbaseB
          (by simpa only [st1, hcr, ↓reduceIte] using hB1) htgtIn htgtIn haddr_lt.le haddr_lt.le
          (by dsimp only [st1]; omega)
      have hreach1' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
          (kmpsCfg w st1 htgtIn cat1) := by
        simpa only [st1, hcr, ↓reduceIte] using hreach1
      refine ⟨cat', pos', tc', hlen', htc', fun j => ?_,
        fun j hj hout => (hout' j hj hout).trans (hcat1_out j hj hout),
        hreach1'.trans hreach2, hB2⟩
      have hsr := congrFun hstep_rip j
      simp only [addr, heq, ↓reduceIte] at hsr
      dsimp only [st1] at hin'
      exact (hin' j).trans hsr.symm

private theorem reaches_ripple_matEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot dst u v : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 25)
    (hdst : dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : v < (kmpsParams M eS dM pM w).kThr + 1)
    (hbase : st.rip.base = flatMatAddr (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW dst u v 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = dst ∧ u'.val = u ∧ v'.val = v then
              signedOne st.rip.sign * (2 ^ st.rip.pos : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hend : st.rip.base + p.bitW ≤ cNeed := by
    rw [hbase]
    dsimp only [p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_le_cNeed hdst hu hv
  obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach', hB'⟩ :=
    reaches_ripple M eS dM pM st cat hlenCat hmode (by rw [hp]) (hend.trans hcTot)
      (hend.trans hcNeed_B) hB h64 hin htgtIn hcat htgtCat
  refine ⟨cat', pos', tc', hlen', htc', fun j hj hout => hout' j hj ?_, fun r u' v' => ?_,
    hreach', hB'⟩
  · have hge := flatMatAddr_ge p.extraBase (p.kThr + 1) p.bitW dst u v 0
    rcases hout with h1 | h2
    · left
      dsimp only [p] at hge h1
      rw [hbase]
      omega
    · right
      dsimp only [cNeed] at hend h2
      omega
  · by_cases hEq : r.val = dst ∧ u'.val = u ∧ v'.val = v
    · rcases hEq with ⟨hr, hu', hv'⟩
      have h0 : (fun i : Fin p.bitW => cat.getD (st.rip.base + i.val) false) =
          flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat dst u v := by
        funext i
        rw [hbase]
        rfl
      have hbits : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat' r.val u'.val v'.val =
          if st.rip.sign then
            rippleAddBit p.bitW st.rip.pos
              (flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat dst u v)
          else
            rippleSubBit p.bitW st.rip.pos
              (flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat dst u v) := by
        funext j
        have h1 := hin' j
        rw [h0] at h1
        have haddrj : flatMatAddr p.extraBase (p.kThr + 1) p.bitW dst u v 0 + j.val =
            flatMatAddr p.extraBase (p.kThr + 1) p.bitW dst u v j.val := by
          simp [flatMatAddr]
        dsimp only [flatMatEntryBits]
        rw [hr, hu', hv', ← haddrj, ← hbase]
        exact h1
      simp only [decodeMatRegFile, Matrix.of_apply]
      rw [hbits]
      simp only [hr, hu', hv', and_self, ↓reduceIte]
      cases st.rip.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, ofBits_rippleSubBit, signedOne_false, neg_mul,
          one_mul, sub_eq_add_neg]
      · simp only [↓reduceIte, ofBits_rippleAddBit, signedOne_true, one_mul]
    · have hbits : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat' r.val u'.val v'.val =
          flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat r.val u'.val v'.val := by
        funext j
        refine hout' _ (lt_of_lt_of_le
          (by
            dsimp only [p]
            rw [← hcNeed_eq]
            exact flatMatAddr_lt_cNeed r.isLt u'.isLt v'.isLt j.isLt)
          hcTot) ?_
        rw [hbase]
        exact flatMatAddr_not_in_entry_range u'.isLt v'.isLt j.isLt hu hv hEq
      simp [decodeMatRegFile, hbits, hEq]

/-! ### Shared pointwise-to-`Function.update` helpers for matrix register file -/

private theorem signedOne_matrix_mul_apply {n : ℕ} {R : Type*} [Ring R] (sign : Bool)
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) :
    ((signedOne sign : Matrix (Fin n) (Fin n) R) * A) u v = signedOne sign * A u v := by
  cases sign <;> simp [signedOne]

private theorem fun_update_of_pointwise {d n : ℕ} {R : Type*} [Ring R]
    {S S' : Fin (2 * d + 1) → Matrix (Fin n) (Fin n) R}
    {dst : Fin (2 * d + 1)} {sign : Bool} {M : Matrix (Fin n) (Fin n) R}
    (h : ∀ (r : Fin (2 * d + 1)) (u v : Fin n),
      S' r u v = S r u v + if r.val = dst.val then signedOne sign * M u v else 0) :
    S' = Function.update S dst (S dst + signedOne sign * M) := by
  funext r
  by_cases hr : r = dst
  · subst hr
    ext u v
    simpa only [↓reduceIte, Function.update_self, Matrix.add_apply,
      signedOne_matrix_mul_apply] using h r u v
  · have hr' : r.val ≠ dst.val := fun hEq => hr (Fin.ext hEq)
    ext u v
    simpa only [hr', ↓reduceIte, add_zero, Function.update_of_ne hr] using h r u v

private theorem fin_sum_ge_succ {n : ℕ} {α : Type*} [AddCommMonoid α]
    (k : ℕ) (hk : k < n) (f : Fin n → α) :
    f ⟨k, hk⟩ + (∑ j : Fin n, if k + 1 ≤ j.val then f j else 0) =
      ∑ j : Fin n, if k ≤ j.val then f j else 0 := by
  rw [← Finset.add_sum_erase _ (fun j : Fin n => if k ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    ← Finset.add_sum_erase _ (fun j : Fin n => if k + 1 ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n))]
  simp only [Nat.not_succ_le_self, le_rfl, ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hle : k ≤ j.val
  · simp [hle, show k + 1 ≤ j.val by omega]
  · simp [hle, show ¬ k + 1 ≤ j.val by omega]

private theorem ite_step_add_tail {α : Type*} [AddCommMonoid α] (P : Prop) [Decidable P]
    (i k : ℕ) (f : α) :
    (if P ∧ i = k then f else 0) + (if P ∧ k + 1 ≤ i then f else 0) =
      if P ∧ k ≤ i then f else 0 := by
  by_cases hP : P
  · by_cases hik : i = k
    · simp [hP, hik]
    · by_cases hle : k ≤ i
      · simp [hP, hik, hle, show k + 1 ≤ i by omega]
      · simp [hP, hik, hle, show ¬ k + 1 ≤ i by omega]
  · simp [hP]

private theorem decodeMatRegFile_pres_at {base n d m : ℕ} {cat cat' : List Bool}
    {P : Fin (2 * d + 1) → Fin n → Fin n → Prop} [∀ r u v, Decidable (P r u v)]
    {δ : Fin (2 * d + 1) → Fin n → Fin n → ZMod (2 ^ m)}
    (hmat : ∀ r u v, decodeMatRegFile base n d m cat' r u v =
      decodeMatRegFile base n d m cat r u v + if P r u v then δ r u v else 0)
    (r : Fin (2 * d + 1)) (hP : ∀ u v, ¬ P r u v) :
    decodeMatRegFile base n d m cat' r = decodeMatRegFile base n d m cat r := by
  ext u v
  simpa only [hP u v, ↓reduceIte, add_zero] using hmat r u v

private theorem flatMatEntryBits_pres_at {base n d m : ℕ} {cat cat' : List Bool}
    {P : Fin (2 * d + 1) → Fin n → Fin n → Prop} [∀ r u v, Decidable (P r u v)]
    {δ : Fin (2 * d + 1) → Fin n → Fin n → ZMod (2 ^ m)}
    (hmat : ∀ r u v, decodeMatRegFile base n d m cat' r u v =
      decodeMatRegFile base n d m cat r u v + if P r u v then δ r u v else 0)
    {r : Fin (2 * d + 1)} (hP : ∀ u v, ¬ P r u v) (u v : Fin n) :
    flatMatEntryBits base n m cat' r.val u.val v.val =
      flatMatEntryBits base n m cat r.val u.val v.val := by
  have h := congrFun (congrFun (decodeMatRegFile_pres_at hmat r hP) u) v
  simpa only [decodeMatRegFile, Matrix.of_apply] using ofBits_injective h

/-! ### On-the-fly matrix addition (`modes 27..28`) -/

private theorem reaches_matAdd_cell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 27)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              signedOne st.pow.sign * (st.query.val : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 28, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          query := { st.query with val := 0 },
          pow := { st.pow with v := st.pow.v + 1 },
          rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hval : st.query.val = val
  induction val generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with v := st.pow.v + 1 } }
    have hr27 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode27 _ hmode]
        simp [stOut, hval]) rfl rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 28 ≤ 64).trans h64)).with_pow
        h1 h2 h3 h4 h5 h6 (by omega) h8 h9 h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        query := { st.query with val := 0 }, pow := { st.pow with v := st.pow.v + 1 },
        rip := st.rip } := by
      rcases st with ⟨hd, pr, co, tr, bs, ⟨qu, qv, qva, cn, sn, ss, sf, sc⟩, sr, pw, rp⟩
      dsimp only at hval
      subst hval
      rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => by simp, by simpa only [← hstEq] using hr27, hstEq ▸ hBOut⟩
  | succ m ih =>
    let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { st with
        head := { st.head with
          mode := 25, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        query := { st.query with val := m },
        rip := { base := base, pos := 0, sign := st.pow.sign, ret := 27 } }
    have hr27 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st25)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode27 _ hmode]
        have hpe : st.params.extraBase = p.extraBase := by rw [hp]
        have hpk : st.params.kThr = p.kThr := by rw [hp]
        have hpb : st.params.bitW = p.bitW := by rw [hp]
        simp [st25, hval, hpe, hpk, hpb, base]) rfl rfl
    have hbaseB : base ≤ B := by
      have h1 := flatMatAddr_le_cNeed (extraBase := p.extraBase) (dPow := p.dPow) (bitW := p.bitW)
        hdst hu hv
      dsimp only [base, p, B] at h1 ⊢
      omega
    obtain ⟨hqu, hqv, hqva, hsn, hss, hsc⟩ := hB.query_le
    have hB25 : st25.Bounded B :=
      ((hB.with_head_align.with_head_mode ((by decide : 25 ≤ 64).trans h64)).with_query
        hqu hqv (by omega) hsn hss hsc).with_rip hbaseB (Nat.zero_le _)
        ((by decide : 27 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM hcTot st25 cat hlenCat hp rfl hdst hu hv rfl hB25
        htgtIn htgtIn htgtCat htgtCat
    let st27_next : KMPSState :=
      { st25 with
        head := { st25.head with mode := 27, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        rip := { st25.rip with pos := pos1 } }
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih st27_next cat1 hlen1 hp rfl hdst hu hv hB1 htgtIn htgtIn htc1 htc1 rfl
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      (hr27.trans hreach25).trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [st27_next, st25, p]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · simp only [hEq, and_self, ↓reduceIte, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matAdd_row {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if (r.val = st.pow.dst ∧ u'.val = st.pow.u) ∧ st.pow.v ≤ v'.val then
              signedOne st.pow.sign * A u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 28, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := st.pow.u + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.v = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.pow.v < p.kThr + 1 := by dsimp only [p]; omega
    have hpk : st.params.kThr = p.kThr := by rw [hp]
    have hu' : st.pow.u < p.kThr + 1 := hu
    let stOut : KMPSState :=
      { st with
        head := { st.head with mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with u := st.pow.u + 1, v := 0 } }
    have hr28 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode28 _ hmode]
        simp only [hpk, hu', hge, ↓reduceIte]
        congr 1
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
        dsimp only at hmode
        subst hmode
        rfl) rfl rfl
    obtain ⟨h1, h2, h3, h4, h5, _, _, h8, h9, h10⟩ := hB.pow_le
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.rip, htgtIn, hlenCat,
      htgtCat, SameOutsideRegionC.refl cat, fun r u' v' => ?_, hr28,
      (hB.with_head_align.with_head_mode ((by decide : 28 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
        (by omega) (Nat.zero_le _) h8 h9 h10⟩
    have := v'.isLt
    simp [show ¬ st.pow.v ≤ v'.val by omega]
  | succ rem' ih =>
    have hvLt : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    have hpk : st.params.kThr = p.kThr := by rw [hp]
    let st18 : KMPSState :=
      { st with
        head := { st.head with mode := 18, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        query := { st.query with u := st.pow.u, v := st.pow.v } }
    have hr28 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st18)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode28 _ hmode]
        simp only [st18, hpk, show st.pow.u < p.kThr + 1 from hu,
          show st.pow.v < p.kThr + 1 from hvLt, ↓reduceIte]) rfl rfl
    obtain ⟨_, _, hqva, hsn, hss, hsc⟩ := hB.query_le
    have hB18 : st18.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 18 ≤ 64).trans h64)).with_query
        (by omega) (by omega) hqva hsn hss hsc
    obtain ⟨in1, cat1Pos, q1, tr1, hin1, hcat1, hq1, hreach18, hB1⟩ :=
      reaches_queryEntry M eS dM pM hcTot st18 cat hlenCat hp rfl
        (by rw [hp]; exact Nat.lt_succ_iff.mp hu) (by rw [hp]; exact Nat.lt_succ_iff.mp hvLt)
        (by rw [hp]; exact hsmall) (by rw [hp]; exact hoff.trans hex_le)
        hB18 htgtIn htgtIn htgtCat htgtCat
    let st27 : KMPSState :=
      { st18 with
        head := { st18.head with
          mode := 27, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        query := q1, tour := tr1 }
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach27, hB2⟩ :=
      reaches_matAdd_cell M eS dM pM hcTot st27 cat hlenCat hp rfl hdst hu hvLt hB1
        hin1 hin1 hcat1 hcat1
    let st28_next : KMPSState :=
      { st27 with
        head := { st27.head with mode := 28, inPos := in1, catPos := tc1, tgtCat := tc1 },
        query := { q1 with val := 0 }, pow := { st.pow with v := st.pow.v + 1 }, rip := rp1 }
    have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
      hout1.catSlice_eq hoff (hoff.trans (hex_le.trans hcTot))
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2, hmat2, hreach_rest, hB3⟩ :=
      ih st28_next cat1 hlen1 hp rfl hdst hu (by dsimp only [st28_next]; omega) hoff
        (by dsimp only [st28_next, st27, st18]; rw [hslice1]; exact hsmall) hB2
        hin1 hin1 htc1 htc1 (by dsimp only [st28_next]; omega)
    refine ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2.trans hout1,
      fun r u' v' => ?_, ((hr28.trans hreach18).trans hreach27).trans hreach_rest, hB3⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [st28_next, st27, st18, p, σ, A] at hq1 hslice1 ⊢
    rw [hslice1, hq1, add_assoc]
    congr 1
    by_cases h1 : r.val = st.pow.dst ∧ u'.val = st.pow.u
    · by_cases h2 : v'.val = st.pow.v
      · have huF : (⟨st.pow.u, hu⟩ : Fin (p.kThr + 1)) = u' := Fin.ext h1.2.symm
        have hvF : (⟨st.pow.v, hvLt⟩ : Fin (p.kThr + 1)) = v' := Fin.ext h2.symm
        simp only [h1.1, h1.2, h2, and_self, show ¬ st.pow.v + 1 ≤ st.pow.v by omega, and_false,
          ↓reduceIte, Nat.le_refl, add_zero, Matrix.map_apply, huF, hvF]
      · by_cases h3 : st.pow.v + 1 ≤ v'.val
        · simp only [h1.1, h1.2, h2, h3, show st.pow.v ≤ v'.val by omega, and_self, and_false,
            ↓reduceIte, zero_add]
        · simp only [h1.1, h1.2, h2, h3, show ¬ st.pow.v ≤ v'.val by omega, and_false, ↓reduceIte,
            add_zero]
    · have hne : ¬(r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, hne, false_and, ↓reduceIte, add_zero]

private theorem reaches_matAdd_rows {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then
              signedOne st.pow.sign * A u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.u = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have huEq : st.pow.u = p.kThr + 1 := by dsimp only [p]; omega
    have hpk : st.params.kThr = p.kThr := by rw [hp]
    let stOut : KMPSState :=
      { st with
        head := { st.head with mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with u := p.kThr + 1, v := 0 } }
    have hpwEq : { st.pow with u := p.kThr + 1, v := 0 } = st.pow := by
      rcases st with ⟨hd, pr, co, tr, bs, q, sr, ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at huEq hv0
      subst huEq
      subst hv0
      rfl
    have hr28 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode28 _ hmode]
        simp [stOut, hpk, huEq, hpwEq]) rfl rfl
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.rip, htgtIn, hlenCat,
      htgtCat, SameOutsideRegionC.refl cat, fun r u' v' => ?_, hr28,
      by simpa only [stOut, hpwEq] using
        hB.with_head_align.with_head_mode ((by decide : 32 ≤ 64).trans h64)⟩
    have := u'.isLt
    simp [show ¬ st.pow.u ≤ u'.val by omega]
  | succ rem' ih =>
    have huLt : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    obtain ⟨cat1, in1, cat1Pos, q1, tr1, rp1, hin1, hlen1, hcat1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matAdd_row M eS dM pM hcTot st cat hlenCat hp hmode hdst huLt (by omega) hoff hsmall
        hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with
          mode := 28, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := tr1, query := q1, pow := { st.pow with u := st.pow.u + 1, v := 0 }, rip := rp1 }
    have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
      hout1.catSlice_eq hoff (hoff.trans (hex_le.trans hcTot))
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst (by dsimp only [stNext]; omega) rfl hoff
        (by dsimp only [stNext]; rw [hslice1]; exact hsmall) hB1 hin1 hin1 hcat1 hcat1
        (by dsimp only [stNext]; omega)
    refine ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2.trans hout1,
      fun r u' v' => ?_, hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, σ, A] at hslice1 ⊢
    rw [hslice1, hv0, add_assoc]
    simpa only [Nat.zero_le, and_true] using
      congrArg (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' + ·)
        (ite_step_add_tail (r.val = st.pow.dst) u'.val st.pow.u (signedOne st.pow.sign * A u' v'))

private theorem reaches_matAdd {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ + signedOne st.pow.sign * A) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach', hB'⟩ :=
    reaches_matAdd_rows M eS dM pM hcTot st cat hlenCat hp hmode hdst (by omega) hv0 hoff hsmall
      hB hin htgtIn hcat htgtCat
  exact ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout',
    fun_update_of_pointwise fun r u' v' => by
      simpa only [hu0, Nat.zero_le, and_true] using hmat' r u' v',
    hreach', hB'⟩

/-! ### Schoolbook matrix multiply-accumulate (`modes 29..31`) -/

private theorem ofBits_mul_sum {m : ℕ} (a b : Fin m → Bool) :
    Catalytic.ofBits a * Catalytic.ofBits b =
      ∑ i : Fin m, if a i then ∑ j : Fin m, if b j then (2 ^ (i.val + j.val) : ZMod (2 ^ m))
        else 0 else 0 := by
  rw [Catalytic.ofBits, Catalytic.ofBits, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i
  · simp
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases b j <;> simp [pow_add]

/-- Generic counted loop in `mode = 29` accumulating pointwise `delta` into region `C` and exiting
via a single aligned step into `exitMode` with `exitPow st.pow`. -/
private theorem reaches_matMul_loop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (lim exitMode : ℕ) (idx : KMPSPow → ℕ)
    (stepPow exitPow : KMPSPow → KMPSPow)
    (hidx_step : ∀ pw, idx (stepPow pw) = idx pw + 1)
    (hexit_step : ∀ pw, exitPow (stepPow pw) = exitPow pw)
    (Inv : KMPSState → List Bool → Prop)
    (delta : List Bool → KMPSPow → Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))
    (hExit : ∀ (st : KMPSState) (cat : List Bool) (_ : st.head.inPos < w.length + 2)
        (htgtIn : st.head.tgtIn < w.length + 2),
      cat.length = cTot → st.params = kmpsParams M eS dM pM w → st.head.mode = 29 →
      idx st.pow = lim → Inv st cat →
      st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) →
      st.head.catPos ≤ cTot → st.head.tgtCat ≤ cTot →
      let stOut : KMPSState :=
        { st with
          head := { st.head with
            mode := exitMode, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
          pow := exitPow st.pow }
      kmpsStepMat ⟨{ st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
        inputSymAt w ⟨st.head.tgtIn, htgtIn⟩,
        catalyticTape cat (st.head.tgtCat : ℤ)⟩ = .cont stOut .stay false .stay ∧
      stOut.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) ∧
      (∀ r u' v', delta cat st.pow r u' v' = 0))
    (hBody : ∀ (st : KMPSState) (cat : List Bool) (hin : st.head.inPos < w.length + 2)
        (htgtIn : st.head.tgtIn < w.length + 2),
      cat.length = cTot → st.params = kmpsParams M eS dM pM w → st.head.mode = 29 →
      idx st.pow < lim → Inv st cat →
      st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) →
      st.head.catPos ≤ cTot → st.head.tgtCat ≤ cTot →
      let p := kmpsParams M eS dM pM w
      let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
      let B := kmpsRegBound k (Fintype.card State) dM pM w.length
      ∃ (cat1 : List Bool) (tc1 : ℕ) (rp1 : KMPSRip),
        let st1 : KMPSState :=
          { st with
            head := { st.head with
              mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
            pow := stepPow st.pow, rip := rp1 }
        cat1.length = cTot ∧ tc1 ≤ cTot ∧
        SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
        Inv st1 cat1 ∧
        (∀ r u' v',
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat1 r u' v' +
            delta cat1 (stepPow st.pow) r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            delta cat st.pow r u' v') ∧
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
        st1.Bounded B) :
    ∀ (st : KMPSState) (cat : List Bool) (hin : st.head.inPos < w.length + 2)
        (htgtIn : st.head.tgtIn < w.length + 2),
      cat.length = cTot → st.params = kmpsParams M eS dM pM w → st.head.mode = 29 →
      idx st.pow ≤ lim → Inv st cat →
      st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) →
      st.head.catPos ≤ cTot → st.head.tgtCat ≤ cTot →
      let p := kmpsParams M eS dM pM w
      let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
      let B := kmpsRegBound k (Fintype.card State) dM pM w.length
      ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
        cat'.length = cTot ∧ tc' ≤ cTot ∧
        SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
        (∀ r u' v',
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
            decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
              delta cat st.pow r u' v') ∧
        let st' : KMPSState :=
          { st with
            head := { st.head with
              mode := exitMode, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
            pow := exitPow st.pow, rip := rp' }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
          st'.Bounded B := by
  intro st cat hin htgtIn hlenCat hp hmode hle hInv hB hcat htgtCat
  generalize hrem : lim - idx st.pow = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    obtain ⟨hstep, hBOut, hδ0⟩ :=
      hExit st cat hin htgtIn hlenCat hp hmode (by omega) hInv hB hcat htgtCat
    have hr := reaches_align_mat_noflip M eS dM pM (w := w) (st := st)
      (st' := { st with
        head := { st.head with
          mode := exitMode, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := exitPow st.pow })
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      hstep rfl rfl
    exact ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => by rw [hδ0 r u' v', add_zero], hr, hBOut⟩
  | succ rem' ih =>
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hInv1, hcomb, hreach1, hB1⟩ :=
      hBody st cat hin htgtIn hlenCat hp hmode (by omega) hInv hB hcat htgtCat
    let st1 : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := stepPow st.pow, rip := rp1 }
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih st1 cat1 htgtIn htgtIn hlen1 hp rfl (by dsimp only [st1]; rw [hidx_step]; omega) hInv1
        hB1 htc1 htc1 (by dsimp only [st1]; rw [hidx_step]; omega)
    exact ⟨cat', tc', rp', hlen', htc', hout2.trans hout1,
      fun r u' v' => (hmat2 r u' v').trans (hcomb r u' v'),
      by simpa only [st1, hexit_step] using hreach1.trans hreach2,
      by simpa only [st1, hexit_step] using hB2⟩

/-- Shared `mode 29 → mode 30` entry alignment to read bit `(regA, u, w, bi)`. -/
private theorem reaches_matMul_readA {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj < (kmpsParams M eS dM pM w).bitW)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let addrA := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regA st.pow.u st.pow.w st.pow.bi
    let st30b : KMPSState :=
      { st with head := { st.head with
        mode := 30, inPos := st.head.tgtIn, catPos := addrA, tgtCat := addrA } }
    addrA < cNeed ∧
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st30b htgtIn cat) ∧
      st30b.Bounded B := by
  intro p cNeed B addrA st30b
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  have haddrA_lt : addrA < cNeed := by
    dsimp only [addrA, p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed hrA hu hw hbi
  let st30a : KMPSState :=
    { st with head := { st.head with
      mode := 30, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := addrA } }
  have hr29 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st30a)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rw [kmpsStepMat_mode29 _ hmode]
      have hpe : st.params.extraBase = p.extraBase := by rw [hp]
      have hpk : st.params.kThr = p.kThr := by rw [hp]
      have hpb : st.params.bitW = p.bitW := by rw [hp]
      simp only [st30a, hpe, hpk, hpb, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw,
        Nat.ne_of_lt hbi, Nat.ne_of_lt hbj, addrA, ↓reduceIte]) rfl rfl
  have hB30a : st30a.Bounded B :=
    hB.with_head ((by decide : 30 ≤ 64).trans h64) htiB htiB htcB (haddrA_lt.le.trans hcNeed_B)
  have hal30 := reaches_align M eS dM pM st30a cat (by dsimp only [st30a]; decide) hB30a
    htgtIn htgtIn htgtCat (haddrA_lt.le.trans hcTot)
  exact ⟨haddrA_lt, hr29.trans hal30, hB30a.with_head_align⟩

private theorem reaches_matMul_bj_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj < (kmpsParams M eS dM pM w).bitW)
    (haBit : flatMatEntryBits (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW cat
      st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let bBit := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
      ⟨st.pow.bj, hbj⟩
    ∃ (cat1 : List Bool) (tc1 : ℕ) (rp1 : KMPSRip),
      cat1.length = cTot ∧ tc1 ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat1 r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              if bBit then signedOne st.pow.sign * (2 ^ (st.pow.bi + st.pow.bj) : ZMod (2 ^ p.bitW))
              else 0
            else 0) ∧
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
          pow := { st.pow with bj := st.pow.bj + 1 }, rip := rp1 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
        st1.Bounded B := by
  intro p cNeed B bBit
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, h2bwB, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, htiB, _, _⟩ := hB.head_le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hB.pow_le
  obtain ⟨haddrA_lt, hr_to_30b, hB30b⟩ :=
    reaches_matMul_readA M eS dM pM hcTot st cat hp hmode hrA hu hv hw hbi hbj hB hin htgtIn
      hcat htgtCat
  let addrA := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regA st.pow.u st.pow.w st.pow.bi
  let addrB := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regB st.pow.w st.pow.v st.pow.bj
  have haddrB_lt : addrB < cNeed := by
    dsimp only [addrB, p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed hrB hw hv hbj
  let st30b : KMPSState :=
    { st with head := { st.head with
      mode := 30, inPos := st.head.tgtIn, catPos := addrA, tgtCat := addrA } }
  let st31a : KMPSState := { st30b with head := { st30b.head with mode := 31, tgtCat := addrB } }
  have hpe : st.params.extraBase = p.extraBase := by rw [hp]
  have hpk : st.params.kThr = p.kThr := by rw [hp]
  have hpb : st.params.bitW = p.bitW := by rw [hp]
  have hr30 := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st30b) (st' := st31a)
    (hin := htgtIn) (cat := cat) (by dsimp only [st30b]; omega) (by dsimp only [st30b]; omega)
    rfl rfl
    (by
      rw [kmpsStepMat_mode30 _ rfl]
      have ha' : cat.getD addrA false = true := haBit
      have haddrA_cat : addrA < cat.length := hlenCat.symm ▸ (haddrA_lt.trans_le hcTot)
      simp only [st30b, st31a, catalyticTape_at_nat haddrA_cat, Option.getD_some, ha', hpe, hpk,
        hpb, addrB, ↓reduceIte])
    hB30b (haddrA_lt.le.trans hcTot) rfl rfl
  have hB31a : st31a.Bounded B :=
    hB30b.with_head ((by decide : 31 ≤ 64).trans h64) htiB htiB
      (haddrA_lt.le.trans hcNeed_B) (haddrB_lt.le.trans hcNeed_B)
  let st31b : KMPSState := { st31a with head := { st31a.head with catPos := addrB } }
  have hB31b : st31b.Bounded B := hB31a.with_head_align
  have hr_to_31b := (hr_to_30b.trans hr30).trans
    (reaches_align M eS dM pM st31a cat (by dsimp only [st31a]; decide) hB31a
      htgtIn htgtIn (haddrA_lt.le.trans hcTot) (haddrB_lt.le.trans hcTot))
  cases hb : bBit
  · let st1 : KMPSState :=
      { st31b with
        head := { st31b.head with mode := 29 },
        pow := { st.pow with bj := st.pow.bj + 1 } }
    have hr31 := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st31b) (st' := st1)
      (hin := htgtIn) (cat := cat) (by dsimp only [st31b, st31a]; omega)
      (by dsimp only [st31b, st31a]; omega) rfl rfl
      (by
        rw [kmpsStepMat_mode31 _ rfl]
        have hb' : cat.getD addrB false = false := hb
        simp only [st31b, st31a, st30b, st1,
          catalyticTape_at_nat (hlenCat.symm ▸ (haddrB_lt.trans_le hcTot)), Option.getD_some, hb',
          Bool.false_eq_true, ↓reduceIte])
      hB31b (haddrB_lt.le.trans hcTot) rfl rfl
    exact ⟨cat, addrB, st.rip, hlenCat, haddrB_lt.le.trans hcTot, SameOutsideRegionC.refl cat,
      fun r u' v' => by simp, hr_to_31b.trans hr31,
      (hB31b.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
        h6 h7 h8 h9 (by omega)⟩
  · let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { st31b with
        head := { st31b.head with mode := 25 }, pow := { st.pow with bj := st.pow.bj + 1 },
        rip := { base := base, pos := st.pow.bi + st.pow.bj, sign := st.pow.sign, ret := 29 } }
    have hr31 := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st31b) (st' := st25)
      (hin := htgtIn) (cat := cat) (by dsimp only [st31b, st31a]; omega)
      (by dsimp only [st31b, st31a]; omega) rfl rfl
      (by
        rw [kmpsStepMat_mode31 _ rfl]
        have hb' : cat.getD addrB false = true := hb
        simp only [st31b, st31a, st30b, st25,
          catalyticTape_at_nat (hlenCat.symm ▸ (haddrB_lt.trans_le hcTot)), Option.getD_some,
          hb', hpe, hpk, hpb, base, ↓reduceIte])
      hB31b (haddrB_lt.le.trans hcTot) rfl rfl
    have hbaseB : base ≤ B := by
      have hle := flatMatAddr_le_cNeed (extraBase := p.extraBase) (dPow := p.dPow) (bitW := p.bitW)
        hdst hu hv
      dsimp only [base, p, B] at hle ⊢
      omega
    have hB25 : st25.Bounded B :=
      ((hB31b.with_head_mode ((by decide : 25 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
        h6 h7 h8 h9 (by omega)).with_rip hbaseB (by omega) ((by decide : 29 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM hcTot st25 cat hlenCat hp rfl hdst hu hv rfl hB25
        htgtIn htgtIn (haddrB_lt.le.trans hcTot) (haddrB_lt.le.trans hcTot)
    exact ⟨cat1, tc1, { st25.rip with pos := pos1 }, hlen1, htc1, hout1,
      fun r u' v' => by
        dsimp only [p]
        have hm := hmat1 r u' v'
        dsimp only [st25] at hm
        simpa only [↓reduceIte] using hm,
      (hr_to_31b.trans hr31).trans hreach25, hB1⟩

private theorem reaches_matMul_bj {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj ≤ (kmpsParams M eS dM pM w).bitW)
    (haBit : flatMatEntryBits (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW cat
      st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let bBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ j : Fin p.bitW, if st.pow.bj ≤ j.val ∧ bBits j then
                signedOne st.pow.sign * (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ p.bitW))
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with bi := st.pow.bi + 1, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM p.bitW 29 (·.bj)
    (fun pw => { pw with bj := pw.bj + 1 }) (fun pw => { pw with bi := pw.bi + 1, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s ct => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.regA < 2 * p.dPow + 1 ∧
      s.pow.regB < 2 * p.dPow + 1 ∧ s.pow.dst ≠ s.pow.regA ∧ s.pow.dst ≠ s.pow.regB ∧
      s.pow.u < p.kThr + 1 ∧ s.pow.v < p.kThr + 1 ∧ s.pow.w < p.kThr + 1 ∧
      ∃ hbi' : s.pow.bi < p.bitW,
        flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w
          ⟨s.pow.bi, hbi'⟩ = true)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
        ∑ j : Fin p.bitW,
          if pw.bj ≤ j.val ∧
              flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regB pw.w pw.v j then
            signedOne pw.sign * (2 ^ (pw.bi + j.val) : ZMod (2 ^ p.bitW)) else 0
      else 0)
    (fun s ct _ _ _ hps hm hlim ⟨_, _, _, _, _, hu', hv', hw', hbi', _⟩ hBs _ _ => by
      have hpk : s.params.kThr = p.kThr := by rw [hps]
      have hpb : s.params.bitW = p.bitW := by rw [hps]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hBs.pow_le
      refine ⟨?_, (hBs.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
          h1 h2 h3 h4 h5 h6 h7 h8 (by omega) (Nat.zero_le _), fun r u' v' => ?_⟩
      · rw [kmpsStepMat_mode29 _ hm]
        simp only [hpk, hpb, Nat.ne_of_lt hu', Nat.ne_of_lt hv', Nat.ne_of_lt hw',
          Nat.ne_of_lt hbi', hlim, ↓reduceIte]
        congr 1
        rcases s with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
        dsimp only at hm
        subst hm
        rfl
      · suffices h0 : (∑ j : Fin p.bitW,
            if s.pow.bj ≤ j.val ∧
                flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
            then signedOne s.pow.sign * (2 ^ (s.pow.bi + j.val) : ZMod (2 ^ p.bitW)) else 0) = 0 by
          simp [h0]
        exact Finset.sum_eq_zero fun j _ => by
          have := j.isLt
          simp [show ¬ s.pow.bj ≤ j.val by omega])
    (fun s ct hinS htgtInS hlenS hps hm hlt ⟨hd', hrA', hrB', hneA', hneB', hu', hv', hw', hbi',
        haB'⟩ hBs hcatS htgtCatS => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_bj_step M eS dM pM hcTot s ct hlenS hps hm hd' hrA' hrB' hu' hv' hw'
          hbi' hlt haB' hBs hinS htgtInS hcatS htgtCatS
      have hregA_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regA, hrA'⟩)
        (fun _ _ h => hneA' h.1.symm) ⟨s.pow.u, hu'⟩ ⟨s.pow.w, hw'⟩
      have hregB_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regB, hrB'⟩)
        (fun _ _ h => hneB' h.1.symm) ⟨s.pow.w, hw'⟩ ⟨s.pow.v, hv'⟩
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hd', hrA', hrB', hneA', hneB', hu', hv', hw', hbi', hregA_eq.symm ▸ haB'⟩,
        fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hregB_eq, add_assoc]
      by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
      · simp only [hEq, and_self, ↓reduceIte]
        congr 1
        simpa only [ite_and] using fin_sum_ge_succ s.pow.bj hlt
          (fun j : Fin p.bitW =>
            if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
            then signedOne s.pow.sign * (2 ^ (s.pow.bi + j.val) : ZMod (2 ^ p.bitW)) else 0)
      · simp only [hEq, ↓reduceIte, add_zero])
    st cat hin htgtIn hlenCat hp hmode hbj
    ⟨hdst, hrA, hrB, hneA, hneB, hu, hv, hw, hbi, haBit⟩ hB hcat htgtCat

private theorem reaches_matMul_bi {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi ≤ (kmpsParams M eS dM pM w).bitW) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let aBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regA st.pow.u st.pow.w
    let bBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ i : Fin p.bitW, if st.pow.bi ≤ i.val ∧ aBits i then
                ∑ j : Fin p.bitW, if bBits j then
                  signedOne st.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW))
                else 0
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with w := st.pow.w + 1, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  let p := kmpsParams M eS dM pM w
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨hbwPos, hk1B, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM p.bitW 29 (·.bi)
    (fun pw => { pw with bi := pw.bi + 1, bj := 0 })
    (fun pw => { pw with w := pw.w + 1, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.regA < 2 * p.dPow + 1 ∧
      s.pow.regB < 2 * p.dPow + 1 ∧ s.pow.dst ≠ s.pow.regA ∧ s.pow.dst ≠ s.pow.regB ∧
      s.pow.u < p.kThr + 1 ∧ s.pow.v < p.kThr + 1 ∧ s.pow.w < p.kThr + 1 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
        ∑ i : Fin p.bitW,
          if pw.bi ≤ i.val ∧
              flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regA pw.u pw.w i then
            ∑ j : Fin p.bitW,
              if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regB pw.w pw.v j then
                signedOne pw.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0
          else 0
      else 0)
    (fun s ct _ _ _ hps hm hlim ⟨_, _, _, _, _, hu', hv', hw', hbj'⟩ hBs _ _ => by
      have hpk : s.params.kThr = p.kThr := by rw [hps]
      have hpb : s.params.bitW = p.bitW := by rw [hps]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _⟩ := hBs.pow_le
      refine ⟨?_, (hBs.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
          h1 h2 h3 h4 h5 h6 h7 (by dsimp only [p] at hw'; omega) (Nat.zero_le _) (Nat.zero_le _),
          fun r u' v' => ?_⟩
      · rw [kmpsStepMat_mode29 _ hm]
        simp only [hpk, hpb, Nat.ne_of_lt hu', Nat.ne_of_lt hv', Nat.ne_of_lt hw', hlim, ↓reduceIte]
        congr 1
        rcases s with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
          ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
        dsimp only at hm hbj'
        subst hm
        subst hbj'
        rfl
      · suffices h0 : (∑ i : Fin p.bitW,
            if s.pow.bi ≤ i.val ∧
                flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w i
            then ∑ j : Fin p.bitW,
              if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
              then signedOne s.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0
            else 0) = 0 by simp [h0]
        exact Finset.sum_eq_zero fun i _ => by
          have := i.isLt
          simp [show ¬ s.pow.bi ≤ i.val by omega])
    (fun s ct hinS htgtInS hlenS hps hm hlt ⟨hd', hrA', hrB', hneA', hneB', hu', hv', hw', hbj'⟩
        hBs hcatS htgtCatS => by
      have hsplit := fin_sum_ge_succ s.pow.bi hlt (fun i : Fin p.bitW =>
        if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w i then
          ∑ j : Fin p.bitW,
            if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
            then signedOne s.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0
        else 0)
      cases ha : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w
          ⟨s.pow.bi, hlt⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hBs.pow_le
        obtain ⟨haddrA_lt, hr_to_30b, hB30b⟩ :=
          reaches_matMul_readA M eS dM pM hcTot s ct hps hm hrA' hu' hv' hw' hlt (by omega)
            hBs hinS htgtInS hcatS htgtCatS
        let addrA := flatMatAddr p.extraBase (p.kThr + 1) p.bitW s.pow.regA s.pow.u s.pow.w s.pow.bi
        let st30b : KMPSState :=
          { s with head := { s.head with
            mode := 30, inPos := s.head.tgtIn, catPos := addrA, tgtCat := addrA } }
        let st1 : KMPSState :=
          { st30b with
            head := { st30b.head with mode := 29 },
            pow := { s.pow with bi := s.pow.bi + 1, bj := 0 } }
        have hr30 := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st30b) (st' := st1)
          (hin := htgtInS) (cat := ct) (by dsimp only [st30b]; omega) (by dsimp only [st30b]; omega)
          rfl rfl
          (by
            rw [kmpsStepMat_mode30 _ rfl]
            have ha' : ct.getD addrA false = false := ha
            have haddrA_ct : addrA < ct.length := hlenS.symm ▸ (haddrA_lt.trans_le hcTot)
            simp only [st30b, st1, catalyticTape_at_nat haddrA_ct, Option.getD_some, ha',
              Bool.false_eq_true, ↓reduceIte])
          hB30b (haddrA_lt.le.trans hcTot) rfl rfl
        refine ⟨ct, addrA, s.rip, hlenS, haddrA_lt.le.trans hcTot, SameOutsideRegionC.refl ct,
          ⟨hd', hrA', hrB', hneA', hneB', hu', hv', hw', rfl⟩, fun r u' v' => ?_,
          hr_to_30b.trans hr30,
          (hB30b.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
            h6 h7 h8 (by dsimp only [p] at hlt; omega) (Nat.zero_le _)⟩
        by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
        · simp only [hEq, and_self, ↓reduceIte]
          congr 1
          simpa only [ha, Bool.false_eq_true, ↓reduceIte, zero_add, ite_and] using hsplit
        · simp only [hEq, ↓reduceIte, add_zero]
      · obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
          reaches_matMul_bj M eS dM pM hcTot s ct hlenS hps hm hd' hrA' hrB' hneA' hneB'
            hu' hv' hw' hlt (by omega) ha hBs hinS htgtInS hcatS htgtCatS
        have hregA_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regA, hrA'⟩)
          (fun _ _ h => hneA' h.1.symm) ⟨s.pow.u, hu'⟩ ⟨s.pow.w, hw'⟩
        have hregB_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regB, hrB'⟩)
          (fun _ _ h => hneB' h.1.symm) ⟨s.pow.w, hw'⟩ ⟨s.pow.v, hv'⟩
        refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
          ⟨hd', hrA', hrB', hneA', hneB', hu', hv', hw', rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
        rw [hmat1 r u' v', hregA_eq, hregB_eq, add_assoc]
        by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
        · simp only [hEq, and_self, ↓reduceIte, hbj', Nat.zero_le, true_and]
          congr 1
          simpa only [ha, ↓reduceIte, ite_and] using hsplit
        · simp only [hEq, ↓reduceIte, add_zero])
    st cat hin htgtIn hlenCat hp hmode hbi
    ⟨hdst, hrA, hrB, hneA, hneB, hu, hv, hw, hbj0⟩ hB hcat htgtCat

private theorem reaches_matMul_w {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ wk : Fin (p.kThr + 1), if st.pow.w ≤ wk.val then
                signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ u' wk * S ⟨st.pow.regB, hrB⟩ wk v')
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with v := st.pow.v + 1, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 29 (·.w)
    (fun pw => { pw with w := pw.w + 1, bi := 0, bj := 0 })
    (fun pw => { pw with v := pw.v + 1, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.regA = st.pow.regA ∧ s.pow.regB = st.pow.regB ∧
      s.pow.dst ≠ st.pow.regA ∧ s.pow.dst ≠ st.pow.regB ∧ s.pow.u < p.kThr + 1 ∧
      s.pow.v < p.kThr + 1 ∧ s.pow.bi = 0 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
        ∑ wk : Fin (p.kThr + 1), if pw.w ≤ wk.val then
          signedOne pw.sign *
            (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ u' wk *
              decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩ wk v')
        else 0
      else 0)
    (fun s ct _ _ _ hps hm hlim ⟨_, _, _, _, _, hu', hv', hbi', hbj'⟩ hBs _ _ => by
      have hpk : s.params.kThr = p.kThr := by rw [hps]
      obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _⟩ := hBs.pow_le
      refine ⟨?_, (hBs.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
          h1 h2 h3 h4 h5 h6 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
          fun r u' v' => ?_⟩
      · rw [kmpsStepMat_mode29 _ hm]
        simp only [hpk, Nat.ne_of_lt hu', Nat.ne_of_lt hv', hlim, ↓reduceIte]
        congr 1
        rcases s with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
          ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
        dsimp only at hm hbi' hbj'
        subst hm
        subst hbi'
        subst hbj'
        rfl
      · suffices h0 : (∑ wk : Fin (p.kThr + 1), if s.pow.w ≤ wk.val then
            signedOne s.pow.sign *
              (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ u' wk *
                decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩ wk v')
            else 0) = 0 by simp [h0]
        exact Finset.sum_eq_zero fun wk _ => by
          have := wk.isLt
          simp [show ¬ s.pow.w ≤ wk.val by omega])
    (fun s ct hinS htgtInS hlenS hps hm hlt ⟨hd', hrAeq, hrBeq, hneA', hneB', hu', hv', hbi', hbj'⟩
        hBs hcatS htgtCatS => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_bi M eS dM pM hcTot s ct hlenS hps hm hd' (hrAeq ▸ hrA) (hrBeq ▸ hrB)
          (hrAeq ▸ hneA') (hrBeq ▸ hneB') hu' hv' hlt (by omega) hbj' hBs hinS htgtInS hcatS
          htgtCatS
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hrA⟩ (fun _ _ h => hneA' h.1.symm)
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hrB⟩ (fun _ _ h => hneB' h.1.symm)
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hd', hrAeq, hrBeq, hneA', hneB', hu', hv', rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, add_assoc]
      by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
      · rcases hEq with ⟨hr, hu'e, hv'e⟩
        simp only [hr, hu'e, hv'e, and_self, ↓reduceIte, hbi', Nat.zero_le, true_and]
        congr 1
        have hterm : (∑ i : Fin p.bitW,
              if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w i
              then ∑ j : Fin p.bitW,
                if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
                then signedOne s.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0
              else 0) =
            signedOne s.pow.sign *
              (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                  ⟨st.pow.regA, hrA⟩ u' ⟨s.pow.w, hlt⟩ *
                decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                  ⟨st.pow.regB, hrB⟩ ⟨s.pow.w, hlt⟩ v') := by
          simp only [decodeMatRegFile, Matrix.of_apply, hrAeq, hrBeq, hu'e, hv'e, ofBits_mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct st.pow.regA s.pow.u s.pow.w i
          · simp
          · simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            cases flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct st.pow.regB s.pow.w s.pow.v j
            · simp
            · simp
        rw [hterm]
        exact fin_sum_ge_succ s.pow.w hlt (fun wk : Fin (p.kThr + 1) =>
          signedOne s.pow.sign *
            (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ u' wk *
              decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩ wk v'))
      · simp only [hEq, ↓reduceIte, add_zero])
    st cat hin htgtIn hlenCat hp hmode hw
    ⟨hdst, rfl, rfl, hneA, hneB, hu, hv, hbi0, hbj0⟩ hB hcat htgtCat

private theorem reaches_matMul_v {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if (r.val = st.pow.dst ∧ u'.val = st.pow.u) ∧ st.pow.v ≤ v'.val then
              signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩) u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := st.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 29 (·.v)
    (fun pw => { pw with v := pw.v + 1, w := 0, bi := 0, bj := 0 })
    (fun pw => { pw with u := pw.u + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.regA = st.pow.regA ∧ s.pow.regB = st.pow.regB ∧
      s.pow.dst ≠ st.pow.regA ∧ s.pow.dst ≠ st.pow.regB ∧ s.pow.u < p.kThr + 1 ∧
      s.pow.w = 0 ∧ s.pow.bi = 0 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if (r.val = pw.dst ∧ u'.val = pw.u) ∧ pw.v ≤ v'.val then
        signedOne pw.sign *
          (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ *
            decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩) u' v'
      else 0)
    (fun s ct _ _ _ hps hm hlim ⟨_, _, _, _, _, hu', hw', hbi', hbj'⟩ hBs _ _ => by
      have hpk : s.params.kThr = p.kThr := by rw [hps]
      obtain ⟨h1, h2, h3, h4, h5, _, _, _, _, _⟩ := hBs.pow_le
      refine ⟨?_, (hBs.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
          h1 h2 h3 h4 h5 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
          fun r u' v' => ?_⟩
      · rw [kmpsStepMat_mode29 _ hm]
        simp only [hpk, Nat.ne_of_lt hu', hlim, ↓reduceIte]
        congr 1
        rcases s with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
          ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
        dsimp only at hm hw' hbi' hbj'
        subst hm
        subst hw'
        subst hbi'
        subst hbj'
        rfl
      · have := v'.isLt
        dsimp only [p] at hlim
        simp [show ¬ s.pow.v ≤ v'.val by omega])
    (fun s ct hinS htgtInS hlenS hps hm hlt ⟨hd', hrAeq, hrBeq, hneA', hneB', hu', hw', hbi', hbj'⟩
        hBs hcatS htgtCatS => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_w M eS dM pM hcTot s ct hlenS hps hm hd' (hrAeq ▸ hrA) (hrBeq ▸ hrB)
          (hrAeq ▸ hneA') (hrBeq ▸ hneB') hu' hlt (by omega) hbi' hbj' hBs hinS htgtInS hcatS
          htgtCatS
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hrA⟩ (fun _ _ h => hneA' h.1.symm)
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hrB⟩ (fun _ _ h => hneB' h.1.symm)
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hd', hrAeq, hrBeq, hneA', hneB', hu', rfl, rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, add_assoc]
      have hmul : (if r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v then
            ∑ wk : Fin (p.kThr + 1), if s.pow.w ≤ wk.val then
              signedOne s.pow.sign *
                (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                    ⟨s.pow.regA, hrAeq ▸ hrA⟩ u' wk *
                  decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                    ⟨s.pow.regB, hrBeq ▸ hrB⟩ wk v')
            else 0 else 0) =
          if (r.val = s.pow.dst ∧ u'.val = s.pow.u) ∧ v'.val = s.pow.v then
            signedOne s.pow.sign *
              (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ *
                decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩) u' v'
          else 0 := by
        simp only [hw', Nat.zero_le, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, and_assoc]
        congr 1
        · congr 1
          ext wk
          simp only [hrAeq, hrBeq]
      rw [hmul, ite_step_add_tail])
    st cat hin htgtIn hlenCat hp hmode hv
    ⟨hdst, rfl, rfl, hneA, hneB, hu, hw0, hbi0, hbj0⟩ hB hcat htgtCat

private theorem reaches_matMul_u {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then
              signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩) u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 32 (·.u)
    (fun pw => { pw with u := pw.u + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun pw => { pw with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.regA = st.pow.regA ∧ s.pow.regB = st.pow.regB ∧
      s.pow.dst ≠ st.pow.regA ∧ s.pow.dst ≠ st.pow.regB ∧ s.pow.v = 0 ∧ s.pow.w = 0 ∧
      s.pow.bi = 0 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ pw.u ≤ u'.val then
        signedOne pw.sign *
          (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ *
            decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hrB⟩) u' v'
      else 0)
    (fun s ct _ _ _ hps hm hlim ⟨_, _, _, _, _, hv', hw', hbi', hbj'⟩ hBs _ _ => by
      have hpk : s.params.kThr = p.kThr := by rw [hps]
      have hpwEq : { s.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 } = s.pow := by
        rcases s with ⟨hd, pr, co, tr, bs, q, sr, ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
        dsimp only at hlim hv' hw' hbi' hbj'
        subst hlim
        subst hv'
        subst hw'
        subst hbi'
        subst hbj'
        rfl
      refine ⟨?_, by simpa only [hpwEq] using
          hBs.with_head_align.with_head_mode ((by decide : 32 ≤ 64).trans h64),
          fun r u' v' => ?_⟩
      · rw [kmpsStepMat_mode29 _ hm]
        simp [hpk, hlim, hpwEq]
      · have := u'.isLt
        dsimp only [p] at hlim
        simp [show ¬ s.pow.u ≤ u'.val by omega])
    (fun s ct hinS htgtInS hlenS hps hm hlt ⟨hd', hrAeq, hrBeq, hneA', hneB', hv', hw', hbi', hbj'⟩
        hBs hcatS htgtCatS => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_v M eS dM pM hcTot s ct hlenS hps hm hd' (hrAeq ▸ hrA) (hrBeq ▸ hrB)
          (hrAeq ▸ hneA') (hrBeq ▸ hneB') hlt (by omega) hw' hbi' hbj' hBs hinS htgtInS hcatS
          htgtCatS
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hrA⟩ (fun _ _ h => hneA' h.1.1.symm)
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hrB⟩ (fun _ _ h => hneB' h.1.1.symm)
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hd', hrAeq, hrBeq, hneA', hneB', rfl, rfl, rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, hv', add_assoc]
      have hfin : (⟨s.pow.regA, hrAeq ▸ hrA⟩ : Fin (2 * p.dPow + 1)) = ⟨st.pow.regA, hrA⟩ ∧
          (⟨s.pow.regB, hrBeq ▸ hrB⟩ : Fin (2 * p.dPow + 1)) = ⟨st.pow.regB, hrB⟩ :=
        ⟨Fin.ext hrAeq, Fin.ext hrBeq⟩
      rw [hfin.1, hfin.2]
      simpa only [Nat.zero_le, and_true] using
        congrArg (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct r u' v' + ·)
          (ite_step_add_tail (r.val = s.pow.dst) u'.val s.pow.u
            (signedOne s.pow.sign *
              (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hrA⟩ *
                decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                  ⟨st.pow.regB, hrB⟩) u' v')))
    st cat hin htgtIn hlenCat hp hmode hu
    ⟨hdst, rfl, rfl, hneA, hneB, hv0, hw0, hbi0, hbj0⟩ hB hcat htgtCat

private theorem reaches_matMul {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ +
            signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩)) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach', hB'⟩ :=
    reaches_matMul_u M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
      (by omega) hv0 hw0 hbi0 hbj0 hB hin htgtIn hcat htgtCat
  exact ⟨cat', tc', rp', hlen', htc', hout',
    fun_update_of_pointwise fun r u' v' => by
      simpa only [hu0, Nat.zero_le, and_true] using hmat' r u' v',
    hreach', hB'⟩

/-! ### Iterative `matPowIterStep` dispatcher (`mode 32`) -/

private theorem matPowTarget_val_eq (d restLen : ℕ) (fWT : Bool) :
    (matPowTarget d restLen fWT).val =
      if restLen = 0 then 0
      else if restLen ≤ d then
        if fWT then 2 * (d - restLen) + 2 else 2 * (d - restLen) + 1
      else 0 := by
  unfold matPowTarget
  split_ifs <;> rfl

/-- Shared base-37 stack unpack facts for `reaches_matPowStep_{mul,push}` and `reaches_matPowStep`.
-/
private theorem matPowStack_unpack {stk stkLen : ℕ} {f : MatPowFrame} {rest : List MatPowFrame}
    (hstk : stk = encodeMatPowStack (f :: rest)) (hstkLen : stkLen = (f :: rest).length) :
    stk ≠ 0 ∧
    stk % 37 - 1 = encodeMatPowFrame f ∧
    stk / 37 = encodeMatPowStack rest ∧
    stkLen - 1 = rest.length ∧
    decide (encodeMatPowFrame f / 18 = 1) = f.whichTarget ∧
    decide (encodeMatPowFrame f / 9 % 2 = 1) = f.sign ∧
    encodeMatPowFrame f % 9 = f.phase.val := by
  have hlt : encodeMatPowFrame f + 1 < 37 := Nat.succ_lt_succ (encodeMatPowFrame_lt f)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, encodeMatPowFrame_mod_9 f⟩
  · rw [hstk]
    exact Nat.ne_of_gt (encodeStackBase_cons_pos 37 encodeMatPowFrame f rest)
  · rw [hstk]
    exact encodeStackBase_cons_mod hlt rest
  · rw [hstk]
    exact encodeStackBase_cons_div hlt rest
  · rw [hstkLen]
    simp
  · rw [encodeMatPowFrame_div_18]
    cases f.whichTarget <;> decide
  · rw [encodeMatPowFrame_div_9_mod_2]
    cases f.sign <;> decide

private theorem reaches_matPowStep_mul {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot k' : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (heven : f.phase.val % 2 = 0)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let mulSign := if f.phase.val = 0 ∨ f.phase.val = 4 then f.sign else !f.sign
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    ∃ (cat' : List Bool) (tc' : ℕ) (pw' : KMPSPow) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S dst
          (S dst + signedOne mulSign *
            (S ⟨2 * k' + 1, by dsimp only [p]; omega⟩ *
              S ⟨2 * k' + 2, by dsimp only [p]; omega⟩)) ∧
      pw'.stk = encodeMatPowStack (f' :: rest) ∧ pw'.stkLen = (f' :: rest).length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S f' mulSign dst
  obtain ⟨_, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  have hdst_val : (if rest.length = 0 then 0 else if rest.length ≤ p.dPow then
        if f.whichTarget then 2 * (k' + 1) + 2 else 2 * (k' + 1) + 1
        else 0) = dst.val := by
    have h := (matPowTarget_val_eq p.dPow rest.length f.whichTarget).symm
    dsimp only [p] at h ⊢
    rw [hk] at h
    exact h
  have hdisj := matPowTarget_disjoint f.whichTarget hk
  have hpd : st.params.dPow = p.dPow := by rw [hp]
  let st29 : KMPSState :=
    { st with
      head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      pow := { st.pow with
        stk := encodeMatPowStack (f' :: rest), dst := dst.val,
        regA := 2 * k' + 1, regB := 2 * k' + 2, sign := mulSign,
        u := 0, v := 0, w := 0, bi := 0, bj := 0 } }
  have hr32 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st29)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rw [kmpsStepMat_mode32 _ hmode]
      unfold kmpsStepMatMode32
      have hcode : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) +
          (f.phase.val + 1) = encodeMatPowFrame f' := rfl
      dsimp only [p] at hdst_val
      simp only [st29, hpd, p, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9, hk, hdst_val,
        Nat.succ_ne_zero, Nat.ne_of_lt hph8, heven, hcode, add_tsub_cancel_right,
        encodeMatPowStack, encodeStackBase, mulSign, ↓reduceIte, add_assoc]) rfl rfl
  have hB29 : st29.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
      (encodeMatPowStack_le_bound hlenStk h37)
      (by rw [hstkLen]; simp only [List.length_cons] at hlenStk ⊢; omega)
      (by have := dst.isLt; dsimp only [p] at *; omega)
      (by dsimp only [p] at *; omega) (by dsimp only [p] at *; omega)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach29, hB'⟩ :=
    reaches_matMul M eS dM pM hcTot st29 cat hlenCat hp rfl dst.isLt
      (by dsimp only [st29]; omega) (by dsimp only [st29]; omega)
      (fun h => hdisj.1 (Fin.ext h)) (fun h => hdisj.2 (Fin.ext h))
      rfl rfl rfl rfl rfl hB29 htgtIn htgtIn htgtCat htgtCat
  exact ⟨cat', tc', { st29.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rp',
    hlen', htc', hout', by simpa only [st29] using hmat', rfl, hstkLen,
    hr32.trans hreach29, hB'⟩

private theorem reaches_matPowStep_push {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot k' : ℕ}
    (st : KMPSState) (cat : List Bool)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (hodd : f.phase.val % 2 ≠ 0)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let ch : MatPowFrame :=
      ⟨decide (f.phase.val = 3 ∨ f.phase.val = 7), decide (f.phase.val = 1 ∨ f.phase.val = 3),
        ⟨0, by decide⟩⟩
    ∃ (pw' : KMPSPow),
      pw'.stk = encodeMatPowStack (ch :: f' :: rest) ∧ pw'.stkLen = (ch :: f' :: rest).length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat,
            tgtCat := st.head.tgtCat },
          pow := pw' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat) ∧
        st'.Bounded B := by
  intro B f' ch
  obtain ⟨_, _, _, _, _, _, _, _, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  have hpd : st.params.dPow = (kmpsParams M eS dM pM w).dPow := by rw [hp]
  let stOut : KMPSState :=
    { st with
      head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      pow := { st.pow with
        stk := encodeMatPowStack (ch :: f' :: rest), stkLen := st.pow.stkLen + 1 } }
  have hr32 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rw [kmpsStepMat_mode32 _ hmode]
      unfold kmpsStepMatMode32
      have hc1 : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) +
          (f.phase.val + 1) = encodeMatPowFrame f' := rfl
      have hc2 : (if decide (f.phase.val = 3 ∨ f.phase.val = 7) = true then 18 else 0) +
          (if decide (f.phase.val = 1 ∨ f.phase.val = 3) = true then 9 else 0) =
          encodeMatPowFrame ch := by
        simp [encodeMatPowFrame, ch]
      simp only [stOut, hpd, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9, hk,
        Nat.succ_ne_zero, Nat.ne_of_lt hph8, hodd, hc1, hc2, encodeMatPowStack, encodeStackBase,
        ↓reduceIte, add_assoc]) rfl rfl
  have hlen2 : (ch :: f' :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1 := by
    simp
    omega
  obtain ⟨_, _, hpw3, hpw4, hpw5, hpw6, hpw7, hpw8, hpw9, hpw10⟩ := hB.pow_le
  have hBOut : stOut.Bounded B :=
    hB.with_head_align.with_pow (encodeMatPowStack_le_bound hlen2 h37)
      (by rw [hstkLen]; simp; omega) hpw3 hpw4 hpw5 hpw6 hpw7 hpw8 hpw9 hpw10
  have hstEq : stOut = { st with
      head := { st.head with
        mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
      pow := stOut.pow } := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
    dsimp only at hmode
    subst hmode
    rfl
  exact ⟨stOut.pow, rfl, by dsimp only [stOut]; rw [hstkLen]; simp,
    by simpa only [← hstEq] using hr32, hstEq ▸ hBOut⟩

private theorem reaches_matPowStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let stepRes := matPowIterStep A p.dPow (f :: rest, S)
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' = stepRes.2 ∧
      pw'.stk = encodeMatPowStack stepRes.1 ∧ pw'.stkLen = stepRes.1.length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S stepRes
  obtain ⟨_, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  have hrest_le : rest.length ≤ p.dPow := by
    simp only [List.length_cons] at hlenStk
    dsimp only [p]
    omega
  have hrest_le_B : rest.length ≤ B := by
    dsimp only [p] at hrest_le
    omega
  have hrestStkB : encodeMatPowStack rest ≤ B :=
    encodeMatPowStack_le_bound (Nat.le_succ_of_le hrest_le) h37
  have hpd : st.params.dPow = p.dPow := by rw [hp]
  obtain ⟨_, _, hpw3, hpw4, hpw5, hpw6, hpw7, hpw8, hpw9, hpw10⟩ := hB.pow_le
  cases hk : (kmpsParams M eS dM pM w).dPow - rest.length with
  | zero =>
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    let st28 : KMPSState :=
      { st with
        head := { st.head with mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with
          stk := encodeMatPowStack rest, stkLen := rest.length, dst := dst.val, sign := f.sign,
          u := 0, v := 0 } }
    have hr32 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := st28)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepMat_mode32 _ hmode]
        unfold kmpsStepMatMode32
        have hdst_val : (if rest.length = 0 then 0
            else if rest.length ≤ (kmpsParams M eS dM pM w).dPow then
              if f.whichTarget = true then 2 * 0 + 2 else 2 * 0 + 1
            else 0) = dst.val := by
          have h := (matPowTarget_val_eq p.dPow rest.length f.whichTarget).symm
          dsimp only [p] at h
          rw [hk] at h
          exact h
        simp only [st28, hpd, p, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hk, hdst_val,
          ↓reduceIte]) rfl rfl
    have hdstB : dst.val ≤ B := by
      have := dst.isLt
      dsimp only [p] at *
      omega
    have hB28 : st28.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 28 ≤ 64).trans h64)).with_pow
        hrestStkB hrest_le_B hdstB hpw4 hpw5 (Nat.zero_le _) (Nat.zero_le _) hpw8 hpw9 hpw10
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach28, hB'⟩ :=
      reaches_matAdd M eS dM pM hcTot st28 cat hlenCat hp rfl dst.isLt rfl rfl hoff hsmall hB28
        htgtIn htgtIn htgtCat htgtCat
    have hres_eq : stepRes = (rest, Function.update S dst (S dst + signedOne f.sign * A)) :=
      matPowIterStep_eq_zero A p.dPow f rest S hk
    exact ⟨cat', inP', catP', q', tr', { st28.pow with u := p.kThr + 1, v := 0 }, rp', hin',
      hlen', hcatP', hout', by rw [hmat', hres_eq], by rw [hres_eq], by rw [hres_eq],
      hr32.trans hreach28, hB'⟩
  | succ k' =>
    rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
    have hmstep := matPowIterStep_succ_eq A p.dPow k' wT sgn hph rest hk S
    by_cases h8 : ph = 8
    · subst h8
      let stOut : KMPSState :=
        { st with
          head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat },
          pow := { st.pow with stk := encodeMatPowStack rest, stkLen := rest.length } }
      have hr32 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
        (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by
          rw [kmpsStepMat_mode32 _ hmode]
          unfold kmpsStepMatMode32
          simp only [stOut, hpd, p, hstkPos, hmod, hdiv, hrestLen, hmod9, hk, Nat.succ_ne_zero,
            ↓reduceIte]) rfl rfl
      have hBOut : stOut.Bounded B :=
        hB.with_head_align.with_pow hrestStkB hrest_le_B hpw3 hpw4 hpw5
          hpw6 hpw7 hpw8 hpw9 hpw10
      have hstEq : stOut = { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := st.tour, query := st.query, pow := stOut.pow, rip := st.rip } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
        dsimp only at hmode
        subst hmode
        rfl
      simp only [lt_irrefl, ↓reduceDIte] at hmstep
      have hstepRes : stepRes = (rest, S) := hmstep
      exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, stOut.pow, st.rip, htgtIn,
        hlenCat, htgtCat, SameOutsideRegionC.refl cat, hstepRes.symm ▸ rfl, hstepRes.symm ▸ rfl,
        hstepRes.symm ▸ rfl, by simpa only [← hstEq] using hr32, hstEq ▸ hBOut⟩
    · have hph8 : ph < 8 := by omega
      simp only [hph8, ↓reduceDIte] at hmstep
      by_cases heven : ph % 2 = 0
      · obtain ⟨cat', tc', pw', rp', hlen', htc', hout', hmat', hstk', hlenStk', hreach', hB'⟩ :=
          reaches_matPowStep_mul M eS dM pM hcTot st cat hlenCat hp hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest
            hlenStk hk hph8 heven hstk hstkLen hB hin htgtIn hcat htgtCat
        have hsgn_iff : (ph = 0 ∨ ph = 4) ↔ ph / 2 % 2 = 0 := by omega
        simp only [heven, ↓reduceIte, ← hsgn_iff] at hmstep
        have hstepRes : stepRes = _ := hmstep
        exact ⟨cat', st.head.tgtIn, tc', st.query, st.tour, pw', rp', htgtIn, hlen', htc', hout',
          hstepRes.symm ▸ hmat', hstepRes.symm ▸ hstk', hstepRes.symm ▸ hlenStk', hreach', hB'⟩
      · obtain ⟨pw', hstk', hlen', hreach', hB'⟩ :=
          reaches_matPowStep_push M eS dM pM st cat hp hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest
            hk hph8 heven hstk hstkLen hB hin htgtIn hcat htgtCat
        simp only [heven, ↓reduceIte] at hmstep
        have hstepRes : stepRes = _ := hmstep
        exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, pw', st.rip, htgtIn,
          hlenCat, htgtCat, SameOutsideRegionC.refl cat, hstepRes.symm ▸ rfl,
          hstepRes.symm ▸ hstk', hstepRes.symm ▸ hlen', hreach', hB'⟩

private theorem reaches_matPowIter_noop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot t : ℕ}
    (st : KMPSState) (cat : List Bool) (stk0 : List MatPowFrame)
    (hlenCat : cat.length = cTot) (hmode : st.head.mode = 32)
    (hstk : st.pow.stk = encodeMatPowStack stk0) (hstkLen : st.pow.stkLen = stk0.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hfix :
      let p := kmpsParams M eS dM pM w
      let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
        (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
      let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
      (matPowIterStep A p.dPow)^[t] (stk0, S) = (stk0, S)) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let res := (matPowIterStep A p.dPow)^[t] (stk0, S)
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' = res.2 ∧
      pw'.stk = encodeMatPowStack res.1 ∧ pw'.stkLen = res.1.length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  have hstEq :
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
      { st with
        head := { st.head with
          mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := st.tour, query := st.query, pow := st.pow, rip := st.rip } := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
    dsimp only at hmode
    subst hmode
    rfl
  exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.pow, st.rip, htgtIn,
    hlenCat, htgtCat, SameOutsideRegionC.refl cat, by rw [hfix],
    by rw [hfix]; exact hstk, by rw [hfix]; exact hstkLen,
    by simpa only [← hstEq] using hal, hstEq ▸ hB.with_head_align⟩

private theorem reaches_matPowIter {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (t : ℕ) (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (stk0 : List MatPowFrame) (hlen0 : stk0.length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encodeMatPowStack stk0) (hstkLen : st.pow.stkLen = stk0.length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let res := (matPowIterStep A p.dPow)^[t] (stk0, S)
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' = res.2 ∧
      pw'.stk = encodeMatPowStack res.1 ∧ pw'.stkLen = res.1.length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  induction t generalizing st cat stk0 hin htgtIn hcat htgtCat with
  | zero =>
    exact reaches_matPowIter_noop M eS dM pM st cat stk0 hlenCat hmode hstk hstkLen hB hin htgtIn
      hcat htgtCat rfl
  | succ t ih =>
    cases stk0 with
    | nil =>
      refine reaches_matPowIter_noop M eS dM pM st cat [] hlenCat hmode hstk hstkLen hB hin htgtIn
        hcat htgtCat ?_
      clear ih
      induction t with
      | zero => rfl
      | succ n ihn =>
        dsimp only at ihn ⊢
        rw [Function.iterate_succ_apply]
        exact ihn
    | cons f rest =>
      obtain ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
        hstk1, hlen1Stk, hreach1, hB1⟩ :=
        reaches_matPowStep M eS dM pM hcTot st cat hlenCat hp hmode f rest hlen0 hstk hstkLen
          hoff hsmall hB hin htgtIn hcat htgtCat
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := tr1, query := q1, pow := pw1, rip := rp1 }
      have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
        hout1.catSlice_eq hoff (hoff.trans (hex_le.trans hcTot))
      have hlen1_le : (matPowIterStep A p.dPow (f :: rest, S)).1.length ≤ p.dPow + 1 :=
        matPowIterStep_stack_le A p.dPow 1 (f :: rest) hlen0 S
      obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2, hmat2,
        hstk2, hlen2Stk, hreach2, hB2⟩ :=
        ih st1 cat1 hlen1 hp rfl _ hlen1_le hstk1 hlen1Stk hoff
          (by dsimp only [st1]; rw [hslice1]; exact hsmall) hB1 hin1 hin1 hcat1 hcat1
      refine ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2.trans hout1,
        ?_, ?_, ?_, hreach1.trans hreach2, hB2⟩
      · rw [Function.iterate_succ_apply]
        dsimp only [st1] at hmat2
        rw [hslice1, hmat1] at hmat2
        exact hmat2
      · rw [Function.iterate_succ_apply]
        dsimp only [st1] at hstk2
        rw [hslice1, hmat1] at hstk2
        exact hstk2
      · rw [Function.iterate_succ_apply]
        dsimp only [st1] at hlen2Stk
        rw [hslice1, hmat1] at hlen2Stk
        exact hlen2Stk

/-- Complete iterative catalytic matrix-powering pass (`mode 32` to `mode 37`/`39`):
adds `signedOne passSign * A ^ (2 ^ dPow)` into matrix register `0`, restores registers `1..2d`,
and preserves all bits outside region `C`. -/
theorem reaches_matPowPass {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (hstk : st.pow.stk = if st.stream.passSign then 10 else 1) (hstkLen : st.pow.stkLen = 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S (0 : Fin (2 * p.dPow + 1))
          (S 0 + signedOne st.stream.passSign * A ^ p.lPow) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := if st.stream.passSign then 37 else 39,
            inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  let stk0 : List MatPowFrame := [⟨false, st.stream.passSign, ⟨0, by decide⟩⟩]
  have hstk0 : st.pow.stk = encodeMatPowStack stk0 := by
    rw [hstk]
    cases hps : st.stream.passSign <;>
      simp [stk0, encodeMatPowStack, encodeStackBase, encodeMatPowFrame, hps]
  obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout', hmat',
    hstk', _, hreach1, hB1⟩ :=
    reaches_matPowIter M eS dM pM hcTot (matPowIterSteps p.dPow) st cat hlenCat hp hmode
      stk0 (by simp [stk0]) hstk0 hstkLen hoff hsmall hB hin htgtIn hcat htgtCat
  have hspec := matPowIterStep_spec A p.dPow st.stream.passSign S
  rw [hspec] at hmat' hstk'
  let stEnd : KMPSState :=
    { st with
      head := { st.head with
        mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := tr', query := q', pow := pw', rip := rp' }
  let stOut : KMPSState :=
    { stEnd with head := { stEnd.head with mode := if st.stream.passSign then 37 else 39 } }
  have hrEnd := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := stEnd) (st' := stOut)
    (hin := hin') (cat := cat') (by dsimp only [stEnd]; omega) (by dsimp only [stEnd]; omega)
    rfl rfl
    (by
      rw [kmpsStepMat_mode32 _ rfl]
      unfold kmpsStepMatMode32
      have hstk0' : pw'.stk = 0 := hstk'
      simp only [stEnd, stOut, hstk0', ↓reduceIte]) hB1 hcatP' rfl rfl
  have hmodeB : (if st.stream.passSign then 37 else 39) ≤ B := by
    cases st.stream.passSign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [B]
      omega
    · simp only [↓reduceIte]
      dsimp only [B]
      omega
  exact ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout',
    by dsimp only [p] at hmat' ⊢; rw [kmpsParams_lPow_eq]; exact hmat',
    hreach1.trans hrEnd, hB1.with_head_mode hmodeB⟩

end Cslib.Complexity.CatalyticStep
