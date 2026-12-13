/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach

/-!
# Macro-step reachability for the KMPS reversible Euler-tour phase (`modes 5..13`)

Establishes compositional `KMPSReaches` theorems for the global reversible Euler tour and its four
bounded-loop drivers (`kmpsStepTour`, `kmpsStepTourLoops`, modes `5..13`):

- Single reversible Euler-tour step (`modes 5..8`) unifying upward/downward child scans and
  parent-and-sibling transitions.
- Fixed-length walk (`reaches_tourWalkN`, mode `9`).
- Tree-size test (`reaches_sizeTest`, mode `10`).
- Pre-order discovery-rank finder (`reaches_findRank`, modes `11..12`).
- Bounded backward unwind (`reaches_unwindBounded`, mode `13`).

Also provides the shared forest-cell helpers (`tourCell_info`, `flipBitList_active_slice`,
`tourState_eta`) reused by `KMPSQuery.lean`.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_tourWalkN`: exact `goal - steps`-step tour walk.
* `Cslib.Complexity.CatalyticStep.reaches_sizeTest`: bounded tree-size test restoring `cat` on
  small trees.
* `Cslib.Complexity.CatalyticStep.reaches_findRank`: discovery-rank locator (`modes 11..12`).
* `Cslib.Complexity.CatalyticStep.reaches_unwindBounded`: exact tracking of `boundedRankAux`.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Shared forest-cell, tour-state eta, and aligned-step helpers -/

/-- Reconstruct a `LocalCatForest` tour state `x` from its encoded `node`, `catSlice`, and `dir`. -/
theorem tourState_eta {W c : ℕ} {x : LocalCatForest.Vertex W c × Bool} {n : ℕ}
    (hn : n ≤ W) (hnd : n = valOf (LocalCatForest.tourCode x))
    {cat : List Bool} {off : ℕ} (hslice : catSlice cat off c = LocalCatForest.tourTape x)
    {d : Bool} (hd : d = x.2) :
    ((nodeOf W n hn, catSlice cat off c), d) = x := by
  rcases x with ⟨⟨c0, τ0⟩, d0⟩
  simp only [LocalCatForest.tourCode_mk, LocalCatForest.tourTape_mk] at hnd hslice
  refine Prod.ext (Prod.ext ?_ hslice) hd
  have h1 : nodeOf W n hn = nodeOf W (valOf c0) (valOf_le c0) := by congr 1
  exact h1.trans (nodeOf_valOf c0)

private theorem hp_wCard {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {dM : ℕ} {pM : Polynomial ℕ} {w : List Bool} {st : KMPSState}
    (hp : st.params = kmpsParams M eS dM pM w) :
    st.params.wCard = ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c :=
  (congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w)

private theorem catSlice_flipBitList_inside {cat : List Bool} {off c : ℕ} {j : Fin c}
    (hbound : off + c ≤ cat.length) :
    catSlice (flipBitList cat (off + j.val)) off c =
      flipBitAt (catSlice cat off c) (some j) := by
  funext i
  simp only [catSlice, getD_flipBitList (show off + j.val < cat.length by omega)]
  by_cases hi : i = j
  · subst hi
    simp only [↓reduceIte, flipBitAt_apply_eq]
    rfl
  · have hne : off + i.val ≠ off + j.val := fun h => hi (Fin.ext (by omega))
    simp only [hne, ↓reduceIte, flipBitAt_apply_ne _ hi]
    rfl

private theorem ptmForest_catCell_onCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (σ : Fin c → Bool) :
    ((ptmForest M eS w s c).catCell v).isSome =
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) ∧
    (((ptmForest M eS w s c).catCell v).map σ =
      if h : decide (wState (Fintype.card State) v.val ≠ 0 ∧
          1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
          wCatPos (Fintype.card State) w.length c v.val ≤ c) = true then
        some (σ ⟨wCatPos (Fintype.card State) w.length c v.val - 1, by
          simp only [decide_eq_true_eq] at h
          omega⟩)
      else none) := by
  dsimp only [ptmForest, ptmCatCell]
  by_cases hst : wState (Fintype.card State) v.val = 0
  · simp [hst]
  · by_cases hrg : 1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c
    · simp [hst, hrg]
    · simp [hst, hrg]

private theorem simCat_eq_catCell_map {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      (F.catCell v).map (catSlice cat actOff c) := by
  intro F cp onCell tc
  rw [(ptmForest_catCell_onCell M eS w s c v (catSlice cat actOff c)).2]
  dsimp only [tc, onCell, cp]
  by_cases hon : decide (wState (Fintype.card State) v.val ≠ 0 ∧
      1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
      wCatPos (Fintype.card State) w.length c v.val ≤ c) = true
  · have hcp' : 1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c := by
      simp only [decide_eq_true_eq] at hon
      exact hon.2
    simp only [hon, ↓reduceDIte, ↓reduceIte]
    rw [catalyticTape_at_nat (show actOff + (wCatPos (Fintype.card State) w.length c v.val - 1) <
      cat.length by omega)]
    rfl
  · simp only [hon, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

theorem flipBitList_active_slice {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) (fl : Bool)
    (hfl_on : fl = true →
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) = true) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    let cat' := if fl then flipBitList cat tc else cat
    catSlice cat' actOff c =
      (if fl then flipBitAt (catSlice cat actOff c) (F.catCell v) else catSlice cat actOff c) ∧
    (∀ j < cTot, (j < actOff ∨ actOff + c ≤ j) → cat'.getD j false = cat.getD j false) := by
  intro F cp onCell tc cat'
  cases hfl : fl
  · exact ⟨by simp [cat', hfl], fun _ _ _ => by simp [cat', hfl]⟩
  · have hon := hfl_on hfl
    have hcp' : 1 ≤ cp ∧ cp ≤ c := by
      simp only [decide_eq_true_eq] at hon
      exact hon.2
    have hcc_eq : F.catCell v = some ⟨cp - 1, by omega⟩ := by
      dsimp only [F, ptmForest, ptmCatCell]
      simp only [decide_eq_true_eq] at hon
      simp [hon.1, hcp', cp]
    have htc_eq : tc = actOff + (cp - 1) := by
      dsimp only [tc, onCell, cp]
      simp only [hon, ↓reduceIte]
    refine ⟨?_, fun j hj hout => ?_⟩
    · simp only [cat', hfl, ↓reduceIte, htc_eq, hcc_eq]
      exact catSlice_flipBitList_inside (j := ⟨cp - 1, by omega⟩) (by omega)
    · have htc_lt : tc < cat.length := by
        rw [htc_eq]
        omega
      simp only [cat', hfl, ↓reduceIte, getD_flipBitList htc_lt]
      have hne : j ≠ tc := by
        rw [htc_eq]
        omega
      simp [hne]

private theorem tourCell_bounds {cardS n c actOff cNeed cTot B wVal fallback : ℕ}
    (hn2B : n + 2 ≤ B) (hoff : actOff + c ≤ cNeed) (hcNeedB : cNeed ≤ B) (hcTot : cNeed ≤ cTot)
    (hfbB : fallback ≤ B) (hfbC : fallback ≤ cTot) :
    let ip := wInPos cardS n wVal
    let cp := wCatPos cardS n c wVal
    let onCell := decide (wState cardS wVal ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else fallback
    ip < n + 2 ∧ ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot := by
  intro ip cp onCell tc
  have hip : ip < n + 2 := Nat.mod_lt _ (by omega)
  refine ⟨hip, by omega, ?_, ?_⟩
  · dsimp only [tc]
    split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h
      omega
    · exact hfbB
  · dsimp only [tc]
    split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h
      omega
    · exact hfbC

/-- Whether vertex code `wVal` has its catalytic head on a live catalytic cell. -/
abbrev tourOnCell (cardState n c wVal : ℕ) : Bool :=
  decide (wState cardState wVal ≠ 0 ∧ 1 ≤ wCatPos cardState n c wVal ∧
    wCatPos cardState n c wVal ≤ c)

/-- Catalytic target cell for vertex code `wVal`, falling back to `fallback` off-tape. -/
abbrev tourCellAddr (cardState n c actOff fallback wVal : ℕ) : ℕ :=
  if tourOnCell cardState n c wVal then actOff + (wCatPos cardState n c wVal - 1) else fallback

/-- Bundled forest-cell target bounds and simulated catalytic symbol equation for a vertex
`wCode : Fin W` under `st.params = kmpsParams M eS dM pM w`. -/
theorem tourCell_info {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (htgtCat : st.head.tgtCat ≤ cTot)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c)) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
    let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
    ip < w.length + 2 ∧ ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot ∧
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      ((ptmForest M eS w p.s p.c).catCell wCode).map (catSlice cat st.comp.actOff p.c) := by
  intro p B ip cp onCell tc
  obtain ⟨hn2B, _, _, hcNeed_B, _⟩ := kmpsParams_bounds M eS dM pM w
  have hpn : p.n = w.length := kmpsParams_n_eq M eS dM pM w
  have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length :=
    congrArg KMPSParams.c hp ▸ hoff
  obtain ⟨hip, hipB, htcB, htcC⟩ :=
    tourCell_bounds (cardS := Fintype.card State) (n := w.length) (c := p.c)
      (actOff := st.comp.actOff) (cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length)
      (cTot := cTot) (B := B) (wVal := wCode.val) (fallback := st.head.tgtCat)
      hn2B hoff' hcNeed_B hcTot hB.head_le.2.2.2.2 htgtCat
  have hsim := simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
    st.head.tgtCat
  dsimp only [ip, cp, onCell, tc, p]
  simp only [kmpsParams_n_eq]
  exact ⟨hip, hipB, htcB, htcC, hsim⟩

private theorem kmpsStep_aligned_tour {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 5 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 13)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepTour M eS x := by
  unfold kmpsStep
  have h0 : ¬ x.state.head.mode = 0 := by omega
  have h4 : ¬ x.state.head.mode ≤ 4 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h2, ↓reduceIte]

private theorem kmpsStep_aligned_tourLoops {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 9 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 13)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepTourLoops x := by
  rw [kmpsStep_aligned_tour M eS dM pM x (by omega) h2 hi hc]
  unfold kmpsStepTour
  have h5 : ¬ x.state.head.mode = 5 := by omega
  have h6 : ¬ x.state.head.mode = 6 := by omega
  have h7 : ¬ x.state.head.mode = 7 := by omega
  have h8 : ¬ x.state.head.mode = 8 := by omega
  simp only [h5, h6, h7, h8, ↓reduceIte]

private theorem reaches_align_tour {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 5 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTour M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ htgtIn) (if fl then flipBitList cat st.head.tgtCat else cat)) :=
  reaches_align_step M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_tour M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem reaches_align_tour_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 5 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTour M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_tour M eS dM pM h1 h2 hB hcat htgtCat hstep hin' hcat'

private theorem reaches_align_tourLoops {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 9 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTourLoops
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_tourLoops M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_tourLoops {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 9 ≤ st.head.mode) (h2 : st.head.mode ≤ 13)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepTourLoops
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip M eS dM pM
    ((kmpsStep_aligned_tourLoops M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

private theorem ptmStepFlat_forest_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool)
    (v : Fin (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c))
    (hip : wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val < w.length + 2)
    (sym : Option Bool) :
    match (ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).step v sym with
    | none =>
      ((ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
          (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val, hip⟩)
          sym).ok &&
        decide ((ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
          (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val, hip⟩)
          sym).nextNode ≤ (kmpsParams M eS dM pM w).wCard)) = false
    | some (nx, fl) =>
      ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
          (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val, hip⟩) sym =
        ⟨true, valOf nx, fl⟩ ∧
      (ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
          (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val, hip⟩)
          sym).nextNode ≤ (kmpsParams M eS dM pM w).wCard := by
  have hpn : (kmpsParams M eS dM pM w).n = w.length := kmpsParams_n_eq M eS dM pM w
  have hinEq : inputSymAt w
      ⟨wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n v.val, hip⟩ =
      Turing.inputAt w (wInPos (Fintype.card State) w.length v.val) := by
    rw [inputSymAt_eq_inputSymbolAt]
    simp only [hpn]
    rfl
  rw [hinEq]
  have hpp : (kmpsParams M eS dM pM w).pow3 = pow3Window (kmpsParams M eS dM pM w).s :=
    kmpsParams_pow3_eq M eS dM pM w
  have hpw : (kmpsParams M eS dM pM w).wCard =
      ptmWCard k (Fintype.card State) w.length
        (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c :=
    kmpsParams_wCard_eq M eS dM pM w
  rw [hpn, hpp, hpw]
  unfold ptmForest ptmStepFlat
  dsimp only
  cases hs : ptmStepCode M eS w.length (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
      (pow3Window (kmpsParams M eS dM pM w).s) true false v.val
      (Turing.inputAt w (wInPos (Fintype.card State) w.length v.val)) sym with
  | none => rfl
  | some q =>
    rcases q with ⟨_ | nx, fl⟩
    · simp [valOf]
    · by_cases hlt : nx < ptmWCard k (Fintype.card State) w.length
          (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
      · have hle : nx + 1 ≤ ptmWCard k (Fintype.card State) w.length
            (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c := by omega
        simp [hlt, valOf, hle]
      · have hgt : ¬ nx + 1 ≤ ptmWCard k (Fintype.card State) w.length
            (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c := by omega
        simp [hlt, hgt]

/-! ### Unified child-scan loop (`modes 7..8`) and single Euler-tour step (`modes 5..8`) -/

/-- Pure combinatorial bridge between the flattened step test in `kmpsStepTour` (`mode 8`) and
`ptmForest.isChild`. -/
private theorem isChild_eq_ptmStepFlat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) (σ : Fin (kmpsParams M eS dM pM w).c → Bool)
    {node : ℕ} (hnode : node ≤ ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c)
    (curIdx : Fin (2 * ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c))
    (hip : wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n (curIdx.val / 2) <
      w.length + 2) :
    let p := kmpsParams M eS dM pM w
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let wCode : Fin W := ⟨curIdx.val / 2, Nat.div_lt_of_lt_mul curIdx.isLt⟩
    let fl := decide (curIdx.val % 2 = 1)
    let onCell := tourOnCell (Fintype.card State) p.n p.c wCode.val
    let r := ptmStepFlat M eS p.n p.s p.c p.pow3 true false wCode.val
      (inputSymAt w ⟨wInPos (Fintype.card State) p.n wCode.val, hip⟩)
      (((F.catCell wCode).map σ).map fun b => b ^^ fl)
    (!(fl && !onCell) && r.ok && decide (r.nextNode = node) && decide (r.flip = fl)) =
      F.isChild (nodeOf W node hnode, σ) curIdx := by
  intro p W F wCode fl onCell r
  have hcc : (F.catCell wCode).isSome = onCell := by
    dsimp only [onCell, tourOnCell, p]
    rw [kmpsParams_n_eq]
    exact (ptmForest_catCell_onCell M eS w p.s p.c wCode σ).1
  have hresSpec := ptmStepFlat_forest_spec M eS dM pM w wCode hip
    (((F.catCell wCode).map σ).map fun b => b ^^ fl)
  have hwEq : (⟨curIdx.val / 2, Nat.div_lt_of_lt_mul curIdx.isLt⟩ : Fin W) =
      wCode := Fin.ext rfl
  dsimp only [LocalCatForest.isChild]
  rw [hwEq, hcc]
  by_cases hbad : (fl && !onCell) = true
  · simp [hbad, fl]
  · simp only [Bool.not_eq_true] at hbad
    have hmod : decide (curIdx.val % 2 = 1) = fl := rfl
    rw [hmod]
    simp only [hbad, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    change (r.ok && decide (r.nextNode = node) && decide (r.flip = fl)) = _
    cases hst : F.step wCode (((F.catCell wCode).map σ).map fun b => b ^^ fl) with
    | none =>
      rw [hst] at hresSpec
      change (r.ok && decide (r.nextNode ≤ p.wCard)) = false at hresSpec
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hresSpec
      rcases hresSpec with hf | hgt
      · simp [hf]
      · have hne : r.nextNode ≠ node := by
          rw [kmpsParams_wCard_eq] at hgt
          omega
        simp [hne]
    | some q =>
      rcases q with ⟨nx, fl'⟩
      rw [hst] at hresSpec
      change r = ⟨true, valOf nx, fl'⟩ ∧ _ at hresSpec
      rw [hresSpec.1]
      have hnode_eq : (valOf nx = node) ↔ (nx = nodeOf W node hnode) :=
        ⟨fun heq => by rw [← nodeOf_valOf nx]; simp only [heq]; rfl,
          fun heq => heq ▸ valOf_nodeOf hnode⟩
      simp [hnode_eq]

private theorem reaches_tourScan_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 7) (hnode : st.tour.node ≤ st.params.wCard)
    (hactive : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
      (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true)
    (hidx_le : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c)
    let curN := if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1
    let curIdx : Fin (2 * W) := ⟨curN, by
      dsimp only [curN]
      have hpw : st.params.wCard = W :=
        (congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w)
      rw [hpw] at hactive hidx_le
      cases hsu : st.tour.scanUp <;> simp only [hsu, ↓reduceIte, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_false,
        Bool.false_or, decide_eq_true_eq] at hactive ⊢ <;> omega⟩
    let wVal := curN / 2
    let ip := wInPos (Fintype.card State) p.n wVal
    let tc := tourCellAddr (Fintype.card State) p.n p.c st.comp.actOff st.head.tgtCat wVal
    ∃ (hip : ip < w.length + 2), tc ≤ cTot ∧ tc ≤ B ∧
      if F.isChild v curIdx then
        let fl := decide (curN % 2 = 1)
        let cat' := if fl then flipBitList cat tc else cat
        let stOut : KMPSState :=
          { st with
            head := { st.head with
              mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with node := wVal + 1, dir := st.tour.scanUp } }
        cat'.length = cTot ∧
        catSlice cat' st.comp.actOff p.c = (F.childVertex v curIdx).2 ∧
        (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
          cat'.getD j false = cat.getD j false) ∧
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stOut hip cat') ∧
        stOut.Bounded B
      else
        let stOut : KMPSState :=
          { st with
            head := { st.head with
              mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with
              scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stOut hip cat) ∧
        stOut.Bounded B := by
  intro p B W F v curN curIdx wVal ip tc
  obtain ⟨_, h2WB', _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := kmpsParams_wCard_eq M eS dM pM w
  have h2WB : 2 * W ≤ B := hpW ▸ h2WB'
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨htnB, htsiB, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  let wCode : Fin W := ⟨wVal, by have := curIdx.isLt; dsimp only [wVal, curIdx] at *; omega⟩
  let fl := decide (curN % 2 = 1)
  let onCell := tourOnCell (Fintype.card State) p.n p.c wVal
  obtain ⟨hip, hipB, htcB', htcC, hsimCat⟩ :=
    tourCell_info M eS dM pM hcTot st cat hlenCat hp hoff hB htgtCat wCode
  let st8a : KMPSState :=
    { st with head := { st.head with
      mode := 8, inPos := st.head.tgtIn, tgtIn := ip, catPos := st.head.tgtCat, tgtCat := tc } }
  have hB8a : st8a.Bounded B :=
    hB.with_head ((by decide : 8 ≤ 64).trans h64) htiB hipB htcB htcB'
  have hr7 := reaches_align_tour_noflip M eS dM pM (w := w) (st := st) (st' := st8a)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      unfold kmpsStepTour
      simp only [hmode, hactive, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte,
        congrArg KMPSParams.n hp, congrArg KMPSParams.c hp]
      simp [st8a, curN, wVal, ip, tc, tourCellAddr, tourOnCell, p])
    rfl rfl
  have hnw : st.tour.node ≤ W :=
    le_of_le_of_eq hnode ((congrArg KMPSParams.wCard hp).trans hpW)
  have hhitEq :=
    isChild_eq_ptmStepFlat M eS dM pM w (catSlice cat st.comp.actOff p.c) hnw curIdx hip
  let stHit : KMPSState :=
    { st with
      head := { st.head with
        mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
      tour := { st.tour with node := wVal + 1, dir := st.tour.scanUp } }
  let stMiss : KMPSState :=
    { st with
      head := { st.head with mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
      tour := { st.tour with
        scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
  have hstep8 : kmpsStepTour M eS
      ⟨{ st8a with
          head := { st8a.head with inPos := st8a.head.tgtIn, catPos := st8a.head.tgtCat } },
        inputSymAt w ⟨st8a.head.tgtIn, hip⟩, catalyticTape cat (st8a.head.tgtCat : ℤ)⟩ =
      if F.isChild v curIdx then .cont stHit .stay fl .stay
      else .cont stMiss .stay false .stay := by
    unfold kmpsStepTour
    simp only [st8a, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, show ¬(8 = 7) by decide,
      ↓reduceIte, congrArg KMPSParams.n hp, congrArg KMPSParams.s hp,
      congrArg KMPSParams.c hp, congrArg KMPSParams.pow3 hp]
    dsimp only [curN, wCode, fl, ip, onCell, tc, tourCellAddr, tourOnCell, p, F, v]
      at hsimCat hhitEq ⊢
    rw [hsimCat, hhitEq]
  refine ⟨hip, htcC, htcB', ?_⟩
  by_cases hchild : F.isChild v curIdx = true
  · simp only [hchild, ↓reduceIte]
    have hr8 := reaches_align_tour M eS dM pM (w := w) (st := st8a) (st' := stHit)
      (hin := htgtIn) (htgtIn := hip) (cat := cat) (fl := fl)
      (by dsimp only [st8a]; omega) (by dsimp only [st8a]; omega) hB8a htgtCat htcC
      (by simpa only [hchild, ↓reduceIte] using hstep8) rfl rfl
    have hfl_on : fl = true →
        decide (wState (Fintype.card State) wCode.val ≠ 0 ∧
          1 ≤ wCatPos (Fintype.card State) w.length p.c wCode.val ∧
          wCatPos (Fintype.card State) w.length p.c wCode.val ≤ p.c) = true := fun hfl => by
      have hcc := (ptmForest_catCell_onCell M eS w p.s p.c wCode v.2).1
      dsimp only [LocalCatForest.isChild] at hchild
      rw [show (⟨curIdx.val / 2, by have := curIdx.isLt; omega⟩ : Fin W) = wCode from Fin.ext rfl,
        hcc, show decide (curIdx.val % 2 = 1) = fl from rfl, hfl] at hchild
      simp at hchild ⊢
      omega
    obtain ⟨hslice, hout⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
      hlenCat ((congrArg KMPSParams.c hp ▸ hoff).trans hcTot) wCode st.head.tgtCat fl hfl_on
    have htc_eq : tc = (if decide (wState (Fintype.card State) wCode.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length p.c wCode.val ∧
        wCatPos (Fintype.card State) w.length p.c wCode.val ≤ p.c) then
        st.comp.actOff + (wCatPos (Fintype.card State) w.length p.c wCode.val - 1)
        else st.head.tgtCat) := by
      dsimp only [tc, tourCellAddr, tourOnCell, wCode, p]
      rw [kmpsParams_n_eq]
    have hBOut : stHit.Bounded B :=
      (hB.with_head htrB hipB hipB htcB' htcB').with_tour
        (by have hlt : wVal < W := wCode.isLt; omega) htsiB htrB htsB htc2B htgB htlrB
    exact ⟨by rw [length_ite_flipBitList, hlenCat], htc_eq ▸ hslice, htc_eq ▸ hout, hr7.trans hr8,
      hBOut⟩
  · simp only [hchild, Bool.false_eq_true, ↓reduceIte]
    have hr8 := reaches_align_tour_noflip M eS dM pM (w := w) (st := st8a) (st' := stMiss)
      (hin := htgtIn) (htgtIn := hip) (cat := cat)
      (by dsimp only [st8a]; omega) (by dsimp only [st8a]; omega) hB8a htgtCat htcC
      (by simpa only [hchild, Bool.false_eq_true, ↓reduceIte] using hstep8) rfl rfl
    have hscanB : (if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1) ≤ B := by
      rw [hp, hpW] at hactive hidx_le
      cases hsu : st.tour.scanUp <;> simp only [hsu, ↓reduceIte, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_false,
        Bool.false_or, decide_eq_true_eq] at hactive ⊢ <;> omega
    have hBOut : stMiss.Bounded B :=
      (hB.with_head ((by decide : 7 ≤ 64).trans h64) hipB hipB htcB' htcB').with_tour
        htnB hscanB htrB htsB htc2B htgB htlrB
    exact ⟨hr7.trans hr8, hBOut⟩

private def scanResult {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    (scanUp : Bool) (scanIdx : ℕ) : LocalCatForest.Vertex W c × Bool :=
  if scanUp then
    match F.firstChildFrom v scanIdx with
    | some ch => (F.childVertex v ch, true)
    | none => (v, false)
  else
    match F.lastChildBelow v scanIdx with
    | some ch => (F.childVertex v ch, false)
    | none => (v, true)

private theorem scanResult_done {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ}
    (hdone : (if scanUp then 2 * W - scanIdx else scanIdx) = 0) :
    scanResult F v scanUp scanIdx = (v, !scanUp) := by
  cases scanUp
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdone
    subst hdone
    have hlc : F.lastChildBelow v 0 = none := by
      rw [LocalCatForest.lastChildBelow_eq_none_iff]
      intro j hj
      omega
    simp [scanResult, hlc]
  · simp only [↓reduceIte] at hdone
    have hfc : F.firstChildFrom v scanIdx = none := by
      rw [LocalCatForest.firstChildFrom_eq_none_iff]
      intro j hj
      have hjlt : j.val < 2 * W := j.isLt
      omega
    simp [scanResult, hfc]

private theorem scanResult_hit {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ} {hcur : (if scanUp then scanIdx else scanIdx - 1) < 2 * W}
    (hpos : scanUp = false → 0 < scanIdx)
    (hch : F.isChild v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩ = true) :
    scanResult F v scanUp scanIdx =
      (F.childVertex v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩, scanUp) := by
  cases scanUp
  · have hp := hpos rfl
    have hlc : F.lastChildBelow v scanIdx = some ⟨scanIdx - 1, hcur⟩ := by
      rw [LocalCatForest.lastChildBelow_eq_some_iff]
      exact ⟨by dsimp only; omega, hch, fun j hj1 hj2 => by dsimp only at hj1; omega⟩
    simp [scanResult, hlc]
  · have hfc : F.firstChildFrom v scanIdx = some ⟨scanIdx, hcur⟩ := by
      rw [LocalCatForest.firstChildFrom_eq_some_iff]
      exact ⟨le_rfl, hch, fun j hj1 hj2 => by dsimp only at hj2; omega⟩
    simp [scanResult, hfc]

private theorem scanResult_miss {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ} {hcur : (if scanUp then scanIdx else scanIdx - 1) < 2 * W}
    (hpos : scanUp = false → 0 < scanIdx)
    (hch : ¬ F.isChild v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩ = true) :
    scanResult F v scanUp scanIdx =
      scanResult F v scanUp (if scanUp then scanIdx + 1 else scanIdx - 1) := by
  cases scanUp
  · have hp := hpos rfl
    have hstep : F.lastChildBelow v scanIdx = F.lastChildBelow v (scanIdx - 1) := by
      cases h1 : F.lastChildBelow v (scanIdx - 1) with
      | none =>
        rw [LocalCatForest.lastChildBelow_eq_none_iff] at h1 ⊢
        intro j hj
        by_cases heq : j.val = scanIdx - 1
        · have hjEq : j = ⟨scanIdx - 1, hcur⟩ := Fin.ext heq
          rw [hjEq]
          exact Bool.eq_false_iff.mpr hch
        · exact h1 j (by omega)
      | some ch =>
        rw [LocalCatForest.lastChildBelow_eq_some_iff] at h1 ⊢
        refine ⟨by omega, h1.2.1, fun j hj1 hj2 => ?_⟩
        by_cases heq : j.val = scanIdx - 1
        · have hjEq : j = ⟨scanIdx - 1, hcur⟩ := Fin.ext heq
          rw [hjEq]
          exact Bool.eq_false_iff.mpr hch
        · exact h1.2.2 j hj1 (by omega)
    simp [scanResult, hstep]
  · have hstep : F.firstChildFrom v scanIdx = F.firstChildFrom v (scanIdx + 1) := by
      cases h1 : F.firstChildFrom v (scanIdx + 1) with
      | none =>
        rw [LocalCatForest.firstChildFrom_eq_none_iff] at h1 ⊢
        intro j hj
        by_cases heq : j.val = scanIdx
        · have hjEq : j = ⟨scanIdx, hcur⟩ := Fin.ext heq
          rw [hjEq]
          exact Bool.eq_false_iff.mpr hch
        · exact h1 j (by omega)
      | some ch =>
        rw [LocalCatForest.firstChildFrom_eq_some_iff] at h1 ⊢
        refine ⟨by omega, h1.2.1, fun j hj1 hj2 => ?_⟩
        by_cases heq : j.val = scanIdx
        · have hjEq : j = ⟨scanIdx, hcur⟩ := Fin.ext heq
          rw [hjEq]
          exact Bool.eq_false_iff.mpr hch
        · exact h1.2.2 j (by omega) hj2
    simp [scanResult, hstep]

/-- Unified upward/downward child-scan loop (`modes 7..8`), computing `scanResult`. -/
private theorem reaches_tourScan {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 7)
    (hnode : st.tour.node ≤ st.params.wCard) (hidx : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (le_of_le_of_eq hnode (hp_wCard hp)),
        catSlice cat st.comp.actOff p.c)
    let res := scanResult F v st.tour.scanUp st.tour.scanIdx
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape res ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode res), dir := res.2, scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  generalize hrem : (if st.tour.scanUp then 2 * W - st.tour.scanIdx else st.tour.scanIdx) = rem
  induction rem generalizing st hin htgtIn hcat htgtCat with
  | zero =>
    have hpw : st.params.wCard = W := hp_wCard hp
    have hdone : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = false := by
      rw [hpw]
      cases hsu : st.tour.scanUp <;> simp_all
      omega
    have hnw : st.tour.node ≤ W := hpw ▸ hnode
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node hnw, catSlice cat st.comp.actOff p.c)
    have hres := scanResult_done F v hrem
    let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with dir := !st.tour.scanUp } }
    have hr := reaches_align_tour_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by unfold kmpsStepTour; simp only [hmode, hdone, ↓reduceIte]; rfl) rfl rfl
    have hstEq : stOut = { st with
        head := { st.head with
          mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := valOf (LocalCatForest.tourCode (scanResult F v st.tour.scanUp st.tour.scanIdx)),
          dir := (scanResult F v st.tour.scanUp st.tour.scanIdx).2,
          scanIdx := st.tour.scanIdx } } := by
      simp [stOut, hres, v, valOf_nodeOf hnw]
    dsimp only [v] at hstEq
    have hBOut : stOut.Bounded B := hB.with_head_align.with_head_mode hB.tour_le.2.2.1
    exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, htgtIn, hlenCat, htgtCat,
      by simp [hres, v], fun _ _ _ => rfl, by simpa only [← hstEq] using hr,
      by simpa only [← hstEq] using hBOut⟩
  | succ r ih =>
    have hpw : st.params.wCard = W := hp_wCard hp
    have hact : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true := by
      rw [hpw]
      cases hsu : st.tour.scanUp <;> simp_all
      omega
    have hcurLt : (if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1) < 2 * W := by
      rw [hpw] at hidx
      cases hsu : st.tour.scanUp <;> simp only [hsu, ↓reduceIte, Bool.false_eq_true] at hrem ⊢ <;>
        omega
    have hpos : st.tour.scanUp = false → 0 < st.tour.scanIdx := fun hsu => by
      simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hrem
      omega
    obtain ⟨hip, htcC, _, hstep⟩ := reaches_tourScan_step M eS dM pM hcTot st cat hlenCat
      hp hmode hnode hact hidx hoff hB hin htgtIn hcat htgtCat
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (hpw ▸ hnode), catSlice cat st.comp.actOff p.c)
    let curIdx : Fin (2 * W) := ⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1,
      hcurLt⟩
    by_cases hch : F.isChild v curIdx = true
    · rw [ite_eq_left hch] at hstep
      have hres := scanResult_hit F v hpos hch
      dsimp only [v, curIdx] at hres
      obtain ⟨hlen', hslice', hout', hreach', hB'⟩ := hstep
      refine ⟨_, _, _, st.tour.scanIdx, hip, hlen', htcC, ?_, hout', ?_, ?_⟩
      · simpa only [hres, LocalCatForest.tourTape_mk] using hslice'
      · simpa only [hres, LocalCatForest.tourCode_mk, LocalCatForest.childVertex, valOf] using
          hreach'
      · simpa only [hres, LocalCatForest.tourCode_mk, LocalCatForest.childVertex, valOf] using hB'
    · rw [ite_eq_right hch] at hstep
      have hres := scanResult_miss F v hpos hch
      dsimp only [v] at hres
      obtain ⟨hreach1, hB1⟩ := hstep
      let curN := if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1
      let ip1 := wInPos (Fintype.card State) p.n (curN / 2)
      let tc1 := tourCellAddr (Fintype.card State) p.n p.c st.comp.actOff st.head.tgtCat (curN / 2)
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 7, inPos := ip1, tgtIn := ip1, catPos := tc1, tgtCat := tc1 },
          tour := { st.tour with
            scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
      have hidxNext : stNext.tour.scanIdx ≤ 2 * stNext.params.wCard := by
        rw [show stNext.params.wCard = W from hpw]
        rw [hpw] at hidx
        cases hsu : st.tour.scanUp <;> simp_all [stNext] <;> omega
      have hremNext : (if stNext.tour.scanUp then 2 * W - stNext.tour.scanIdx
          else stNext.tour.scanIdx) = r := by
        cases hsu : st.tour.scanUp <;> simp_all [stNext]
        omega
      obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach2, hB2⟩ :=
        ih stNext hp rfl hnode hidxNext hoff hB1 hip hip htcC htcC hremNext
      exact ⟨cat', inP', catP', scanI', hin', hlen', hcatP', by simpa only [hres, stNext] using
        hslice', hout', by simpa only [hres, stNext] using hreach1.trans hreach2,
        by simpa only [hres, stNext] using hB2⟩

/-- Shared direction-flip exit packager for `reaches_tourStep_parent` when the current vertex has no
parent (either the virtual super-root or a halted/out-of-window vertex). -/
private theorem tourStep_parent_flipExit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot inP' catP' : ℕ}
    {st : KMPSState} {cat : List Bool} (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hnode : st.tour.node ≤ st.params.wCard)
    {hin : st.head.inPos < w.length + 2} (hin' : inP' < w.length + 2) (hcatP' : catP' ≤ cTot)
    (hx' :
      let p := kmpsParams M eS dM pM w
      let W := ptmWCard k (Fintype.card State) w.length p.s p.c
      let F := ptmForest M eS w p.s p.c
      let x : LocalCatForest.Vertex W p.c × Bool :=
        ((nodeOf W st.tour.node (le_of_le_of_eq hnode
            ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
          catSlice cat st.comp.actOff p.c), st.tour.dir)
      (if st.tour.fwd then F.tourNext x else F.tourPrev x) = (x.1, !st.tour.dir))
    (hreach : KMPSReaches M eS dM pM w (kmpsRegBound k (Fintype.card State) dM pM w.length) cTot
      (kmpsCfg w st hin cat)
      (kmpsCfg w { st with
        head := { st.head with
          mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := { st.tour with dir := !st.tour.dir } } hin' cat))
    (hBOut : ({ st with
        head := { st.head with
          mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := { st.tour with dir := !st.tour.dir } } : KMPSState).Bounded
      (kmpsRegBound k (Fintype.card State) dM pM w.length)) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x x'
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode (hp_wCard hp)
  have hxEq : x' = (x.1, !st.tour.dir) := hx'
  have hstEq : ({ st with
      head := { st.head with
        mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with dir := !st.tour.dir } } : KMPSState) = { st with
      head := { st.head with
        mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with
        node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
        scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx } } := by
    simp [hxEq, x, valOf_nodeOf hnw]
  exact ⟨cat, inP', catP', st.tour.scanIdx, st.tour.scanUp, hin', hlenCat, hcatP',
    by simp [hxEq, x], fun _ _ _ => rfl, by simpa only [kmpsCfg, hstEq] using hreach,
    hstEq ▸ hBOut⟩

/-- Unfold `kmpsStepTour` at aligned `mode = 6` in terms of `ptmStepFlat` on the simulated catalytic
cell. -/
private theorem kmpsStepTour_mode6_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool}
    (st : KMPSState) (cat : List Bool) (hp : st.params = kmpsParams M eS dM pM w)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c))
    (hwVal : wCode.val = st.tour.node - 1)
    (hip : wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n wCode.val < w.length + 2)
    (hsimCat :
      let p := kmpsParams M eS dM pM w
      let tc := tourCellAddr (Fintype.card State) p.n p.c st.comp.actOff st.head.tgtCat wCode.val
      (if tourOnCell (Fintype.card State) p.n p.c wCode.val then
        catalyticTape cat (tc : ℤ) else none) =
      ((ptmForest M eS w p.s p.c).catCell wCode).map (catSlice cat st.comp.actOff p.c)) :
    let p := kmpsParams M eS dM pM w
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let tc := tourCellAddr (Fintype.card State) p.n p.c st.comp.actOff st.head.tgtCat wCode.val
    let r0 := ptmStepFlat M eS p.n p.s p.c p.pow3 true false wCode.val (inputSymAt w ⟨ip, hip⟩)
      (((ptmForest M eS w p.s p.c).catCell wCode).map (catSlice cat st.comp.actOff p.c))
    kmpsStepTour M eS
        ⟨{ st with
          head := { st.head with
            mode := 6, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc } },
          inputSymAt w ⟨ip, hip⟩, catalyticTape cat (tc : ℤ)⟩ =
      if r0.ok && decide (r0.nextNode ≤ p.wCard) then
        let idx := 2 * wCode.val + r0.flip.toNat
        .cont { st with
          head := { st.head with mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
          tour := { st.tour with
            node := r0.nextNode, scanUp := st.tour.fwd,
            scanIdx := if st.tour.fwd then idx + 1 else idx } } .stay r0.flip .stay
      else
        .cont { st with
          head := { st.head with
            mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
          tour := { st.tour with dir := !st.tour.dir } } .stay false .stay := by
  intro p ip tc r0
  unfold kmpsStepTour
  simp only [show ¬(6 = 5) by decide, ↓reduceIte, congrArg KMPSParams.n hp,
    congrArg KMPSParams.s hp, congrArg KMPSParams.c hp, congrArg KMPSParams.pow3 hp,
    congrArg KMPSParams.wCard hp, ← hwVal]
  dsimp only [ip, tc, tourCellAddr, tourOnCell, r0, p] at hsimCat ⊢
  rw [hsimCat]

private theorem reaches_tourStep_parent {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 5) (hdiff : st.tour.dir = !st.tour.fwd)
    (hnode : st.tour.node ≤ st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x x'
  obtain ⟨_, h2WB', _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := kmpsParams_wCard_eq M eS dM pM w
  have h2WB : 2 * W ≤ B := hpW ▸ h2WB'
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨_, _, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode ((congrArg KMPSParams.wCard hp).trans hpW)
  have hbranch : (st.tour.fwd && st.tour.dir) = false ∧ (!st.tour.fwd && !st.tour.dir) = false := by
    cases h : st.tour.fwd <;> simp [hdiff, h]
  by_cases hn0 : st.tour.node = 0
  · refine tourStep_parent_flipExit M eS dM pM hlenCat hp hnode htgtIn htgtCat ?_
      (reaches_align_tour_noflip M eS dM pM (w := w) (st := st) (hin := hin) (htgtIn := htgtIn)
        (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by unfold kmpsStepTour; simp [hmode, hbranch.1, hbranch.2, hn0]) rfl rfl)
      (hB.with_head_align.with_head_mode htrB)
    have hx0 : x = ((none, catSlice cat st.comp.actOff p.c), st.tour.dir) := by
      simp [x, nodeOf, hn0]
    change x' = (x.1, !st.tour.dir)
    dsimp only [x']
    rw [hx0]
    cases h : st.tour.fwd <;>
      simp [h, hdiff, LocalCatForest.tourNext, LocalCatForest.tourPrev,
        LocalCatForest.parentWithIdx]
  · let wCode : Fin W := ⟨st.tour.node - 1, by omega⟩
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let tc := tourCellAddr (Fintype.card State) p.n p.c st.comp.actOff st.head.tgtCat wCode.val
    obtain ⟨hip, hipB, htcB', htcC, hsimCat⟩ :=
      tourCell_info M eS dM pM hcTot st cat hlenCat hp hoff hB htgtCat wCode
    have hst_w : st.params.wCard = W := (congrArg KMPSParams.wCard hp).trans hpW
    let st6a : KMPSState :=
      { st with head := { st.head with
        mode := 6, inPos := st.head.tgtIn, tgtIn := ip, catPos := st.head.tgtCat, tgtCat := tc } }
    have hB6a : st6a.Bounded B :=
      hB.with_head ((by decide : 6 ≤ 64).trans h64) htiB hipB htcB htcB'
    have hr5 := reaches_align_tour_noflip M eS dM pM (w := w) (st := st) (st' := st6a)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        unfold kmpsStepTour
        simp only [hmode, hbranch.1, hbranch.2, hn0, ↓reduceIte,
          congrArg KMPSParams.n hp, congrArg KMPSParams.c hp]
        simp [st6a, wCode, ip, tc, tourCellAddr, tourOnCell, p])
      rfl rfl
    have hcc := ptmForest_catCell_onCell M eS w p.s p.c wCode (LocalCatForest.tourTape x)
    have hresSpec := ptmStepFlat_forest_spec M eS dM pM w wCode hip
      ((F.catCell wCode).map (LocalCatForest.tourTape x))
    have hstep6 := kmpsStepTour_mode6_eq M eS dM pM st cat hp wCode rfl hip hsimCat
    have hv_eq : nodeOf W st.tour.node hnw = some wCode := by simp [nodeOf, hn0, wCode]
    cases hst : F.step wCode ((F.catCell wCode).map (LocalCatForest.tourTape x)) with
    | none =>
      rw [hst] at hresSpec
      have hr6 := reaches_align_tour_noflip M eS dM pM (w := w) (st := st6a)
        (hin := htgtIn) (htgtIn := hip) (cat := cat) (show 5 ≤ 6 by decide) (show 6 ≤ 13 by decide)
        hB6a htgtCat htcC
        (by
          change kmpsStepTour M eS ⟨{ st with head := { st.head with
              mode := 6, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc } },
            inputSymAt w ⟨ip, hip⟩, catalyticTape cat (tc : ℤ)⟩ = _
          rw [hstep6]
          exact ite_eq_right (Bool.eq_false_iff.mp hresSpec)) rfl rfl
      refine tourStep_parent_flipExit M eS dM pM hlenCat hp hnode hip htcC ?_ (hr5.trans hr6)
        (hB6a.with_head_align.with_head_mode htrB)
      have hx0 : x = ((some wCode, LocalCatForest.tourTape x), st.tour.dir) :=
        Prod.ext (Prod.ext hv_eq rfl) rfl
      change x' = (x.1, !st.tour.dir)
      dsimp only [x']
      rw [hx0]
      cases h : st.tour.fwd <;>
        simp [h, hdiff, LocalCatForest.tourNext, LocalCatForest.tourPrev,
          LocalCatForest.parentWithIdx, hst]
    | some q =>
      rcases q with ⟨nx, fl⟩
      rw [hst] at hresSpec
      let cat1 := if fl then flipBitList cat tc else cat
      let idx := 2 * wCode.val + fl.toNat
      let scan0 := if st.tour.fwd then idx + 1 else idx
      let st7 : KMPSState :=
        { st with
          head := { st.head with mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
          tour := { st.tour with node := valOf nx, scanUp := st.tour.fwd, scanIdx := scan0 } }
      have hr6 := reaches_align_tour M eS dM pM (w := w) (st := st6a) (st' := st7)
        (hin := htgtIn) (htgtIn := hip) (cat := cat) (fl := fl)
        (show 5 ≤ 6 by decide) (show 6 ≤ 13 by decide) hB6a htgtCat htcC
        (by
          change kmpsStepTour M eS ⟨{ st with head := { st.head with
              mode := 6, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc } },
            inputSymAt w ⟨ip, hip⟩, catalyticTape cat (tc : ℤ)⟩ = _
          rw [hstep6]
          dsimp only [wCode, ip, tc, p, F, x, LocalCatForest.tourTape] at hresSpec ⊢
          rw [hresSpec.1]
          simp [st7, scan0, idx, kmpsParams_wCard_eq, valOf_le nx, wCode, ip, tc, p]) rfl rfl
      have hscan0_le : scan0 ≤ 2 * W := by
        dsimp only [scan0, idx]
        have := wCode.isLt
        cases st.tour.fwd <;> cases fl <;> simp
        omega
      have hB7 : st7.Bounded B :=
        (hB6a.with_head_align.with_head_mode ((by decide : 7 ≤ 64).trans h64)).with_tour
          ((valOf_le nx).trans (by omega)) (by omega) htrB htsB htc2B htgB htlrB
      have hfl_on : fl = true →
          decide (wState (Fintype.card State) wCode.val ≠ 0 ∧
            1 ≤ wCatPos (Fintype.card State) w.length p.c wCode.val ∧
            wCatPos (Fintype.card State) w.length p.c wCode.val ≤ p.c) = true :=
        fun hfl => hcc.1.symm.trans (F.flip_valid wCode _ nx (hfl ▸ hst))
      obtain ⟨hslice1, hout1⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
        hlenCat ((congrArg KMPSParams.c hp ▸ hoff).trans hcTot) wCode st.head.tgtCat fl hfl_on
      have htc_eq : tc = (if decide (wState (Fintype.card State) wCode.val ≠ 0 ∧
          1 ≤ wCatPos (Fintype.card State) w.length p.c wCode.val ∧
          wCatPos (Fintype.card State) w.length p.c wCode.val ≤ p.c) then
          st.comp.actOff + (wCatPos (Fintype.card State) w.length p.c wCode.val - 1)
          else st.head.tgtCat) := by
        dsimp only [tc, tourCellAddr, tourOnCell, p]
        rw [kmpsParams_n_eq]
      obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
        reaches_tourScan M eS dM pM hcTot st7 cat1
          (by rw [length_ite_flipBitList, hlenCat]) hp rfl
          (hst_w.symm ▸ valOf_le nx) (hst_w.symm ▸ hscan0_le)
          hoff hB7 hip hip htcC htcC
      have hx' : x' = scanResult F (nx, catSlice cat1 st.comp.actOff p.c) st.tour.fwd scan0 := by
        dsimp only [x', scanResult, scan0, idx]
        rw [show x = ((some wCode, LocalCatForest.tourTape x), !st.tour.fwd) from
          Prod.ext (Prod.ext hv_eq rfl) hdiff]
        have hfl_eq : (if fl then flipBitAt (LocalCatForest.tourTape x) (F.catCell wCode)
            else LocalCatForest.tourTape x) = catSlice cat1 st.comp.actOff p.c :=
          (htc_eq ▸ hslice1).symm
        cases hfwd : st.tour.fwd
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, LocalCatForest.tourPrev,
            LocalCatForest.parentWithIdx, hst, hfl_eq]
          cases F.lastChildBelow (nx, catSlice cat1 st.comp.actOff p.c)
            (2 * wCode.val + fl.toNat) <;> rfl
        · simp only [↓reduceIte, Bool.not_true, LocalCatForest.tourNext,
            LocalCatForest.parentWithIdx, hst, hfl_eq]
          cases F.firstChildFrom (nx, catSlice cat1 st.comp.actOff p.c)
            (2 * wCode.val + fl.toNat + 1) <;> rfl
      refine ⟨cat', inP', catP', scanI', st.tour.fwd, hin', hlen', hcatP', ?_,
        fun j hj hout => (hout' j hj hout).trans ((htc_eq ▸ hout1) j hj hout), ?_, ?_⟩
      · simpa only [hx', st7, nodeOf_valOf] using hslice'
      · simpa only [hx', st7, nodeOf_valOf] using (hr5.trans hr6).trans hreach7
      · simpa only [hx', st7, nodeOf_valOf] using hB'

/-- Complete single reversible Euler-tour step (`modes 5..8`): from `mode = 5`, computes exact
`F.tourNext` (when `fwd = true`) or `F.tourPrev` (when `fwd = false`) on slice `[actOff..+c)`,
leaving all bits outside `[actOff..+c)` unchanged and returning to `mode = tour.ret`. -/
private theorem reaches_tourStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 5) (hnode : st.tour.node ≤ st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode (hp_wCard hp)),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x x'
  by_cases hsame : st.tour.dir = st.tour.fwd
  · obtain ⟨_, h2WB', _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
    have hpW : p.wCard = W := kmpsParams_wCard_eq M eS dM pM w
    obtain ⟨htnB, _, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
    let scan0 := if st.tour.fwd then 0 else 2 * W
    let st7 : KMPSState :=
      { st with
        head := { st.head with
          mode := 7, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with scanUp := st.tour.fwd, scanIdx := scan0 } }
    have hst_w : st.params.wCard = W := hp_wCard hp
    have hr5 := reaches_align_tour_noflip M eS dM pM (w := w) (st := st) (st' := st7)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        unfold kmpsStepTour
        cases hfwd : st.tour.fwd <;> simp [hmode, hsame, hfwd, st7, scan0, hst_w]) rfl rfl
    have hB7 : st7.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 7 ≤ 64).trans h64)).with_tour htnB
        (by
          dsimp only [scan0]
          split_ifs
          · exact Nat.zero_le _
          · rw [← hpW]
            exact h2WB')
        htrB htsB htc2B htgB htlrB
    obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
      reaches_tourScan M eS dM pM hcTot st7 cat hlenCat hp rfl hnode
        (by
          rw [show st7.params.wCard = W from hst_w]
          dsimp only [st7, scan0]
          split_ifs <;> omega)
        hoff hB7 htgtIn htgtIn htgtCat htgtCat
    have hx' : x' = scanResult F x.1 st.tour.fwd scan0 := by
      dsimp only [x', scanResult, scan0, x]
      cases hfwd : st.tour.fwd
      · simp only [hsame, hfwd, Bool.false_eq_true, ↓reduceIte, LocalCatForest.tourPrev]
        cases F.lastChildBelow _ (2 * W) <;> rfl
      · simp only [hsame, hfwd, ↓reduceIte, LocalCatForest.tourNext]
        cases F.firstChildFrom _ 0 <;> rfl
    refine ⟨cat', inP', catP', scanI', st.tour.fwd, hin', hlen', hcatP', ?_, hout', ?_, ?_⟩
    · simpa only [hx', st7] using hslice'
    · simpa only [hx', st7] using hr5.trans hreach7
    · simpa only [hx', st7] using hB'
  · exact reaches_tourStep_parent M eS dM pM hcTot st cat hlenCat hp hmode
      (by cases h1 : st.tour.dir <;> cases h2 : st.tour.fwd <;> simp_all)
      hnode hoff hB hin htgtIn hcat htgtCat

/-! ### Bounded Euler-tour loops (`modes 9..13`) -/

/-- Shared mode-5 wrapper for loop drivers: given a mode-5 state representing tour state `x`,
executes one exact `tourNext`/`tourPrev` step and packages the resulting tour state. -/
private theorem reaches_tourStep_of_state {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st5 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st5.params = kmpsParams M eS dM pM w)
    (hmode : st5.head.mode = 5)
    (x : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c) (kmpsParams M eS dM pM w).c × Bool)
    (hnd : st5.tour.node = valOf (LocalCatForest.tourCode x))
    (hdir : st5.tour.dir = x.2)
    (hslice : catSlice cat st5.comp.actOff (kmpsParams M eS dM pM w).c = LocalCatForest.tourTape x)
    (hoff : st5.comp.actOff + st5.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st5.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st5.head.inPos < w.length + 2) (htgtIn : st5.head.tgtIn < w.length + 2)
    (hcat : st5.head.catPos ≤ cTot) (htgtCat : st5.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let x' := if st5.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st5.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st5.comp.actOff ∨ st5.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st5 with
          head := { st5.head with
            mode := st5.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st5.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st5 hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B F x'
  have hpw : st5.params.wCard = ptmWCard k (Fintype.card State) w.length p.s p.c := hp_wCard hp
  have hnode : st5.tour.node ≤ st5.params.wCard := by
    rw [hpw, hnd]
    exact valOf_le _
  have hxEq := tourState_eta (hpw ▸ hnode) hnd hslice hdir
  dsimp only [p, B, F] at hxEq ⊢
  simpa only [hxEq] using
    reaches_tourStep M eS dM pM hcTot st5 cat hlenCat hp hmode hnode hoff hB hin htgtIn hcat htgtCat

/-- Aligned exit state when a tour-loop driver (`modes 9..13`) returns to `tour.loopRet`. -/
private def tourLoopExitState (st : KMPSState) : KMPSState :=
  { st with head := { st.head with
    mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
    catPos := st.head.tgtCat, tgtCat := st.head.tgtCat } }

private theorem tourLoopExitState_bounded {st : KMPSState} {B : ℕ} (hB : st.Bounded B) :
    (tourLoopExitState st).Bounded B := by
  obtain ⟨_, _, _, _, _, _, hlr⟩ := hB.tour_le
  exact hB.with_head_align.with_head_mode hlr

/-- Fixed-length Euler-tour walk (`mode 9`): performs `goal - steps` forward or backward tour steps
and returns to `mode = tour.loopRet`. -/
theorem reaches_tourWalkN {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 9) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := (if st.tour.fwd then F.tourNext else F.tourPrev)^[st.tour.goal - st.tour.steps] x
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := st.tour.goal } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.tour.steps < st.tour.goal := by omega
    have heq : st.tour.steps = st.tour.goal := by omega
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode (hp_wCard hp)
    have hr9 := reaches_align_tourLoops M eS dM pM (w := w) (st := st) (st' := tourLoopExitState st)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepTourLoops, hmode, hge, tourLoopExitState]) rfl rfl
    have hstEq : tourLoopExitState st = { st with
        head := { st.head with
          mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := valOf (nodeOf W st.tour.node hnw),
          dir := st.tour.dir, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
          ret := st.tour.ret, steps := st.tour.goal } } := by
      rw [valOf_nodeOf hnw]
      rcases st with ⟨hd, pr, co, ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩, bs, q, sr, pw, rp⟩
      dsimp only [tourLoopExitState] at heq ⊢
      subst heq
      rfl
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
      htgtIn, hlenCat, htgtCat, by simp, fun _ _ _ => rfl, ?_, ?_⟩
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, ← hstEq] using hr9
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, ← hstEq] using
        tourLoopExitState_bounded hB
  | succ r ih =>
    obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hB.tour_le
    have hlt : st.tour.steps < st.tour.goal := by omega
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode (hp_wCard hp)
    let x0 : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node hnw, catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x1 : LocalCatForest.Vertex W p.c × Bool :=
      if st.tour.fwd then F.tourNext x0 else F.tourPrev x0
    let st5 : KMPSState :=
      { st with
        head := { st.head with
          mode := 5, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with steps := st.tour.steps + 1, ret := 9 } }
    have hr9 := reaches_align_tourLoops M eS dM pM (w := w) (st := st) (st' := st5)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepTourLoops, hmode, hlt, st5]) rfl rfl
    have hB5 : st5.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
        ((by decide : 9 ≤ 64).trans h64) (by omega) htc2B htgB htlrB
    obtain ⟨cat1, inP1, catP1, scanI1, scanU1, hin1, hlen1, hcatP1, hslice1, hout1, hreach5, hB1⟩ :=
      reaches_tourStep_of_state M eS dM pM hcTot st5 cat hlenCat hp rfl x0
        (by simp [st5, x0, valOf_nodeOf hnw]) rfl rfl hoff hB5 htgtIn htgtIn htgtCat htgtCat
    let st9_next : KMPSState :=
      { st5 with
        head := { st5.head with
          mode := 9, inPos := inP1, tgtIn := inP1, catPos := catP1, tgtCat := catP1 },
        tour := { st5.tour with
          node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
          scanUp := scanU1, scanIdx := scanI1 } }
    have hiter : (if st.tour.fwd then F.tourNext else F.tourPrev)^[r + 1] x0 =
        (if st.tour.fwd then F.tourNext else F.tourPrev)^[r] x1 := by
      rw [Function.iterate_succ_apply]
      dsimp only [x1]
      cases st.tour.fwd <;> rfl
    have hW_eq : st9_next.params.wCard = W := hp_wCard hp
    have hnode_next : st9_next.tour.node ≤ st9_next.params.wCard := by
      rw [hW_eq]
      exact valOf_le (LocalCatForest.tourCode x1)
    obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
      hreach2, hB2⟩ :=
      ih st9_next cat1 hlen1 hp rfl hnode_next
        (by dsimp only [st9_next, st5]; omega) hoff hB1 hin1 hin1 hcatP1 hcatP1
        (by dsimp only [st9_next, st5]; omega)
    have hx1_eta := tourState_eta (hW_eq ▸ hnode_next) rfl
      (by simpa only [st5] using hslice1) rfl
    dsimp only [st9_next, st5] at hx1_eta hslice' hreach2 hB2
    refine ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', ?_,
      fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_⟩
    · rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
        from rfl, hiter]
      simpa only [hx1_eta] using hslice'
    · dsimp only
      rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
        from rfl, hiter]
      simpa only [hx1_eta] using (hr9.trans hreach5).trans hreach2
    · rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
        from rfl, hiter]
      simpa only [hx1_eta] using hB2

private lemma kmpsState_align_tour_zero (st : KMPSState) (m c : ℕ)
    (hm : st.head.mode = m) (hn : st.tour.node = 0)
    (hd : st.tour.dir = true) (hs : st.tour.steps = 0) (hc : st.tour.cnt = c) :
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
      { st with
        head := { st.head with
          mode := m, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := 0, dir := true, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
          ret := st.tour.ret, steps := 0, cnt := c } } := by
  rcases st with ⟨⟨m', ip, ti, cp, tc⟩, pr, co, ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩,
    bs, q, sr, pw, rp⟩
  dsimp only at hm hn hd hs hc
  subst hm
  subst hn
  subst hd
  subst hs
  subst hc
  rfl

private theorem reaches_tourLoop_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (stR : KMPSState) (catR : List Bool) (hlenR : catR.length = cTot)
    (hp : stR.params = kmpsParams M eS dM pM w)
    (hlo : 9 ≤ stR.head.mode) (hhi : stR.head.mode ≤ 13)
    (hieq : stR.head.inPos = stR.head.tgtIn) (hceq : stR.head.catPos = stR.head.tgtCat)
    (hfwd : stR.tour.fwd = true)
    (retM : ℕ) (hret64 : retM ≤ 64)
    (hstepB : stR.tour.steps + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length)
    (hinR : stR.head.inPos < w.length + 2) (hcatR : stR.head.catPos ≤ cTot)
    (hstep : kmpsStepTourLoops
        ⟨stR, inputSymAt w ⟨stR.head.inPos, hinR⟩, catalyticTape catR (stR.head.catPos : ℤ)⟩ =
      .cont
        { stR with
          head := { stR.head with mode := 5 },
          tour := { stR.tour with steps := stR.tour.steps + 1, ret := retM } }
        .stay false .stay)
    (xR : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c)
      (kmpsParams M eS dM pM w).c × Bool)
    (hn : stR.tour.node = valOf (LocalCatForest.tourCode xR)) (hd : stR.tour.dir = xR.2)
    (hsliceR : catSlice catR stR.comp.actOff (kmpsParams M eS dM pM w).c =
      LocalCatForest.tourTape xR)
    (hoff : stR.comp.actOff + stR.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hBR : stR.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length)) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let xNext := F.tourNext xR
    ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 : ℕ) (scanU1 : Bool) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 stR.comp.actOff p.c = LocalCatForest.tourTape xNext ∧
      (∀ j < cTot, (j < stR.comp.actOff ∨ stR.comp.actOff + p.c ≤ j) →
        cat1.getD j false = catR.getD j false) ∧
      let stNext : KMPSState :=
        { stR with
          head := { stR.head with
            mode := retM, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { stR.tour with
            node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2, scanUp := scanU1,
            scanIdx := scanI1, ret := retM, steps := stR.tour.steps + 1 } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w stNext hin1 cat1) ∧
        stNext.Bounded B := by
  intro p B F xNext
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  let st5 : KMPSState :=
    { stR with
      head := { stR.head with mode := 5 },
      tour := { stR.tour with steps := stR.tour.steps + 1, ret := retM } }
  have hrIn := kmpsSingle_tourLoops M eS dM pM (w := w) (st := stR) (st' := st5)
    (hin := hinR) (cat := catR) hlo hhi hieq hceq hstep hBR hcatR rfl rfl
  obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hBR.tour_le
  have hB5 : st5.Bounded B :=
    (hBR.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB (hret64.trans h64)
      hstepB htc2B htgB htlrB
  obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hreach5, hB1⟩ := reaches_tourStep_of_state M eS dM pM hcTot st5 catR hlenR hp rfl xR
      hn hd hsliceR hoff hB5 hinR (hieq ▸ hinR) hcatR (hceq ▸ hcatR)
  refine ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, ?_, hout1, ?_, ?_⟩
  · simpa only [st5, hfwd, ↓reduceIte] using hslice1
  · simpa only [st5, hfwd, ↓reduceIte] using hrIn.trans hreach5
  · simpa only [st5, hfwd, ↓reduceIte] using hB1

/-- Shared forward Euler-tour prefix induction used by both `reaches_sizeTest` (`mode 10`) and
`reaches_findRank` (`mode 11`). -/
private theorem reaches_fwdTour_prefix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (mode : ℕ) (hmode : st.head.mode = mode) (hmode0 : mode ≠ 0)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true) (hs0 : st.tour.steps = 0)
    (cntFn : ℕ → ℕ) (hc0 : st.tour.cnt = cntFn 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (T : ℕ)
    (hstep : ∀ r < T,
      let p := kmpsParams M eS dM pM w
      let B := kmpsRegBound k (Fintype.card State) dM pM w.length
      let F := ptmForest M eS w p.s p.c
      let σ := catSlice cat st.comp.actOff p.c
      let xR := F.tourNext^[r] ((none, σ), true)
      let xNext := F.tourNext^[r + 1] ((none, σ), true)
      ∀ (catR : List Bool) (inR catRPos scanI retR : ℕ) (scanU : Bool) (hinR : inR < w.length + 2),
        catR.length = cTot → catRPos ≤ cTot →
        catSlice catR st.comp.actOff p.c = LocalCatForest.tourTape xR →
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := mode, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
            tour := { st.tour with
              node := valOf (LocalCatForest.tourCode xR), dir := xR.2, scanUp := scanU,
              scanIdx := scanI, ret := retR, steps := r, cnt := cntFn r } }
        stR.Bounded B →
        ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 ret1 : ℕ) (scanU1 : Bool)
          (hin1 : in1 < w.length + 2),
          cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
          catSlice cat1 st.comp.actOff p.c = LocalCatForest.tourTape xNext ∧
          (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
            cat1.getD j false = catR.getD j false) ∧
          let stNext : KMPSState :=
            { st with
              head := { st.head with
                mode := mode, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
              tour := { st.tour with
                node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2, scanUp := scanU1,
                scanIdx := scanI1, ret := ret1, steps := r + 1, cnt := cntFn (r + 1) } }
          KMPSReaches M eS dM pM w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w stNext hin1 cat1) ∧
            stNext.Bounded B) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    let xT := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape xT ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let stT : KMPSState :=
        { st with
          head := { st.head with
            mode := mode, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode xT), dir := xT.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cntFn T } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stT hin' cat') ∧
        stT.Bounded B := by
  induction T with
  | zero =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    have hstEq := kmpsState_align_tour_zero st mode (cntFn 0) hmode hn0 hd0 hs0 hc0
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
      htgtIn, hlenCat, htgtCat, rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, valOf, ← hstEq] using hal
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, valOf, ← hstEq] using
        hB.with_head_align
  | succ r ih =>
    obtain ⟨catR, inR, catRPos, scanI, retR, scanU, hinR, hlenR, hcatR, hsliceR, houtR,
      hreachR, hBR⟩ := ih fun j hj => hstep j (by omega)
    obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
      hreachS, hB1⟩ := hstep r (Nat.lt_succ_self r) catR inR catRPos scanI retR scanU hinR
      hlenR hcatR hsliceR hBR
    exact ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1,
      fun j hj hout => (hout1 j hj hout).trans (houtR j hj hout), hreachR.trans hreachS, hB1⟩

/-- Tree-size test (`mode 10`): walks forward from `((none, σ), true)` up to `2 * K` steps;
if `|treeFinset σ| < K`, stops at `steps = 2 * |treeFinset σ| < 2 * K` restoring `cat` bit-for-bit;
otherwise stops at `steps = 2 * K` at `F.tourNext^[2 * K] ((none, σ), true)`. -/
theorem reaches_sizeTest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 10) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hgoal : st.tour.goal = 2 * st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    let T := min (2 * (F.treeFinset σ).card) (2 * p.kThr)
    let x' := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < p.kThr → cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B F σ T x'
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := reaches_fwdTour_prefix M eS dM pM st cat hlenCat 10 hmode (by decide)
    hn0 hd0 hs0 (fun _ => st.tour.cnt) rfl hB hin htgtIn hcat htgtCat T fun r hr => by
    intro _ _ _ _ xR xNext catR inR catRPos scanI retR scanU hinR hlenR hcatR hsliceR stR hBR
    have hnotRet : (decide (0 < r) && decide (valOf (LocalCatForest.tourCode xR) = 0) &&
        xR.2) = false := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hne := F.tourNext_ne_root_true (τ := σ) (show 0 < r by omega)
          (show r < 2 * (F.treeFinset σ).card from lt_of_lt_of_le hr (Nat.min_le_left _ _))
        cases hc : LocalCatForest.tourCode xR with
        | none =>
          exact Bool.eq_false_iff.mpr fun h => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hne ⟨hc, h.2⟩
        | some _ => simp [valOf]
    have hltGoal : r < st.tour.goal :=
      (lt_of_lt_of_le hr (Nat.min_le_right _ _)).trans_eq (by rw [hgoal, hp])
    obtain ⟨_, _, _, _, _, htgB, _⟩ := hBR.tour_le
    obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
      hreachS, hB1⟩ := reaches_tourLoop_step M eS dM pM hcTot stR catR hlenR hp
        (show 9 ≤ 10 by decide) (show 10 ≤ 13 by decide) rfl rfl hfwd 10 (by decide)
        (le_trans hltGoal htgB) hinR hcatR
        (by simp [kmpsStepTourLoops, stR, hnotRet, hltGoal]) xR rfl rfl hsliceR hoff hBR
    have hnext : F.tourNext xR = xNext :=
      (Function.iterate_succ_apply' F.tourNext r _).symm
    exact ⟨cat1, in1, cat1Pos, scanI1, 10, scanU1, hin1, hlen1, hcat1,
      by simpa only [stR, hnext, F, p] using hslice1, hout1,
      by simpa only [stR, hnext, F, p, B] using hreachS,
      by simpa only [stR, hnext, F, p, B] using hB1⟩
  let stT : KMPSState :=
    { st with
      head := { st.head with
        mode := 10, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with
        node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
        scanIdx := scanI', ret := ret', steps := T } }
  let stOut : KMPSState := { stT with head := { stT.head with mode := st.tour.loopRet } }
  have hsmall_spec : (F.treeFinset σ).card < p.kThr →
      T = 2 * (F.treeFinset σ).card ∧ x' = ((none, σ), true) := fun hsm => by
    have hTeq : T = 2 * (F.treeFinset σ).card := Nat.min_eq_left (by omega)
    refine ⟨hTeq, ?_⟩
    dsimp only [x']
    rw [hTeq]
    exact (F.tourNext_tree_spec σ).1
  have hrEnd := kmpsSingle_tourLoops M eS dM pM (w := w) (st := stT) (st' := stOut)
    (hin := hin') (cat := cat') (show 9 ≤ 10 by decide) (show 10 ≤ 13 by decide) rfl rfl
    (by
      by_cases hsm : (F.treeFinset σ).card < p.kThr
      · obtain ⟨hTeq, hx_eq⟩ := hsmall_spec hsm
        simp [kmpsStepTourLoops, stT, stOut, hx_eq, valOf, hTeq, hNpos]
      · have hge : ¬ T < st.tour.goal := by
          rw [hgoal, hp]
          exact not_lt_of_ge (le_min (by dsimp only [p] at hsm; omega) le_rfl)
        simp [kmpsStepTourLoops, stT, stOut, hge])
    hBT hcatP' rfl rfl
  have hrest : (F.treeFinset σ).card < p.kThr → cat' = cat := fun hsm =>
    list_eq_of_slice_and_outside hlenCat hlen'
      (by
        dsimp only [x'] at hsmall_spec
        rw [hslice', (hsmall_spec hsm).2]
        rfl) hout'
  exact ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout', hrest,
    hreachT.trans hrEnd, hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩

private theorem findRank_stop_exists {W c : ℕ} (F : LocalCatForest W c) (σ : Fin c → Bool)
    {goal K : ℕ} (hgoal : goal ≤ K)
    (hsmallOrLt : goal < (F.treeFinset σ).card ∨ (F.treeFinset σ).card < K) :
    ∃ T ≤ 2 * K,
      T ≤ 2 * (F.treeFinset σ).card ∧
      (∀ r < T, ¬((F.tourNext^[r] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) r = goal) ∧
        ¬(0 < r ∧ LocalCatForest.tourCode (F.tourNext^[r] ((none, σ), true)) = none ∧
          (F.tourNext^[r] ((none, σ), true)).2 = true)) ∧
      ((goal < (F.treeFinset σ).card ∧ T < 2 * (F.treeFinset σ).card ∧
          (F.tourNext^[T] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) T = goal) ∨
       ((F.treeFinset σ).card ≤ goal ∧ T = 2 * (F.treeFinset σ).card)) := by
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  by_cases hlt : goal < (F.treeFinset σ).card
  · obtain ⟨t, ⟨ht, hdir, hcnt⟩, huniq⟩ := F.existsUnique_tourStep_of_rank σ hlt
    have ht_le : t ≤ 2 * K := by
      have := F.step_le_two_mul_enterCount hdir
      rw [hcnt] at this
      omega
    refine ⟨t, ht_le, ht.le, fun r hr => ⟨fun ⟨hd', hc'⟩ => ?_, fun ⟨hr0, hn', hd'⟩ => ?_⟩,
      Or.inl ⟨hlt, ht, hdir, hcnt⟩⟩
    · have := huniq r ⟨by omega, hd', hc'⟩
      omega
    · exact F.tourNext_ne_root_true hr0 (by omega) ⟨hn', hd'⟩
  · have hsm : (F.treeFinset σ).card < K := hsmallOrLt.resolve_left hlt
    refine ⟨2 * (F.treeFinset σ).card, by omega, le_rfl, fun r hr => ⟨fun ⟨hd', hc'⟩ => ?_,
      fun ⟨hr0, hn', hd'⟩ => F.tourNext_ne_root_true hr0 hr ⟨hn', hd'⟩⟩,
      Or.inr ⟨by omega, rfl⟩⟩
    have hle := F.enterCount_mono ((none, σ), true)
      (show r ≤ 2 * (F.treeFinset σ).card - 1 by omega)
    rw [F.enterCount_full_tree] at hle
    omega

/-- Pre-order rank finder (`modes 11..12`): walks forward from `((none, σ), true)` looking for
discovery rank `goal ≤ K`. -/
theorem reaches_findRank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 11) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hc0 : st.tour.cnt = 0)
    (hgoal : st.tour.goal ≤ st.params.kThr)
    (hsmallOrLt : st.tour.goal < ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card ∨
      ((ptmForest M eS w st.params.s st.params.c).treeFinset
        (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    ∃ (T cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourNext^[T] ((none, σ), true)
      T ≤ 2 * p.kThr ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      (st.tour.goal < (F.treeFinset σ).card →
        T < 2 * (F.treeFinset σ).card ∧ x'.2 = true ∧
        F.enterCount ((none, σ), true) T = st.tour.goal ∧ cnt' = st.tour.goal) ∧
      ((F.treeFinset σ).card ≤ st.tour.goal →
        x' = ((none, σ), true) ∧ cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B F σ
  obtain ⟨_, _, h2kB, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  obtain ⟨T, hT2K, _, hnotStop, hstopSpec⟩ := findRank_stop_exists F σ
    (goal := st.tour.goal) (K := p.kThr)
    (by
      dsimp only [p]
      rwa [← hp])
    (by
      dsimp only [p, F, σ]
      rwa [← hp])
  have hTB : T ≤ B := hT2K.trans h2kB
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := reaches_fwdTour_prefix M eS dM pM st cat hlenCat 11 hmode (by decide)
    hn0 hd0 hs0 (fun r => F.enterCount ((none, σ), true) r) hc0 hB hin htgtIn hcat htgtCat T
    fun r hr => by
      intro _ _ _ _ xR xNext catR inR catRPos scanI retR scanU hinR hlenR hcatR hsliceR stR hBR
      obtain ⟨hns1, hns2⟩ := hnotStop r hr
      have hc1 : (xR.2 && decide (F.enterCount ((none, σ), true) r = st.tour.goal)) = false :=
        Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hns1 h
      have hc2 : (decide (0 < r) && decide (valOf (LocalCatForest.tourCode xR) = 0) &&
          xR.2) = false :=
        Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          cases hx : LocalCatForest.tourCode xR with
          | none => exact hns2 ⟨h.1.1, hx, h.2⟩
          | some _ => simp [hx, valOf] at h
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreachS, hB1⟩ := reaches_tourLoop_step M eS dM pM hcTot stR catR hlenR hp
          (show 9 ≤ 11 by decide) (show 11 ≤ 13 by decide) rfl rfl hfwd 12 (by decide)
          (le_trans hr hTB) hinR hcatR
          (by simp [kmpsStepTourLoops, stR, hc1, hc2]) xR rfl rfl hsliceR hoff hBR
      have hnext : F.tourNext xR = xNext := (Function.iterate_succ_apply' F.tourNext r _).symm
      let st12 : KMPSState :=
        { st with
          head := { st.head with
            mode := 12, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2, scanUp := scanU1,
            scanIdx := scanI1, ret := 12, steps := r + 1,
            cnt := F.enterCount ((none, σ), true) r } }
      let stNext : KMPSState :=
        { st12 with
          head := { st12.head with mode := 11 },
          tour := { st12.tour with cnt := F.enterCount ((none, σ), true) (r + 1) } }
      have hB12 : st12.Bounded B := by simpa only [st12, stR, hnext, F, p, B] using hB1
      have hr12 := kmpsSingle_tourLoops M eS dM pM (w := w) (st := st12) (st' := stNext)
        (hin := hin1) (cat := cat1) (show 9 ≤ 12 by decide) (show 12 ≤ 13 by decide)
        rfl rfl
        (by
          simp only [kmpsStepTourLoops, st12, stNext, LocalCatForest.enterCount, xNext, F, σ, p,
            show ¬(12 = 9) by decide, show ¬(12 = 10) by decide, show ¬(12 = 11) by decide,
            ↓reduceIte]
          rfl)
        hB12 hcat1 rfl rfl
      obtain ⟨htn12, htsi12, htr12, hts12, _, htg12, htlr12⟩ := hB12.tour_le
      have hBNext : stNext.Bounded B :=
        (hB12.with_head_mode ((by decide : 11 ≤ 64).trans h64)).with_tour htn12 htsi12 htr12 hts12
          ((F.enterCount_le_step ((none, σ), true) (r + 1)).trans (by omega)) htg12 htlr12
      have hreachS' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w stR hinR catR)
          (kmpsCfg w st12 hin1 cat1) := by simpa only [st12, stR, hnext, F, p, B] using hreachS
      exact ⟨cat1, in1, cat1Pos, scanI1, 12, scanU1, hin1, hlen1, hcat1,
        by simpa only [stR, hnext, F, p] using hslice1, hout1, hreachS'.trans hr12, hBNext⟩
  set x' := F.tourNext^[T] ((none, σ), true)
  let stT : KMPSState :=
    { st with
      head := { st.head with
        mode := 11, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with
        node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
        scanIdx := scanI', ret := ret', steps := T, cnt := F.enterCount ((none, σ), true) T } }
  let stOut : KMPSState := { stT with head := { stT.head with mode := st.tour.loopRet } }
  have hrEnd := kmpsSingle_tourLoops M eS dM pM (w := w) (st := stT) (st' := stOut)
    (hin := hin') (cat := cat') (show 9 ≤ 11 by decide) (show 11 ≤ 13 by decide) rfl rfl
    (by
      rcases hstopSpec with ⟨_, _, hdT, hcT⟩ | ⟨_, hTeq⟩
      · simp [kmpsStepTourLoops, stT, stOut, hdT, hcT]
      · have hx_eq : x' = ((none, σ), true) := by
          dsimp only [x']
          rw [hTeq]
          exact (F.tourNext_tree_spec σ).1
        have h2 : (decide (0 < T) && decide (valOf (LocalCatForest.tourCode x') = 0) &&
            x'.2) = true := by simp [hx_eq, valOf, hTeq, hNpos]
        by_cases h1 : (x'.2 && decide (F.enterCount ((none, σ), true) T = st.tour.goal)) = true <;>
          simp [kmpsStepTourLoops, stT, stOut, h1, h2]) hBT hcatP' rfl rfl
  refine ⟨T, F.enterCount ((none, σ), true) T, cat', inP', catP', scanI', ret', scanU', hin',
    hT2K, hlen', hcatP', hslice', hout', ?_, ?_, hreachT.trans hrEnd,
    hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩
  · intro hlt
    rcases hstopSpec with ⟨_, ht, hdT, hcT⟩ | ⟨hge, _⟩
    · exact ⟨ht, hdT, hcT, hcT⟩
    · omega
  · intro hge
    rcases hstopSpec with ⟨hlt, _⟩ | ⟨_, hTeq⟩
    · omega
    · have hx_eq : x' = ((none, σ), true) := by
        dsimp only [x']
        rw [hTeq]
        exact (F.tourNext_tree_spec σ).1
      exact ⟨hx_eq, list_eq_of_slice_and_outside hlenCat hlen'
        (by
          rw [hslice', hx_eq]
          rfl) hout'⟩

/-- Base/early-exit case of `reaches_unwindBounded`: when `mode = 13` terminates immediately. -/
private theorem reaches_unwindBounded_exit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (rem : ℕ) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 13)
    (hnode : st.tour.node ≤ st.params.wCard)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstop : (st.tour.node = 0 ∧ st.tour.dir = true) ∨ st.tour.steps = st.tour.goal)
    (hbr :
      let p := kmpsParams M eS dM pM w
      let W := ptmWCard k (Fintype.card State) w.length p.s p.c
      let F := ptmForest M eS w p.s p.c
      let x : LocalCatForest.Vertex W p.c × Bool :=
        ((nodeOf W st.tour.node (le_of_le_of_eq hnode (hp_wCard hp)),
          catSlice cat st.comp.actOff p.c), st.tour.dir)
      (if (LocalCatForest.tourCode x).isNone && x.2 then some st.tour.cnt else none) =
        boundedRankAux F rem x st.tour.cnt) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode (hp_wCard hp)),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    ∃ (s cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[s] x
      s ≤ rem ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F rem x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + s,
            cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode (hp_wCard hp)
  have hr13 := reaches_align_tourLoops M eS dM pM (w := w) (st := st) (st' := tourLoopExitState st)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rcases hstop with ⟨h1, h2⟩ | h3
      · simp [kmpsStepTourLoops, hmode, h1, h2, tourLoopExitState]
      · simp [kmpsStepTourLoops, hmode, h3, tourLoopExitState]) rfl rfl
  have hstEq : tourLoopExitState st = { st with
      head := { st.head with
        mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
        catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
      tour := { st.tour with
        node := valOf (nodeOf W st.tour.node hnw), steps := st.tour.steps + 0 } } := by
    simp [tourLoopExitState, valOf_nodeOf hnw]
  exact ⟨0, st.tour.cnt, cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret,
    st.tour.fwd, st.tour.scanUp, htgtIn, Nat.zero_le _, hlenCat, htgtCat, rfl, fun _ _ _ => rfl,
    hbr,
    by simpa only [Function.iterate_zero_apply, x, LocalCatForest.tourCode_mk, ← hstEq] using hr13,
    by simpa only [Function.iterate_zero_apply, x, LocalCatForest.tourCode_mk, ← hstEq] using
      tourLoopExitState_bounded hB⟩

/-- Bounded backward unwind (`mode 13`): tracks `boundedRankAux F (goal - steps) x cnt` step-by-step
using `tourPrev`, returning to `mode = loopRet` with exact `steps ≤ goal` and `cnt`. -/
theorem reaches_unwindBounded {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 13) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hgoalB : st.tour.cnt + (st.tour.goal - st.tour.steps) ≤
      kmpsRegBound k (Fintype.card State) dM pM w.length)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    ∃ (s cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[s] x
      s ≤ st.tour.goal - st.tour.steps ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F (st.tour.goal - st.tour.steps) x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + s,
            cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    refine reaches_unwindBounded_exit M eS dM pM st cat 0 hlenCat hp hmode hnode hB
      hin htgtIn hcat htgtCat (Or.inr (by omega)) ?_
    simp only [boundedRankAux]
    cases nodeOf W st.tour.node _ <;> cases st.tour.dir <;> simp
  | succ r ih =>
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode (hp_wCard hp)
    by_cases hrt : st.tour.node = 0 ∧ st.tour.dir = true
    · exact reaches_unwindBounded_exit M eS dM pM st cat (r + 1) hlenCat hp hmode hnode hB
        hin htgtIn hcat htgtCat (Or.inl hrt) (by simp [boundedRankAux, nodeOf, hrt.1, hrt.2])
    · have hcond : ((decide (st.tour.node = 0) && st.tour.dir) ||
          decide (st.tour.steps = st.tour.goal)) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h1 | h2
        · exact hrt h1
        · omega
      let x0 : LocalCatForest.Vertex W p.c × Bool :=
        ((nodeOf W st.tour.node hnw, catSlice cat st.comp.actOff p.c), st.tour.dir)
      let xPrev := F.tourPrev x0
      let cnt1 := st.tour.cnt + if st.tour.dir then 1 else 0
      let st5 : KMPSState :=
        { st with
          head := { st.head with
            mode := 5, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            fwd := false, cnt := cnt1, steps := st.tour.steps + 1, ret := 13 } }
      have hr13 := reaches_align_tourLoops M eS dM pM (w := w) (st := st) (st' := st5)
        (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by simp [kmpsStepTourLoops, hmode, hcond, cnt1, st5]) rfl rfl
      obtain ⟨htnB, htsiB, _, _, _, htgB, htlrB⟩ := hB.tour_le
      have hB5 : st5.Bounded B :=
        (hB.with_head_align.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
          ((by decide : 13 ≤ 64).trans h64) (by omega)
          (by dsimp only [cnt1]; split_ifs <;> omega) htgB htlrB
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreach5, hB1⟩ := reaches_tourStep_of_state M eS dM pM hcTot st5 cat hlenCat hp rfl x0
          (by simp [st5, x0, valOf_nodeOf hnw]) rfl rfl hoff hB5 htgtIn htgtIn htgtCat htgtCat
      let st13_next : KMPSState :=
        { st5 with
          head := { st5.head with
            mode := 13, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st5.tour with
            node := valOf (LocalCatForest.tourCode xPrev), dir := xPrev.2,
            scanUp := scanU1, scanIdx := scanI1 } }
      have hB1' : st13_next.Bounded B := by
        simpa only [st13_next, xPrev, st5, Bool.false_eq_true, ↓reduceIte] using hB1
      have hr5' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st5 htgtIn cat)
          (kmpsCfg w st13_next hin1 cat1) := by
        simpa only [st13_next, xPrev, st5, Bool.false_eq_true, ↓reduceIte] using hreach5
      have hnode_next : st13_next.tour.node ≤ st13_next.params.wCard :=
        (hp_wCard hp).symm ▸ valOf_le (LocalCatForest.tourCode xPrev)
      obtain ⟨s, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', hs_le, hlen', hcatP',
        hslice', hout', hbr', hreach2, hB2⟩ :=
        ih st13_next cat1 hlen1 hp rfl hnode_next (by dsimp only [st13_next, st5]; omega)
          (by dsimp only [st13_next, st5, cnt1]; split_ifs <;> omega)
          hoff hB1' hin1 hin1 hcat1 hcat1 (by dsimp only [st13_next, st5]; omega)
      have hbr_step : boundedRankAux F (r + 1) x0 st.tour.cnt = boundedRankAux F r xPrev cnt1 := by
        have hnr : ¬(nodeOf W st.tour.node hnw = none ∧ st.tour.dir = true) := fun ⟨hn, hd⟩ =>
          hrt ⟨(valOf_nodeOf hnw).symm.trans (congrArg valOf hn), hd⟩
        simp only [boundedRankAux, x0, hnr, ↓reduceIte, cnt1, xPrev]
      have hsteps_eq : st.tour.steps + 1 + s = st.tour.steps + (s + 1) := by omega
      have hst13x : ((nodeOf W (valOf (LocalCatForest.tourCode xPrev))
            (valOf_le (LocalCatForest.tourCode xPrev)), catSlice cat1 st.comp.actOff p.c),
          xPrev.2) = xPrev :=
        tourState_eta (x := xPrev) (valOf_le _) rfl
          (by simpa only [st5, Bool.false_eq_true, ↓reduceIte, p, F, xPrev] using hslice1) rfl
      refine ⟨s + 1, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', by omega,
        hlen', hcatP', ?_,
        fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_, ?_⟩
      · rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
          from rfl, Function.iterate_succ_apply]
        simpa only [st13_next, st5, hst13x, xPrev] using hslice'
      · rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
          from rfl, hbr_step, Function.iterate_succ_apply]
        simpa only [st13_next, st5, hst13x, xPrev] using hbr'
      · dsimp only
        rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
          from rfl, Function.iterate_succ_apply]
        simpa only [st13_next, st5, hst13x, xPrev, hsteps_eq] using (hr13.trans hr5').trans hreach2
      · rw [show ((nodeOf W st.tour.node _, catSlice cat st.comp.actOff p.c), st.tour.dir) = x0
          from rfl, Function.iterate_succ_apply]
        simpa only [st13_next, st5, hst13x, xPrev, hsteps_eq] using hB2

end Cslib.Complexity.CatalyticStep
