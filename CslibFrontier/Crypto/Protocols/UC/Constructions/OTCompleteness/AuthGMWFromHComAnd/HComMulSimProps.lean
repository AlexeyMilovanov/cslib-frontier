/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Call-Budget Bounds, Kernel Bridge, and Both-Corrupt Proof for `hComMulSim`

This module establishes the shared structural properties of `hComMulSim cap` used across all four
static corruption regimes:

* Constant call budget `(hComMulSim cap).PolyBounded 4`.
* Exact kernel bridge (`eval_exec_hComMul_of_kernel`) into `hComMulRealEager`.
* Ideal-functionality oracle evaluation lemmas (`runFrom_fHComMul_qIdealParty`,
  `runFrom_fHComMul_qIdealBack`, `runFrom_fHComMul_qIdealHComBack`).
* Exact `0`-error simulation for both-corrupt executions (`eval_exec_hComMul_bothCorrupt`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulSim_polyBounded`: `(hComMulSim cap).PolyBounded 4`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_of_kernel`: exact kernel bridge into
  `hComMulRealEager`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_bothCorrupt`: exact `0`-error simulation when
  `0 ∈ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString

/-! ### Constant call-budget bound (`≤ 4`) for `hComMulSim cap` -/

private theorem qb_qIdealParty (i : Fin 2) (x : HComMulInput) :
    OracleComp.IsQueryBounded (qIdealParty i x) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec HComMulIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inl (i, x)))).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono (by omega)

private theorem qb_qIdealBack (bq : HComMulBackdoor) :
    OracleComp.IsQueryBounded (qIdealBack bq) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec HComMulIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inr bq))).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono (by omega)

private theorem qb_qIdealHComBack (bq : HComAndBackdoor) :
    OracleComp.IsQueryBounded (qIdealHComBack bq) 1 :=
  ((qb_qIdealBack (.hcomAnd bq)).bind (m := 0) fun r => by cases r <;> exact .pure _ _).mono
    (by omega)

private theorem qb_sampleOrDeriveA (K vShift : ℕ) (C : Finset (Fin 2)) (otSt : FixedLenOTState)
    (es ys : List Bool) :
    OracleComp.IsQueryBounded (sampleOrDeriveA K vShift C otSt es ys) 1 := by
  dsimp only [sampleOrDeriveA]
  split_ifs
  · cases otSt.ot.receiverChoice <;> cases otSt.ot.receiverOutput
    all_goals try cases ‹OTOutput (List Bool)›
    all_goals first
      | exact .pure _ _
      | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded K)
  · exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded K)

private theorem qb_simSub0 (c : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimSub0 c C subQ s) 4 := by
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [hComMulSimSub0]
    by_cases hi : i ∈ C
    · simp only [hi, not_true_eq_false, ↓reduceIte]
      cases x <;> dsimp only <;> split_ifs
      all_goals first
        | exact ((qb_qIdealParty i _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => by
            split_ifs <;> exact .pure _ _).mono (by omega)
        | exact .pure _ _
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact .pure _ _
  · dsimp only [hComMulSimSub0]
    cases bq with
    | hcom bq =>
      rcases bq with ⟨sender, cmd⟩
      cases cmd <;> dsimp only <;> (try split_ifs)
      all_goals first
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact .pure _ _
    | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
      dsimp only; split_ifs
      all_goals first
        | exact ((qb_qIdealHComBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact ((qb_qIdealBack _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact .pure _ _

private theorem qb_simSub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimSub1 c κ C subQ s) 4 := by
  rcases subQ with ⟨i, x⟩ | ⟨⟨sp, mId, j⟩, bq⟩
  · dsimp only [hComMulSimSub1]; split_ifs <;> exact .pure _ _
  · cases bq with
    | query | abort => exact .pure _ _
    | deliver =>
      dsimp only [hComMulSimSub1]
      split_ifs
      · cases (s.ot ⟨sp, mId, j⟩).ot.receiverChoice with
        | none => exact .pure _ _
        | some _ =>
          refine OracleComp.IsCostBounded.mono (n := 3) ?_ (by omega)
          refine (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 2) fun _ => ?_
          cases s.chal1Data mId j <;>
            (refine OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_
             · first | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)
                     | exact .pure _ 1
             · cases s.chal2Data mId j <;>
                 exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
                   (by first | exact Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)
                             | exact .pure _ 1) fun _ => .pure _ _)
      · exact .pure _ _

private theorem qb_back_pure {α : Type} (bq : HComMulBackdoor) (f : HComMulBackR → α)
    {n : ℕ} (hn : 1 ≤ n) :
    OracleComp.IsQueryBounded (qIdealBack bq >>= fun r => pure (f r)) n :=
  ((qb_qIdealBack bq).bind (m := 0) fun _ => .pure _ _).mono (by omega)

private theorem qb_hcomBack_if {α : Type} (bq : HComAndBackdoor)
    (cond : Option HComAndOutput → Bool) (t : ProbOracleComp HComMulIdealNetSpec α) (e : α)
    (ht : OracleComp.IsQueryBounded t 3) :
    OracleComp.IsQueryBounded (do
      let oc ← qIdealHComBack bq
      if cond oc then t else pure e) 4 :=
  (qb_qIdealHComBack bq).bind (m := 3) fun _ => by
    split_ifs <;> [exact ht; exact .pure _ _]

private theorem qb_back2_pure {α : Type} (b1 b2 : HComMulBackdoor) (a : α) :
    OracleComp.IsQueryBounded (do
      let _ ← qIdealBack b1
      let _ ← qIdealBack b2
      pure a) 2 :=
  (qb_qIdealBack b1).bind (m := 1) fun _ => qb_back_pure b2 (fun _ => a) le_rfl

private theorem qb_simNet (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulSimState) :
    OracleComp.IsQueryBounded (hComMulSimNetP0 c κ C q s) 4 ∧
      OracleComp.IsQueryBounded (hComMulSimNetP1 c κ C q s) 4 := by
  dsimp only [hComMulSimNetP0, hComMulSimNetP1]
  constructor <;> split <;> cases q <;> dsimp only <;>
    repeat' (first | exact .pure _ _ | exact qb_back_pure _ _ (by omega) | split)
  all_goals first
    | exact ((qb_qIdealBack _).bind (m := 0) fun _ => by
        repeat' (first | exact .pure _ _ | split)).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind (m := 0)
        fun _ => .pure _ _).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (qb_sampleOrDeriveA _ _ _ _ _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (qb_sampleOrDeriveA _ _ _ _ _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | exact qb_hcomBack_if _ _ _ _ (.pure _ _)
    | exact qb_hcomBack_if _ _ _ _ (qb_back_pure _ _ (by omega))
    | exact qb_hcomBack_if _ _ _ _ ((qb_back2_pure _ _ _).mono (by omega))
    | exact qb_hcomBack_if _ _ _ _ ((qb_qIdealParty _ _).bind (m := 2) fun _ =>
        qb_back2_pure _ _ _)
    | exact qb_hcomBack_if _ _ _ _ (((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind
        (m := 0) fun _ => .pure _ _).mono (by omega))

/-- `hComMulSim cap` makes at most `4` calls per activation (constant, independent of `κ` and
`cap`). -/
theorem hComMulSim_polyBounded (cap : ℕ → ℕ) : (hComMulSim cap).PolyBounded 4 := fun κ C => by
  have hev : (4 : Polynomial ℕ).eval κ = 4 := by simp
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact .pure _ _
  · rcases q with q | ⟨j, subQ⟩
    · dsimp only [hComMulSim, StateT.run]
      cases q with
      | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
      | openD _ | commitU _ | finish0 _ =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simNet (cap κ) κ C _ s).1
      | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
      | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simNet (cap κ) κ C _ s).2
      | abortParty mId p =>
        fin_cases p
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (qb_simNet (cap κ) κ C (.abortParty mId 0) s).1
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (qb_simNet (cap κ) κ C (.abortParty mId 1) s).2
    · fin_cases j
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simSub0 (cap κ) C subQ s)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simSub1 (cap κ) κ C subQ s)

/-! ### Kernel bridges, ideal-query step lemmas, and shared probability helpers -/

/-- Exact distributional equality between `hComMulProtocol cap` (with `dummyAdversary`) and
`fHComMul cap` (with `hComMulSim cap`) from an exact state kernel into `hComMulRealEager`. -/
theorem eval_exec_hComMul_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComMulSimState × HComMulState → Prop)
    (μ : HComMulSimState × HComMulState → PMF HComMulRealState)
    (hstep : ∀ q s, Inv s →
      (μ s).bind (fun t => Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)) =
        (Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind
          fun y => (μ y.2).map (y.1, ·))
    (hkeep : ∀ q s, Inv s →
      ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
        Inv y.2)
    (hinit : (hComMulRealEager cap κ C).init.eval =
      (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval.bind μ)
    (hInv0 : ∀ s ∈ (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval.support,
      Inv s)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  rw [eval_exec_hComMul_eq_eager]
  exact Machine.eval_run_eq_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C) Inv μ hstep hkeep hinit hInv0
    (Z κ z)

theorem runFrom_fHComMul_qIdealParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (qIdealParty i x)) sF =
      pure (if i ∈ C then (sF.stepInput i x).1 else none,
        if i ∈ C then (sF.stepInput i x).2 else sF) := by
  dsimp only [qIdealParty, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.liftRightProgram_query,
    Machine.runFrom_query]
  rw [(fHComMul cap).routedStep_eq_corruptRouter κ C (.inl (i, x)) sF]
  by_cases hi : i ∈ C
  · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte, fHComMul, StateT.run]; rfl
  · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]; rfl

theorem runFrom_fHComMul_qIdealBack (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComMulBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (qIdealBack bq)) sF =
      ProbOracleComp.sample (sF.stepBackdoor bq) := by
  dsimp only [qIdealBack, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.liftRightProgram_query,
    Machine.runFrom_query]
  rw [(fHComMul cap).routedStep_eq_corruptRouter κ C (.inr bq) sF]
  dsimp only [IdealFunctionality.routedStep, routeNet, fHComMul, StateT.run, Functor.map,
    StateT.map]
  erw [ProbOracleComp.sample_bind, bind_assoc]
  have hret : (fun x : HComMulBackR × HComMulState =>
      ProbOracleComp.sample (pure (Sum.inr x.1, x.2)) >>=
        fun p : RoutedNetR HComMulOutput HComMulBackR × HComMulState =>
          (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
            (liftNet (match p.1 with | Sum.inr r => pure r | Sum.inl _ => pure .ack)) p.2) =
      fun x => pure (x.1, x.2) := by
    funext ⟨r, st⟩; rfl
  erw [hret]; exact bind_pure _

theorem closeEval_runFrom_liftNet_pure (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (a : α) (sF : HComMulState) :
    Machine.closeEval
      ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (pure a)) sF) =
      PMF.pure (a, sF) := by
  change Machine.closeEval (pure (a, sF)) = _
  exact Machine.closeEval_pure (a, sF)

theorem closeEval_hComMulSim_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr q)).run (sS, sF)) =
      (Machine.closeEval
        ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
          (liftNet (((hComMulSim cap κ C).handle q).run sS)) sF)).map
        fun ((r, sS'), sF') => (r, (sS', sF')) := by
  erw [execMachine_handle_inr, Machine.closeEval_map]

theorem hComMulReal_handle_sub0 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 0 subQ)))).run t =
      let (hyb, hcom, ot) := t
      let (out, hcom') := routedPure C HComAndState.stepInput HComAndState.stepBackdoor subQ hcom
      pure (.inr (.inr ⟨0, out⟩), (hyb, (hcom', ot))) := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inr_inr]
  dsimp only [Functor.map, StateT.map, StateT.run, pkgMultiHybridWrap, hetReplyPkg, Machine.comp,
    Machine.liftRight, StateT.lift]
  erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
  rfl

theorem hComMulReal_handle_sub1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 1 subQ)))).run t =
      let (hyb, hcom, ot) := t
      match subQ with
      | .inl (i, x) =>
        if i ∈ C then
          let (out, ot') := multiOTStepIn i x ot
          pure (.inr (.inr ⟨1, .inl out⟩), (hyb, (hcom, ot')))
        else pure (.inr (.inr ⟨1, .inl none⟩), t)
      | .inr bq =>
        let (out, ot') := multiOTStepBack bq ot
        pure (.inr (.inr ⟨1, .inr out⟩), (hyb, (hcom, ot'))) := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inr_inr]
  dsimp only [Functor.map, StateT.map, StateT.run, pkgMultiHybridWrap, hetReplyPkg, Machine.comp,
    Machine.liftRight, StateT.lift]
  erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C <;> simp only [eagerMulSubRouter, StateT.run, hi, ↓reduceIte] <;> rfl
  · rfl

theorem hComMulReal_handle_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : MulNetQ) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run t =
      (fun ((r, hyb'), sub') => (.inr (.inl r), (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (hComMulNetHandle (cap κ) κ C q t.1)) t.2 := by
  rcases t with ⟨hyb, sub⟩
  rw [corruptRouter_handle_inr_inr]
  change ((Equiv.prodAssoc _ _ _ <$>
    (eagerMulSubRouter cap κ C).runFrom
      (liftHetMultiParty (hComMulNetHandle (cap κ) κ C q hyb >>= fun p => pure (Sum.inl p.1, p.2)))
      (sub : (eagerMulSubRouter cap κ C).State)) >>= fun p => pure (Sum.inr p.1, p.2)) = _
  erw [liftHetMultiParty_bind, Machine.runFrom_bind]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1

theorem hComMulReal_handle_inl_of_notMem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComMulInput) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inl (i, x))).run t =
      (fun ((r, hyb'), sub') => (r, (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (hComMulPartyHandle (cap κ) C i x t.1)) t.2 := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  dsimp only [Machine.comp, pkgMultiHybridWrap, hComMulHybrid, StateT.run]
  rfl

theorem hComMulReal_handle_inr_inl_of_mem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (x : HComMulInput) (t : HComMulRealState) :
    ((hComMulRealEager cap κ C).handle (.inr (.inl (i, x)))).run t =
      pure (.inl none, t) := by
  rcases t with ⟨hyb, hcom, ot⟩
  rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
  dsimp only [Functor.map, StateT.map, StateT.run, hComMulHybrid, pkgMultiHybridWrap,
    hComMulPartyHandle, Machine.comp, Machine.liftRight]
  simp only [hi, ↓reduceIte]
  rfl

theorem runFrom_fHComMul_qIdealBack_hcomAnd (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComAndBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
      (liftNet (qIdealBack (.hcomAnd bq))) sF =
      pure (.hcomAnd (sF.hcomAnd.stepBackdoor bq).1,
        { sF with hcomAnd := (sF.hcomAnd.stepBackdoor bq).2 }) := by
  rw [runFrom_fHComMul_qIdealBack]; rfl

theorem runFrom_fHComMul_qIdealHComBack (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComAndBackdoor) (sF : HComMulState) :
    (corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
      (liftNet (qIdealHComBack bq)) sF =
      pure ((sF.hcomAnd.stepBackdoor bq).1,
        { sF with hcomAnd := (sF.hcomAnd.stepBackdoor bq).2 }) := by
  dsimp only [qIdealHComBack, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind,
    runFrom_fHComMul_qIdealBack_hcomAnd cap κ C bq sF, pure_bind]
  rfl

/-! ### Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

theorem hcomAnd_stepInput_fst_none (i : Fin 2) (h : HComAndState) :
    (∀ id b, (h.stepInput i (.commit id b)).1 = none) ∧
    (∀ ids, (h.stepInput i (.openLin ids)).1 = none) ∧
    (∀ idA idB idD, (h.stepInput i (.proveAnd idA idB idD)).1 = none) := by
  refine ⟨fun id b => ?_, fun ids => ?_, fun idA idB idD => ?_⟩
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  · simp only [HComAndState.stepInput]
    split_ifs <;> rfl

theorem hcomAnd_stepInput_snd_query (i : Fin 2) (h : HComAndState) :
    (∀ id, (h.stepInput i (.queryCommit id)).2 = h) ∧
    (∀ ids, (h.stepInput i (.queryOpen ids)).2 = h) ∧
    (∀ idA idB idD, (h.stepInput i (.queryAnd idA idB idD)).2 = h) := by
  refine ⟨fun id => ?_, fun ids => ?_, fun idA idB idD => ?_⟩
  · simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  · simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  · simp only [HComAndState.stepInput]
    cases h.andSlots (1 - i) idD <;> dsimp only
    split_ifs <;> rfl

theorem hcomAnd_stepBackdoor_fst_none (h : HComAndState) :
    (∀ sender id, (h.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).1 = none) ∧
    (∀ sender ids, (h.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).1 = none) ∧
    (∀ sender, (h.stepBackdoor (.hcom ⟨sender, .abort⟩)).1 = none) ∧
    (∀ sender idD, (h.stepBackdoor (.deliverAnd sender idD)).1 = none) ∧
    (∀ sender idD, (h.stepBackdoor (.abortAnd sender idD)).1 = none) := by
  refine ⟨fun s id => ?_, fun s ids => ?_, fun s => ?_, fun s idD => ?_, fun s idD => ?_⟩
  · simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    split_ifs <;> rfl
  · simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    split_ifs <;> rfl
  · rfl
  · simp only [HComAndState.stepBackdoor]
    split_ifs <;> cases h.andSlots s idD <;> rfl
  · simp only [HComAndState.stepBackdoor]
    cases h.andSlots s idD <;> rfl

theorem hcomAnd_stepBackdoor_snd_query (h : HComAndState) :
    (∀ sender id, (h.stepBackdoor (.hcom ⟨sender, .queryCommit id⟩)).2 = h) ∧
    (∀ sender ids, (h.stepBackdoor (.hcom ⟨sender, .queryOpen ids⟩)).2 = h) ∧
    (∀ sender idD, (h.stepBackdoor (.queryAnd sender idD)).2 = h) := by
  refine ⟨fun s id => ?_, fun s ids => ?_, fun s idD => ?_⟩
  · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  · simp only [HComAndState.stepBackdoor]; cases h.andSlots s idD <;> rfl

private theorem bc_map_pure (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (tag : α × HComMulSimState → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (a : α) (sS' : HComMulSimState) (sF : HComMulState) :
    ((Machine.closeEval ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
        (liftNet (tag <$> (pure (a, sS') : ProbOracleComp HComMulIdealNetSpec _))) sF)).map
      fun ((r, s), f) => (r, (s, f))).bind
        (fun y => (PMF.pure (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))).map (y.1, ·)) =
      PMF.pure ((tag (a, sS')).1, ((tag (a, sS')).2.hyb, ((tag (a, sS')).2.hcom,
        (tag (a, sS')).2.ot))) := by
  erw [map_pure, closeEval_runFrom_liftNet_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]

private theorem bc_sub0_back (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (tag : RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimState →
      RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (bq : HComAndBackdoor) (r : RoutedNetR HComAndOutput (Option HComAndOutput))
    (sS' : HComMulSimState) (sF : HComMulState) :
    ((Machine.closeEval ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
        (liftNet (tag <$> (qIdealBack (.hcomAnd bq) >>= fun _ => pure (r, sS')))) sF)).map
      fun ((o, s), f) => (o, (s, f))).bind
        (fun y => (PMF.pure (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))).map (y.1, ·)) =
      PMF.pure ((tag (r, sS')).1, ((tag (r, sS')).2.hyb, ((tag (r, sS')).2.hcom,
        (tag (r, sS')).2.ot))) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.liftRightProgram_bind,
    Machine.runFrom_bind, runFrom_fHComMul_qIdealBack_hcomAnd, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
  rfl

private theorem bc_sub0_if (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (p : Prop) [Decidable p]
    (tag : RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimState →
      RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (bq : HComAndBackdoor) (r : RoutedNetR HComAndOutput (Option HComAndOutput))
    (sS' : HComMulSimState) (sF : HComMulState) :
    ((Machine.closeEval ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom
        (liftNet (tag <$> (if p then qIdealBack (.hcomAnd bq) >>= fun _ => pure (r, sS')
          else pure (r, sS')))) sF)).map
      fun ((o, s), f) => (o, (s, f))).bind
        (fun y => (PMF.pure (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))).map (y.1, ·)) =
      PMF.pure ((tag (r, sS')).1, ((tag (r, sS')).2.hyb, ((tag (r, sS')).2.hcom,
        (tag (r, sS')).2.ot))) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact bc_sub0_back cap κ C tag bq r sS' sF
  · simp only [hp, ↓reduceIte]
    exact bc_map_pure cap κ C tag r sS' sF

private theorem bothCorrupt_sub0_step (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (hall : ∀ i : Fin 2, i ∈ C) (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle (.inr (.inr (.sub 0 subQ)))).run
        (sS.hyb, (sS.hcom, sS.ot))) =
      (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.sub 0 subQ)))).run (sS, sF))).bind
        fun y => (PMF.pure (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))).map (y.1, ·) := by
  erw [hComMulReal_handle_sub0, closeEval_hComMulSim_inr]
  dsimp only
  rcases subQ with ⟨i, x⟩ | bq
  · rw [routedPure_inl_of_mem _ _ (hall i)]
    dsimp only [hComMulSim, hComMulSimSub0, StateT.run]
    simp only [hall i, hall (1 - i), not_true_eq_false, ↓reduceIte]
    have ⟨hf1, hf2, hf3⟩ := hcomAnd_stepInput_fst_none i sS.hcom
    have ⟨hs1, hs2, hs3⟩ := hcomAnd_stepInput_snd_query i sS.hcom
    cases x with
    | commit _ _ | openLin _ | proveAnd _ _ _ =>
      dsimp only
      split_ifs
      · dsimp only [liftNet]
        erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.liftRightProgram_bind,
          Machine.runFrom_bind, runFrom_fHComMul_qIdealParty cap κ C i _ sF, pure_bind,
          Machine.runFrom_pure, Machine.closeEval_pure, Machine.closeEval_pure,
          PMF.pure_map, PMF.pure_bind, PMF.pure_map]
        simp only [hf1, hf2, hf3]
        rfl
      · erw [Machine.closeEval_pure, bc_map_pure]
        simp only [hf1, hf2, hf3]
        rfl
    | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
      erw [Machine.closeEval_pure, bc_map_pure]
      simp only [hs1, hs2, hs3]
      rfl
  · rw [routedPure_inr]
    dsimp only [hComMulSim, hComMulSimSub0, StateT.run]
    have ⟨hf1, hf2, hf3, hf4, hf5⟩ := hcomAnd_stepBackdoor_fst_none sS.hcom
    have ⟨hs1, hs2, hs3⟩ := hcomAnd_stepBackdoor_snd_query sS.hcom
    cases bq with
    | hcom q =>
      rcases q with ⟨sender, cmd⟩
      cases cmd with
      | queryCommit _ | queryOpen _ =>
        simp only [hall sender, not_true_eq_false]
        erw [Machine.closeEval_pure, bc_map_pure]
        simp only [hs1, hs2]
        rfl
      | deliverCommit _ | deliverOpen _ =>
        erw [Machine.closeEval_pure, bc_sub0_if]
        simp only [hf1, hf2]
        rfl
      | abort =>
        erw [Machine.closeEval_pure, bc_sub0_back]
        simp only [hf3]
        rfl
    | queryAnd sender _ =>
      simp only [hall sender, not_true_eq_false]
      erw [Machine.closeEval_pure, bc_map_pure]
      simp only [hs3]
      rfl
    | deliverAnd _ _ | abortAnd _ _ =>
      erw [Machine.closeEval_pure, bc_sub0_if]
      simp only [hf4, hf5]
      rfl

private theorem bothCorrupt_outer_step (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (q : MulNetQ)
    (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval
      (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run
        (sS.hyb, (sS.hcom, sS.ot))) =
      (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.outer q)))).run (sS, sF))).bind
        fun y => (PMF.pure (y.2.1.hyb, (y.2.1.hcom, y.2.1.ot))).map (y.1, ·) := by
  erw [hComMulReal_handle_outer, closeEval_hComMulSim_inr]
  cases q with
  | abortParty _ p =>
    fin_cases p <;>
      simp only [hComMulNetHandle, hComMulNetP0, hComMulNetP1, hComMulSim, hComMulSimNetP0,
        hComMulSimNetP1, StateT.run, h0, h1, ↓reduceIte] <;>
      erw [Machine.closeEval_pure, bc_map_pure] <;> rfl
  | _ =>
    simp only [hComMulNetHandle, hComMulNetP0, hComMulNetP1, hComMulSim, hComMulSimNetP0,
      hComMulSimNetP1, StateT.run, h0, h1, ↓reduceIte]
    erw [Machine.closeEval_pure, bc_map_pure]
    rfl

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_hComMul_bothCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  have hall : ∀ i : Fin 2, i ∈ C := fun i => by fin_cases i <;> assumption
  refine eval_exec_hComMul_of_kernel cap κ C (fun _ => True)
    (fun s => PMF.pure (s.1.hyb, (s.1.hcom, s.1.ot)))
    (fun q ⟨sS, sF⟩ _ => ?_) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) Z z
  · erw [PMF.pure_bind]
    rcases q with ⟨i, _⟩ | ⟨i, _⟩ | q | ⟨j, subQ⟩
    · erw [corruptRouter_handle_inl_of_mem C _ (hall i),
        closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSim cap) κ (hall i),
        Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      rfl
    · erw [hComMulReal_handle_inr_inl_of_mem cap κ (hall i), closeEval_hComMulSim_inr,
        closeEval_runFrom_liftNet_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      rfl
    · exact bothCorrupt_outer_step cap κ h0 h1 q sS sF
    · fin_cases j
      · exact bothCorrupt_sub0_step cap κ hall subQ sS sF
      · erw [hComMulReal_handle_sub1, closeEval_hComMulSim_inr]
        dsimp only [hComMulSim, hComMulSimSub1, StateT.run]
        rcases subQ with ⟨i, _⟩ | ⟨⟨_, _, _⟩, _ | _ | _⟩ <;>
          simp only [hall _, not_true_eq_false, ↓reduceIte] <;>
          erw [Machine.closeEval_pure, bc_map_pure] <;> rfl
  · change (ProbComp.eval _ : PMF HComMulRealState) = _
    simp [hComMulRealEager, execMachine, hComMulHybrid, pkgMultiHybridWrap, eagerMulSubRouter,
      hComMulSim, HComMulSimState.init, fHComMul, IdealFunctionality.toProtocol, mulExtCap,
      Machine.comp, corruptRouter, liftAdversary, Machine.liftRight]

end Cslib.Crypto.Protocols.UC
