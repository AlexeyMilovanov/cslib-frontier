/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Lookup
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.Common
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsOverwrite
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsGuards
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsFresh
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map

/-!
# Fast-Mode Guarded Insertion / Overwrite (`fastInsertGenProg`)

Worst-case `O_c(1)` guarded insertion and overwrite program refining `fastInsert` and leaving
memory untouched whenever any fast-mode guard rejects.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fastInsertGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open WordEncoding.Map (fst snd comp pair)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

private theorem mkWhpParams_fst_large {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
  simp [mkWhpParams, Nat.not_lt.mpr henv.2.2.2.1]

private theorem validFastState_bufOld_exists {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (hle3 : fs.rebStage ≤ 3) :
    ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap := by
  obtain ⟨_, _, oldMap, hv_old, _⟩ := ite_eq_left hle3 ▸ hv.bufOld_valid
  exact ⟨oldMap, hv_old⟩

private theorem bind_read_post {α : Type} {c U V w n_max base C₀ C B r : ℕ}
    {S : Memory.State → Prop} {s : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog ℕ} {a : α}
    (hp_st : (Memory.spec 0).clientState s p = s)
    (hp_res : (Memory.spec 0).clientResult s p = a)
    (hp_mc : memoryCost p s ≤ C)
    (hp_vp : ValidProg w (base + largeSpaceWhp c U V w n_max) s p)
    (hk : C₀ + C + memoryCost (k a) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (k a) ∧
      ((Memory.spec 0).clientResult s (k a) = r ∧
        S ((Memory.spec 0).clientState s (k a)))) :
    C₀ + memoryCost (p >>= k) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (p >>= k) ∧
      ((Memory.spec 0).clientResult s (p >>= k) = r ∧
        S ((Memory.spec 0).clientState s (p >>= k))) := by
  obtain ⟨hst, hres, hcost, hvp⟩ := bind_of_readOnly hp_st hp_res hp_vp ℕ k
  rw [hst, hres, hcost, hvp, ← Nat.add_assoc]
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add_left hp_mc _) _).trans hk.1, hk.2⟩

private theorem pure_zero_opt {c U V w n_max base C₀ B : ℕ}
    {s : Memory.State} (hB : C₀ ≤ B) :
    C₀ + memoryCost (pure 0 : Memory.Prog ℕ) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (pure 0) ∧
      ((Memory.spec 0).clientResult s (pure 0) = 0 ∧
        (Memory.spec 0).clientState s (pure 0) = s) := by
  simp only [memoryCost_pure, Nat.add_zero]
  exact ⟨hB, validProg_pure 0, rfl, rfl⟩

/-- Post-`rKey`-guard step: compute `(hasFpCollision, (fp, lIdx))`, check Guard 3, and commit. -/
@[irreducible] private def insAfterRKeyGenProg :
    (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((((wp, base), (b, X)), (q_val, v_val)), (u_val, rKey)) => do
    let z1 ← pure 1
    let cfp ← insReadFpLiveGenProg ((wp, base), (b, u_val))
    let ok3 ← insCheckFpCapOptGenProg (((wp.1, base), cfp.1), rKey)
    if ok3 = z1 then
      insCommitFreshGenProg ((((wp, base), (b, X)), (q_val, v_val)), (cfp.1, (rKey, cfp.2)))
    else
      pure 0

private theorem realizes_insAfterRKeyGen :
    Realizes .exact insAfterRKeyGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((((wp, base), (b, X)), (q_val, v_val)), (u_val, _)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          u_val < U ∧
          b < numBucketsWhp n_max ∧
          X = fs.bktCount b ∧
          X < totalLocalCoordsWhp n_max ∧
          (capFrontWhp n_max ≤ X → 0 < fs.poolFreeTop) ∧
          q_val < 2 ^ quotBitsWhp U n_max ∧
          v_val < V)
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)
  let wD1 : WordEncoding.Map (Prod.fst : D × ℕ → D) := fst
  let w2 := (fst.comp (fst.comp (fst.comp wD1))).pair
    ((fst.comp (snd.comp (fst.comp (fst.comp wD1)))).pair (fst.comp (snd.comp wD1)))
  let wD2 : WordEncoding.Map (fun x : (D × ℕ) × (ℕ × (ℕ × ℕ)) => x.1.1) := fst.comp fst
  let wWpb2 := fst.comp (fst.comp (fst.comp wD2))
  let w3 := (((fst.comp (fst.comp wWpb2)).pair (snd.comp wWpb2)).pair
    (fst.comp snd)).pair (snd.comp (snd.comp wD2))
  let wD3 : WordEncoding.Map (fun x : ((D × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.1.1) :=
    fst.comp (fst.comp fst)
  let wCfp3 : WordEncoding.Map (fun x : ((D × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.2) := snd.comp fst
  let wCommit := (fst.comp wD3).pair
    ((fst.comp wCfp3).pair ((snd.comp (snd.comp wD3)).pair (snd.comp wCfp3)))
  let wOk : WordEncoding.Map (Prod.snd : ((D × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ → ℕ) := snd
  have hcomp := Realizes.bindConst 1 ((w2.realizes realizes_insReadFpLiveGen).bind₀
    ((w3.realizes realizes_insCheckFpCapOptGen).bind₀
      (Realizes.branchEq wOk (snd.comp (fst.comp fst))
        (wCommit.realizes realizes_insCommitFreshGen) (Realizes.pureConst 0))))
  refine (hcomp.congr fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ =>
    (insAfterRKeyGenProg.eq_1 ..).symm).consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, ⟨b, X⟩⟩, ⟨q_val, v_val⟩⟩, ⟨u_val, rKey⟩⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu,
    hb, rfl, hX_tl, hpos_fn, hq_lt, hv_v⟩ := h
  obtain rfl := henv.2.2.1
  have hcp_eq := mkWhpParams_fst_large henv
  obtain ⟨_, _, curMap, hv_cur, _⟩ := hv.bufCur_valid
  obtain ⟨liveMap, hv_live, _⟩ := hv.live_valid b hb
  have hlic := liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb)
  have hlr_lt := (hv.roles_valid b hb).1
  obtain ⟨hrf_st, hrf_res, _, _⟩ :=
    insReadFpLiveGenProg_spec ⟨u_val, hu⟩ henv hseed hrep hb hlr_lt hlic hv_live (s := s)
  set hasFpCollision :=
    (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices (fs.liveSliceIdx b)) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) ⟨u_val, hu⟩)).isSome
  obtain ⟨hck_st, _, _, _⟩ :=
    insCheckFpCapOptGenProg_spec hasFpCollision henv hv.curEp_or hv_cur hrep (rKey := rKey)
      (s := s)
  refine ⟨henv.fits_const (by decide), ?_, ?_, ?_⟩
  · exact ⟨c, U, V, w, n_max, θ, fs, liveMap, henv, rfl, hseed, hrep, hb, hlr_lt, hlic, hv_live⟩
  · simp only [hcp_eq, hrf_st]
    exact ⟨c, U, V, w, n_max, fs, curMap, henv, rfl, hrep, hv.curEp_or, hv_cur⟩
  · simp only [hcp_eq, hrf_st, hrf_res, hck_st]
    exact ⟨fun _ => ⟨c, U, V, w, n_max, θ, fs, dict, hasFpCollision, henv, rfl, hseed, hrep, hv,
        hb, rfl, hX_tl, hpos_fn, hq_lt, hv_v, rfl, rfl, fpOfSalt_lt θ.fp _ ⟨u_val, hu⟩⟩,
      fun _ => Nat.two_pow_pos w⟩

/-- Evaluate `fpReducedKeyOpt` from `(wp, base, u_val)`. -/
@[irreducible] private def insEvalRKeyGenProg :
    (WhpParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((wp, base), u_val) => do
    let hrt ← mkHashRtGenProg (wp, base)
    fpReducedKeyOptRtProg (hrt, u_val)

private theorem realizes_insEvalRKeyGen :
    Realizes .exact insEvalRKeyGenProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((wp, base), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem)
      (fun _ _ => 0) := by
  let w1 : WordEncoding.Map (Prod.fst : (WhpParams × ℕ) × ℕ → WhpParams × ℕ) := fst
  let w2 : WordEncoding.Map (fun x : ((WhpParams × ℕ) × ℕ) × HashRt => (x.2, x.1.2)) :=
    snd.pair (snd.comp fst)
  have hcomp := (w1.realizes realizes_mkHashRtGen).bind₀ (w2.realizes realizes_fpReducedKeyOptRt)
  refine (hcomp.congr fun ⟨⟨_, _⟩, _⟩ => (insEvalRKeyGenProg.eq_1 ..).symm).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨wp, base⟩, u_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, henv, rfl, hseed⟩ := h
  obtain rfl := henv.2.2.1
  obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) henv.2.2.2.1 s
  refine ⟨trivial, ?_⟩
  dsimp only
  rw [hmh_st, hmh_res]
  exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩

private theorem insEvalRKeyGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := insEvalRKeyGenProg ((mkWhpParams c U V w n_max, base), u.val)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = fpReducedKey c U n_max θ.fp u ∧
    memoryCost prog s ≤ 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hmh_st, hmh_res, hmh_mc, hmh_vp⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) henv.2.2.2.1 s
  obtain ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ :=
    fpReducedKeyOptRtProg_spec (kv := u.val) henv hseed (s := s)
  simp only [u.isLt, ↓reduceDIte] at hrk_res
  dsimp only
  unfold insEvalRKeyGenProg
  refine ⟨by rw [clientState_bind, hmh_st, hmh_res, hrk_st],
    by rw [clientResult_bind, hmh_st, hmh_res, hrk_res], ?_,
    validProg_bind hmh_vp (hmh_st.symm ▸ hmh_res.symm ▸ hrk_vp)⟩
  simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hmh_st, hmh_res, hmh_mc, Nat.zero_add]
  exact hrk_mc

/-- Post-cap-guard step: compute `rKey`, check Guard 2, and delegate to `insAfterRKeyGenProg`. -/
@[irreducible] private def insAfterCapGenProg :
    (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((((wp, base), (b, X)), (q_val, v_val)), u_val) => do
    let z1 ← pure 1
    let rKey ← insEvalRKeyGenProg ((wp, base), u_val)
    let ok2 ← insCheckRKeyGuardsGenProg ((wp.1, base), rKey)
    if ok2 = z1 then
      insAfterRKeyGenProg ((((wp, base), (b, X)), (q_val, v_val)), (u_val, rKey))
    else
      pure 0

private theorem realizes_insAfterCapGen :
    Realizes .exact insAfterCapGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((((wp, base), (b, X)), (q_val, v_val)), u_val) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          u_val < U ∧
          b < numBucketsWhp n_max ∧
          X = fs.bktCount b ∧
          X < totalLocalCoordsWhp n_max ∧
          (capFrontWhp n_max ≤ X → 0 < fs.poolFreeTop) ∧
          q_val < 2 ^ quotBitsWhp U n_max ∧
          v_val < V)
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ
  let wD1 : WordEncoding.Map (Prod.fst : D × ℕ → D) := fst
  let w2 := (fst.comp (fst.comp (fst.comp wD1))).pair (snd.comp wD1)
  let wD2 : WordEncoding.Map (fun x : (D × ℕ) × ℕ => x.1.1) := fst.comp fst
  let wWpb2 := fst.comp (fst.comp (fst.comp wD2))
  let w3 := ((fst.comp (fst.comp wWpb2)).pair (snd.comp wWpb2)).pair snd
  let wD3 : WordEncoding.Map (fun x : ((D × ℕ) × ℕ) × ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  let wAfter := (fst.comp wD3).pair ((snd.comp wD3).pair (snd.comp fst))
  let wOk : WordEncoding.Map (Prod.snd : ((D × ℕ) × ℕ) × ℕ → ℕ) := snd
  have hcomp := Realizes.bindConst 1 ((w2.realizes realizes_insEvalRKeyGen).bind₀
    ((w3.realizes realizes_insCheckRKeyGuardsGen).bind₀
      (Realizes.branchEq wOk (snd.comp (fst.comp fst))
        (wAfter.realizes realizes_insAfterRKeyGen) (Realizes.pureConst 0))))
  refine (hcomp.congr fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, _⟩ =>
    (insAfterCapGenProg.eq_1 ..).symm).consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, ⟨b, X⟩⟩, ⟨q_val, v_val⟩⟩, u_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu,
    hb, rfl, hX_tl, hpos_fn, hq_lt, hv_v⟩ := h
  obtain rfl := henv.2.2.1
  have hcp_eq := mkWhpParams_fst_large henv
  obtain ⟨_, _, curMap, hv_cur, _⟩ := hv.bufCur_valid
  obtain ⟨her_st, her_res, _, _⟩ := insEvalRKeyGenProg_spec ⟨u_val, hu⟩ henv hseed (s := s)
  obtain ⟨hcg_st, _, _, _⟩ :=
    insCheckRKeyGuardsGenProg_spec henv hv.curEp_or hv_cur (validFastState_bufOld_exists hv) hrep
      (rKey := fpReducedKey c U n_max θ.fp ⟨u_val, hu⟩) (s := s)
  refine ⟨henv.fits_const (by decide), ?_, ?_, ?_⟩
  · exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
  · simp only [hcp_eq, her_st]
    exact ⟨c, U, V, w, n_max, fs, curMap, henv, rfl, hrep, hv.curEp_or, hv_cur,
      validFastState_bufOld_exists hv⟩
  · simp only [hcp_eq, her_st, her_res, hcg_st]
    exact ⟨fun _ => ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu,
        hb, rfl, hX_tl, hpos_fn, hq_lt, hv_v⟩,
      fun _ => Nat.two_pow_pos w⟩

/-- Miss branch of `fastInsert`: check Guard 1 and delegate to `insAfterCapGenProg`. -/
@[irreducible] private def fastInsertMissGenProg :
    (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((wp, base), (b, q_val)), u_val), v_val) => do
    let z1 ← pure 1
    let cpRes ← insCheckCapPoolGenProg ((wp.1, base), b)
    if cpRes.1 = z1 then
      insAfterCapGenProg ((((wp, base), (b, cpRes.2)), (q_val, v_val)), u_val)
    else
      pure 0

private theorem realizes_fastInsertMissGen :
    Realizes .exact fastInsertMissGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((((wp, base), (b, q_val)), u_val), v_val) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          u_val < U ∧
          b < numBucketsWhp n_max ∧
          q_val < 2 ^ quotBitsWhp U n_max ∧
          v_val < V)
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ
  let wD1 : WordEncoding.Map (Prod.fst : D × ℕ → D) := fst
  let wWpb1 := fst.comp (fst.comp (fst.comp wD1))
  let w2 := ((fst.comp (fst.comp wWpb1)).pair (snd.comp wWpb1)).pair
    (fst.comp (snd.comp (fst.comp (fst.comp wD1))))
  let wD2 : WordEncoding.Map (fun x : (D × ℕ) × (ℕ × ℕ) => x.1.1) := fst.comp fst
  let wBq2 := snd.comp (fst.comp (fst.comp wD2))
  let wCap :=
    (((fst.comp (fst.comp (fst.comp wD2))).pair ((fst.comp wBq2).pair (snd.comp snd))).pair
      ((snd.comp wBq2).pair (snd.comp wD2))).pair (snd.comp (fst.comp wD2))
  let wOk : WordEncoding.Map (fun x : (D × ℕ) × (ℕ × ℕ) => x.2.1) := fst.comp snd
  have hcomp := Realizes.bindConst 1 ((w2.realizes realizes_insCheckCapPoolGen).bind₀
    (Realizes.branchEq wOk (snd.comp fst)
      (wCap.realizes realizes_insAfterCapGen) (Realizes.pureConst 0)))
  refine (hcomp.congr fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _⟩ =>
    (fastInsertMissGenProg.eq_1 ..).symm).consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, ⟨b, q_val⟩⟩, u_val⟩, v_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu,
    hb, hq_lt, hv_v⟩ := h
  obtain rfl := henv.2.2.1
  have hcp_eq := mkWhpParams_fst_large henv
  obtain ⟨hcp_st, hcp_res, _, _⟩ := insCheckCapPoolGenProg_spec henv hb hrep (s := s)
  refine ⟨henv.fits_const (by decide), ?_, ?_⟩
  · simp only [hcp_eq, wp_large_M henv.2.2.2.1]
    exact ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩
  · simp only [hcp_eq, hcp_st, hcp_res]
    refine ⟨fun hhit => ?_, fun _ => Nat.two_pow_pos w⟩
    by_cases hbad1 : totalLocalCoordsWhp n_max ≤ fs.bktCount b ∨
        (capFrontWhp n_max ≤ fs.bktCount b ∧ fs.poolFreeTop = 0)
    · simp only [hbad1, ↓reduceIte, zero_ne_one] at hhit
    · simp only [hbad1, ↓reduceIte]
      exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu, hb,
        rfl, by omega, fun hcf => by omega, hq_lt, hv_v⟩

private theorem fastInsertMissGenProg_spec {c U V w n_max base b q_val v_val : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max)
    (hq_lt : q_val < 2 ^ quotBitsWhp U n_max)
    (hv_v : v_val < V) :
    let prog := fastInsertMissGenProg
      ((((mkWhpParams c U V w n_max, base), (b, q_val)), u.val), v_val)
    let s' := (Memory.spec 0).clientState s prog
    let X := fs.bktCount b
    let cf := capFrontWhp n_max
    let rKey := fpReducedKey c U n_max θ.fp u
    let fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
    let lIdx := fs.liveSliceIdx b
    let hasFpCollision :=
      (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices lIdx) fp).isSome
    let missOpt : Option FastState :=
      if totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0) then
        none
      else if (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome ∨
          (fs.rebStage ≤ 3 ∧
            (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome) then
        none
      else if hasFpCollision ∧
          !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey ∧
          2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then
        none
      else
        some (overmarsStep c U n_max θ b
          (fastInsertFresh c n_max b X q_val v_val rKey fp lIdx hasFpCollision
        (fastInsertAlloc n_max b X fs)))
    memoryCost prog s ≤ 26 * cTabWhp c + 33 * hashEvalCostWhp c + 42082 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    match missOpt with
    | some fs' =>
      (Memory.spec 0).clientResult s prog = 1 ∧
      FastStateStep base c U V w n_max θ fs' s s'
    | none =>
      (Memory.spec 0).clientResult s prog = 0 ∧ s' = s := by
  have hwp1 := mkWhpParams_fst_large henv
  dsimp only
  rw [fastInsertMissGenProg.eq_1]
  set X := fs.bktCount b
  set cf := capFrontWhp n_max
  set rKey := fpReducedKey c U n_max θ.fp u
  set fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
  set lIdx := fs.liveSliceIdx b
  set hasFpCollision :=
    (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices lIdx) fp).isSome
  obtain ⟨hcp_st, hcp_res, hcp_mc, hcp_vp⟩ :=
    insCheckCapPoolGenProg_spec henv hb hrep (s := s)
  rw [← Nat.zero_add (memoryCost _ s), hwp1]
  simp only [pure_bind]
  by_cases hbad1 : totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0)
  · rw [ite_eq_left hbad1] at hcp_res ⊢
    refine bind_read_post (S := (· = s)) hcp_st hcp_res hcp_mc hcp_vp ?_
    simpa only [zero_ne_one, ↓reduceIte] using pure_zero_opt (by omega)
  · rw [ite_eq_right hbad1] at hcp_res ⊢
    have toMatch {opt : Option FastState} {q : Memory.Prog ℕ} :
        ((Memory.spec 0).clientResult s q = opt.elim 0 (fun _ => 1) ∧
          opt.elim (· = s) (FastStateStep base c U V w n_max θ · s)
            ((Memory.spec 0).clientState s q)) →
        match opt with
        | some fs' => (Memory.spec 0).clientResult s q = 1 ∧
            FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s q)
        | none => (Memory.spec 0).clientResult s q = 0 ∧ (Memory.spec 0).clientState s q = s := by
      cases opt <;> exact id
    refine And.imp_right (And.imp_right toMatch) ?_
    obtain ⟨_, _, curMap, hv_cur, _⟩ := hv.bufCur_valid
    obtain ⟨her_st, her_res, her_mc, her_vp⟩ := insEvalRKeyGenProg_spec u henv hseed (s := s)
    obtain ⟨hcg_st, hcg_res, hcg_mc, hcg_vp⟩ :=
      insCheckRKeyGuardsGenProg_spec henv hv.curEp_or hv_cur (validFastState_bufOld_exists hv) hrep
        (rKey := rKey) (s := s)
    refine bind_read_post hcp_st hcp_res hcp_mc hcp_vp ?_
    simp only [↓reduceIte, insAfterCapGenProg.eq_1, hwp1, pure_bind]
    refine bind_read_post her_st her_res her_mc her_vp
      (bind_read_post hcg_st hcg_res hcg_mc hcg_vp ?_)
    by_cases hbad2 : (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome ∨
        (fs.rebStage ≤ 3 ∧
          (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome)
    · rw [ite_eq_left hbad2, ite_eq_left hbad2]
      simpa only [zero_ne_one, ↓reduceIte, Option.elim_none] using pure_zero_opt (by omega)
    · simp only [ite_eq_right hbad2, ↓reduceIte, insAfterRKeyGenProg.eq_1, hwp1, pure_bind]
      obtain ⟨liveMap, hv_live, _⟩ := hv.live_valid b hb
      obtain ⟨hrf_st, hrf_res, hrf_mc, hrf_vp⟩ := insReadFpLiveGenProg_spec u henv hseed hrep hb
        (hv.roles_valid b hb).1 (liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb))
        hv_live (s := s)
      obtain ⟨hck_st, hck_res, hck_mc, hck_vp⟩ :=
        insCheckFpCapOptGenProg_spec hasFpCollision henv hv.curEp_or hv_cur hrep
          (rKey := rKey) (s := s)
      refine bind_read_post hrf_st hrf_res hrf_mc hrf_vp
        (bind_read_post hck_st hck_res hck_mc hck_vp ?_)
      by_cases hbad3 : hasFpCollision ∧
          !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey ∧
          2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc
      · rw [ite_eq_left hbad3, ite_eq_left hbad3]
        simpa only [zero_ne_one, ↓reduceIte, Option.elim_none] using pure_zero_opt (by omega)
      · simp only [ite_eq_right hbad3, ↓reduceIte, Option.elim_some]
        obtain ⟨hcm_res, hcm_mc, hcm_vp, hcm_step⟩ :=
          insCommitFreshGenProg_spec hasFpCollision henv hseed hrep hv hb (by omega)
            (fun _ => by omega) hq_lt hv_v (fpOfSalt_lt θ.fp _ u) (rKey := rKey) (s := s)
        exact ⟨by dsimp only [X, rKey, fp, lIdx, hasFpCollision] at hcm_mc ⊢; omega,
          hcm_vp, hcm_res, hcm_step⟩

/-- Body of `fastInsertGenProg` after Feistel split (`d = ((((wp, base), bq), u_val), v_val)`). -/
@[irreducible] private def fastInsertBodyGenProg :
    (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((wp, base), bq), u_val), v_val) => do
    let z1 ← pure 1
    let fl ← fastFindLocBqGenProg (((wp, base), bq), u_val)
    if fl.1 = z1 then
      fastInsertOverwriteGenProg (((wp, base), (bq.1, fl.2)), v_val)
    else
      fastInsertMissGenProg ((((wp, base), bq), u_val), v_val)

private theorem realizes_fastInsertBodyGen :
    Realizes .exact fastInsertBodyGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((((wp, base), bq), u_val), v_val) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          u_val < U ∧
          v_val < V ∧
          bq = (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val,
                keyQuotient (bWhp n_max) u_val))
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ
  let w2 : WordEncoding.Map (fun x : D × ℕ => x.1.1) := fst.comp fst
  let wD2 : WordEncoding.Map (fun x : (D × ℕ) × (ℕ × ℕ) => x.1.1) := fst.comp fst
  let wOv := ((fst.comp (fst.comp (fst.comp wD2))).pair
    ((fst.comp (snd.comp (fst.comp (fst.comp wD2)))).pair (snd.comp snd))).pair (snd.comp wD2)
  let wOk : WordEncoding.Map (fun x : (D × ℕ) × (ℕ × ℕ) => x.2.1) := fst.comp snd
  have hcomp := Realizes.bindConst 1 ((w2.realizes realizes_fastFindLocBqGen).bind₀
    (Realizes.branchEq wOk (snd.comp fst)
      (wOv.realizes realizes_fastInsertOverwriteGen) (wD2.realizes realizes_fastInsertMissGen)))
  refine (hcomp.congr fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ =>
    (fastInsertBodyGenProg.eq_1 ..).symm).consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, ⟨b, q_val⟩⟩, u_val⟩, v_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu, hv_v, hbq⟩ := h
  obtain rfl := henv.2.2.1
  rcases Prod.mk.inj hbq with ⟨rfl, rfl⟩
  have hb : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val < numBucketsWhp n_max :=
    feistelBucket_lt _ _ _
  obtain ⟨hfl_st, hfl_res, _, _⟩ :=
    fastFindLocBqGenProg_spec henv hseed hrep hv ⟨u_val, hu⟩ (s := s)
  refine ⟨henv.fits_const (by decide), ?_, ?_⟩
  · simp only [mkWhpParams_fst_large henv, wp_large_M henv.2.2.2.1]
    exact ⟨⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩, hb⟩
  · simp only [hfl_st]
    refine ⟨fun hhit => ?_, fun _ =>
      ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu, hb,
        keyQuotient_lt_pow_quotBits ⟨u_val, hu⟩, hv_v⟩⟩
    have hspec := hv.fastFindLoc_spec ⟨u_val, hu⟩
    cases hfind : fastFindLoc c U n_max θ fs ⟨u_val, hu⟩ with
    | none =>
      rw [hfind] at hfl_res
      exact absurd (hfl_res ▸ hhit) zero_ne_one
    | some loc =>
      rw [hfind] at hfl_res hspec
      rw [hfl_res]
      exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hb, hspec.1, hv_v⟩

/-- Fast-mode guarded insertion / overwrite `fastInsertGenProg`
(`d = (((wp, base), u_val), v_val)`), returning `1` when `fastInsert` succeeds (`FastStateStep`)
and `0` without mutating memory when any fast-mode guard fires. -/
@[irreducible] def fastInsertGenProg : ((WhpParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((wp, base), u_val), v_val) => do
    let hrt ← mkHashRtGenProg (wp, base)
    let bq ← feistelSplitRtProg (hrt, u_val)
    fastInsertBodyGenProg ((((wp, base), bq), u_val), v_val)

theorem realizes_fastInsertGen :
    Realizes .exact fastInsertGenProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((wp, base), u_val), v_val) s =>
        ValidFastMemPre w wp base s ∧ u_val < wpU wp.1 ∧ v_val < wpV wp.1)
      (fun _ _ => 0) := by
  let D := ((WhpParams × ℕ) × ℕ) × ℕ
  let w1 : WordEncoding.Map (fun d : D => d.1.1) := fst.comp fst
  let w2 : WordEncoding.Map (fun x : D × HashRt => (x.2, x.1.1.2)) :=
    snd.pair (snd.comp (fst.comp fst))
  let wD2 : WordEncoding.Map (fun x : (D × HashRt) × (ℕ × ℕ) => x.1.1) := fst.comp fst
  let w3 :=
    (((fst.comp (fst.comp wD2)).pair snd).pair (snd.comp (fst.comp wD2))).pair (snd.comp wD2)
  have hcomp := (w1.realizes realizes_mkHashRtGen).bind₀
    ((w2.realizes realizes_feistelSplitRt).bind₀ (w3.realizes realizes_fastInsertBodyGen))
  refine (hcomp.congr fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => (fastInsertGenProg.eq_1 ..).symm).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨wp, base⟩, u_val⟩, v_val⟩
  obtain ⟨⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩, hu_wp, hv_wp⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq := mkWhpParams_fst_large henv
  have hu : u_val < U := by rwa [hcp_eq, wp_large_U hth] at hu_wp
  have hv_v : v_val < V := by rwa [hcp_eq, wp_large_V hth] at hv_wp
  obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hfs_st, hfs_res, _, _⟩ :=
    feistelSplitRtProg_spec (u_val := u_val) henv hseed (s := s)
  refine ⟨trivial, ?_, ?_⟩
  · dsimp only
    rw [hmh_st, hmh_res]
    exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
  · dsimp only
    rw [hmh_st, hmh_res, hfs_st, hfs_res]
    exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu, hv_v, rfl⟩

theorem fastInsertGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {v_val : ℕ} (hv_v : v_val < V) :
    let prog := fastInsertGenProg (((mkWhpParams c U V w n_max, base), u.val), v_val)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 30 * cTabWhp c + 35 * hashEvalCostWhp c + 42386 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    match fastInsert c U n_max θ fs u v_val with
    | some fs' =>
      (Memory.spec 0).clientResult s prog = 1 ∧
      FastStateStep base c U V w n_max θ fs' s s'
    | none =>
      (Memory.spec 0).clientResult s prog = 0 ∧ s' = s := by
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  set q_val := keyQuotient (bWhp n_max) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  obtain ⟨hmh_st, hmh_res, hmh_mc, hmh_vp⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) henv.2.2.2.1 s
  obtain ⟨hfs_st, hfs_res, hfs_mc, hfs_vp⟩ :=
    feistelSplitRtProg_spec (u_val := u.val) henv hseed (s := s)
  obtain ⟨hfl_st, hfl_res, hfl_mc, hfl_vp⟩ :=
    fastFindLocBqGenProg_spec henv hseed hrep hv u (s := s)
  have hspec := hv.fastFindLoc_spec u
  dsimp only
  let prog := fastInsertGenProg (((mkWhpParams c U V w n_max, base), u.val), v_val)
  set opt := fastInsert c U n_max θ fs u v_val with hopt
  rw [← Nat.zero_add (memoryCost _ s)]
  refine And.imp_right (And.imp_right fun h : (Memory.spec 0).clientResult s prog =
      opt.elim 0 (fun _ => 1) ∧ opt.elim (· = s) (FastStateStep base c U V w n_max θ · s)
      ((Memory.spec 0).clientState s prog) => by
        rcases ho : opt with _ | fs' <;>
          simpa only [ho, Option.elim_none, Option.elim_some] using h) ?_
  dsimp only [prog]
  unfold fastInsertGenProg
  refine bind_read_post hmh_st hmh_res hmh_mc.le hmh_vp
    (bind_read_post hfs_st hfs_res hfs_mc hfs_vp ?_)
  simp only [fastInsertBodyGenProg, pure_bind]
  refine bind_read_post hfl_st hfl_res hfl_mc hfl_vp ?_
  cases hfind : fastFindLoc c U n_max θ fs u with
  | some loc =>
    rw [hopt, fastInsert]
    rw [hfind] at hfl_res hspec ⊢
    simp only [↓reduceIte, Option.elim_some]
    obtain ⟨hov_res, hov_mc, hov_vp, hov_step⟩ :=
      fastInsertOverwriteGenProg_spec henv hseed hrep hv hb hspec.1 hv_v (v_val := v_val) (s := s)
    dsimp only [b, q_val] at hov_mc ⊢
    exact ⟨by omega, hov_vp, hov_res, hov_step⟩
  | none =>
    unfold fastInsert at hopt
    rw [hfind] at hfl_res hopt
    simp only [zero_ne_one, ↓reduceIte]
    obtain ⟨hms_mc, hms_vp, hms_match⟩ := fastInsertMissGenProg_spec u henv hseed hrep hv hb
      (keyQuotient_lt_pow_quotBits u) hv_v (v_val := v_val) (s := s)
    dsimp only [b, q_val] at hms_mc hms_vp hms_match hopt
    rw [← hopt] at hms_match
    rcases ho : opt with _ | fs' <;>
      simp only [ho, Option.elim_none, Option.elim_some] at hms_match ⊢ <;>
      exact ⟨by omega, hms_vp, hms_match⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
