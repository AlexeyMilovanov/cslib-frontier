/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner.Realization
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.ParamsInit
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# `RuntimeReducedKWise` Instantiation of the Shared Horner Engine

Specializes the shared trinomial-field Horner engine (`Horner.Contract` and `Horner.Realization`)
to plain-word memory and the word-packed `ReducedKWise` carryless-multiplication table, producing
`hornerStepGenProg`, its `RealizesBounded .exact` certificate (`realizesBounded_hornerStepGen`),
and the `k`-step loop specification (`hornerLoop_spec`).

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.rwkHornerTail`,
  `hornerStepGenProg`: concrete single-step Horner subroutine over `HashParams` and plain-word
  scratch memory.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerStepPre`:
  precondition for `hornerStepGenProg`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerLoopSpec`: structured
  postcondition bundle for the `k`-step `hornerStepGenProg` loop.

## Main results

* `realizesBounded_hornerStepGen`: `RealizesBounded .exact` certificate for `hornerStepGenProg`.
* `hornerLoop_spec`: `RuntimeReducedKWise` Horner loop specification matching `hornerStepGenProg`.

## Implementation notes

`hornerStepGenProg` performs an initial write to `scratchBase + accWords` followed by
`rwkHornerTail` so that `memoryCost` is unconditionally at least `1` before entering the zeroing
loop. Both `realizesBounded_hornerStepGen` and `hornerLoop_spec` delegate to the parameterized
engine via `rwkContract`, `rwkSafeBridge`, and `hornerStepGenProg_eq`, avoiding any duplicated
carryless-multiplication or trinomial-reduction proofs.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.HashFamily.WordRAM Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.Probability

attribute [local wram_arith] accWords prodWords
  ReducedKWise.seedWords ReducedKWise.tableWords ReducedKWise.space ReducedKWise.tabBase

local notation "rStep" => reducedTrinomialStep
local notation "rChunk" w₀:arg b:arg b':arg => reducedChunkBits (reducedTrinomialStep w₀ b b')
local notation "rHalf" w₀:arg b:arg b':arg => reducedHalfLimbs (reducedTrinomialStep w₀ b b')
local notation "rLimbs" w₀:arg b:arg b':arg => reducedLimbCount (reducedTrinomialStep w₀ b b')
local notation "rPack" w:arg w₀:arg b:arg b':arg =>
  reducedPackShift (reducedTrinomialStep w₀ b b') w

/-! ## Section 1: Concrete `HornerOps` instance and primitive certificates -/

private def rwkHornerEnv (hp : HashParams) (hashBase scratchBase rVal : ℕ) : HornerEnv :=
  ⟨hpC hp, hpMaskC hp, hpC hp, hpL0 hp, hpK hp, rVal,
   hashBase, hpSeedWords hp, scratchBase, hpP hp, hpMaskP hp, hpTwoC hp, hpMask2C hp⟩

private def rwkReadAcc : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, m) => Memory.read (env.aux2 + m)

private def rwkWriteAcc : (HornerEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((env, m), val) => Memory.write (env.aux2 + m) val

private def rwkReadProd : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, d) => Memory.read (env.aux2 + accWords + d)

private def rwkWriteProd : (HornerEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((env, d), val) => Memory.write (env.aux2 + accWords + d) val

private def rwkReadClmul : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, idx) => do
    let tBase := env.aux0 + env.aux1
    let word ← Memory.read (tBase + (idx >>> env.aux3))
    let sh := (idx &&& env.aux4) * env.aux5
    pure ((word >>> sh) &&& env.aux6)

private def rwkReadSeedLimb : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, coeffIdx), m) =>
    Memory.read (env.aux0 + (1 + 2 * env.L0 * coeffIdx) + m)

private def rwkZeroProd (env : HornerEnv) : Memory.Prog Unit := do
  Memory.write (env.aux2 + accWords) 0
  let _ ← iterate zeroWordsStepProg (env.aux2 + accWords) (4 * env.L0) 0

private def rwkHornerOps : HornerOps where
  readAcc := rwkReadAcc
  writeAcc := rwkWriteAcc
  readProd := rwkReadProd
  writeProd := rwkWriteProd
  readClmul := rwkReadClmul
  readSeedLimb := rwkReadSeedLimb
  zeroProd := rwkZeroProd
  readAcc_cost := fun _ _ => le_rfl
  readClmul_cost := fun ⟨_, _⟩ s => by
    unfold rwkReadClmul
    exact one_le_memoryCost_bind_left (show 1 ≤ memoryCost (Memory.read _) _ from le_rfl)
  readSeedLimb_cost := fun _ _ => le_rfl
  zeroProd_cost := fun _ _ => by
    unfold rwkZeroProd
    exact one_le_memoryCost_bind_left (show 1 ≤ memoryCost (Memory.write _ _) _ from le_rfl)

private def rwkSra (_w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, m), s => env.aux2 + m < s.frontier

private def rwkSwa (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, m), v), s => env.aux2 + m < s.frontier ∧ Fits w v

private def rwkSrp (_w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, d), s => env.aux2 + accWords + d < s.frontier

private def rwkSwp (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, d), v), s => env.aux2 + accWords + d < s.frontier ∧ Fits w v

/-- Safety precondition for word-packed carryless-multiplication table reads in `rwkReadClmul`. -/
private structure RwkReadClmulPre (w : ℕ) (input : HornerEnv × ℕ) (s : Memory.State) : Prop where
  addr_fits : Fits w (input.1.aux0 + input.1.aux1 + (input.2 >>> input.1.aux3))
  addr_lt : input.1.aux0 + input.1.aux1 + (input.2 >>> input.1.aux3) < s.frontier
  shift_fits : Fits w ((input.2 &&& input.1.aux4) * input.1.aux5)
  shift_lt : (input.2 &&& input.1.aux4) * input.1.aux5 < w

private def rwkSrs (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s =>
    Fits w (2 * env.L0) ∧ env.aux0 + (1 + 2 * env.L0 * coeffIdx) + m < s.frontier

private def rwkSz (_w : ℕ) : HornerEnv → Memory.State → Prop
  | env, s => env.aux2 + accWords < s.frontier ∧ env.aux2 + accWords + 4 * env.L0 ≤ s.frontier

private def rwkSafePreds : HornerSafePreds where
  readAcc := rwkSra
  writeAcc := rwkSwa
  readProd := rwkSrp
  writeProd := rwkSwp
  readClmul := RwkReadClmulPre
  readSeedLimb := rwkSrs
  zeroProd := rwkSz

private theorem realizesBounded_rwkReadAcc :
    RealizesBounded .exact rwkReadAcc (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) rwkSra (fun _ _ => 0) := by
  realize
  rcases d with ⟨env, m⟩
  dsimp only [rwkSra] at h
  wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkWriteAcc :
    RealizesBounded .exact rwkWriteAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      rwkSwa (fun _ _ => 0) := by
  realize
  rcases d with ⟨⟨env, m⟩, v⟩
  dsimp only [rwkSwa] at h
  wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkReadProd :
    RealizesBounded .exact rwkReadProd (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) rwkSrp (fun _ _ => 0) := by
  realize
  rcases d with ⟨env, dd⟩
  dsimp only [rwkSrp] at h
  wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkWriteProd :
    RealizesBounded .exact rwkWriteProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      rwkSwp (fun _ _ => 0) := by
  realize
  rcases d with ⟨⟨env, dd⟩, v⟩
  dsimp only [rwkSwp] at h
  wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkReadClmul :
    RealizesBounded .exact rwkReadClmul (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) RwkReadClmulPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨env, idx⟩
    first
    | exact h.addr_fits
    | exact h.shift_fits

private theorem realizesBounded_rwkReadSeedLimb :
    RealizesBounded .exact rwkReadSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      rwkSrs (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨env, cIdx⟩, m⟩
    obtain ⟨hfit2L, haddr⟩ := h
    first
    | exact hfit2L
    | wram_omega [hmem.frontier_fits]

private theorem iterationSafe_comp {δ δ' σ : Type} (f' : δ × σ → Memory.Prog σ)
    (f : δ' × σ → Memory.Prog σ) (g : δ → δ') (hfg : ∀ x, f' x = f (g x.1, x.2))
    (P : ℕ → δ × σ → Memory.State → Prop) (Q : ℕ → δ' × σ → Memory.State → Prop)
    (w : ℕ) (d : δ) (n : ℕ) (a : σ) (s : Memory.State)
    (hPQ : ∀ a s, Q w (g d, a) s → P w (d, a) s)
    (hsafe : iterationSafe f Q w (g d) n a s) :
    iterationSafe f' P w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih =>
    refine ⟨hPQ a s hsafe.1, ?_⟩
    rw [hfg (d, a)]
    exact ih _ _ hsafe.2

private theorem realizesBounded_rwkZeroProd :
    RealizesBounded .exact rwkZeroProd (WordEncoding.encode (α := HornerEnv))
      (WordEncoding.encode (α := Unit)) rwkSz (fun _ _ => 0) := by
  have hz := realizesBounded_zeroWordsStep
  set_option realize.stageLoopEnv true in realize [hz]
  all_goals
    dsimp only [rwkSz] at h
    first
    | wram_omega [hmem.frontier_fits]
    | exact (zeroWordsLoop_spec (w := w) (baseAddr := d.aux2 + accWords) (n := 4 * d.L0)
        (s₀ := _) (by wram_omega)).1

/-! ## Section 2: `HornerContract` and `HornerSafeBridge` for `RuntimeReducedKWise` -/

/-- State invariant preserved across plain-word `RuntimeReducedKWise` Horner operations. -/
private structure RwkInv (w w₀ b b' k hashBase : ℕ) (θ : ReducedPolySeed w₀ b b' k)
    (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  tableRep : ReducedKWise.TableRep hashBase w w₀ b b' k t.mem
  seedRep : ReducedKWise.SeedRep hashBase w₀ b b' k θ t.mem

section RwkContractHelpers

variable {w w₀ b b' k hashBase scratchBase rVal : ℕ}
variable {θ : ReducedPolySeed w₀ b b' k} {s₀ t : Memory.State}

/-- Framed write to a single scratch cell `scratchBase + idx` preserving `RwkInv`. -/
private theorem rwkWriteScratch_ft {idx val : ℕ}
    (hc_lt : 2 * rChunk w₀ b b' < w) (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : RwkInv w w₀ b b' k hashBase θ s₀ t)
    (hidx : idx < scratchWords) (hv : val < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t (Memory.write (scratchBase + idx) val)
      1 (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
        RwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
        ∀ j, t'.mem (scratchBase + j) = if j = idx then val else t.mem (scratchBase + j) := by
  have hc : rChunk w₀ b b' < w := by omega
  obtain ⟨hfr, htab, hseed⟩ := ht
  refine Memory.FramedTriple.write (w := w) (a := scratchBase + idx) (v := val)
    (S := Set.Ico scratchBase (scratchBase + scratchWords))
    (by omega) (hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two hc))
    (by
      simp only [Set.mem_Ico]
      omega)
    ⟨⟨hfr,
      tableRep_congr htab fun a h1 h2 => (Function.update_of_ne (by omega) _ _).symm,
      seedRep_congr (w := w) hseed fun a h1 h2 =>
        (Function.update_of_ne (by omega) _ _).symm⟩,
      rfl, fun j => ?_⟩
  rcases eq_or_ne j idx with rfl | hne
  · simp only [Function.update_self, ↓reduceIte]
  · update_simp

private theorem rwkWriteAcc_ft {m val : ℕ}
    (hc_lt : 2 * rChunk w₀ b b' < w) (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : RwkInv w w₀ b b' k hashBase θ s₀ t)
    (hm : m < 2 * rHalf w₀ b b') (hv : val < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t
      (rwkHornerOps.writeAcc ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        m), val)) 1 (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      RwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ d < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + d) =
        t.mem (scratchBase + accWords + d)) ∧
      ∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) =
        if i = m then val else t.mem (scratchBase + i) := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  unfold rwkHornerOps rwkWriteAcc
  dsimp only [rwkHornerEnv]
  refine (rwkWriteScratch_ft hc_lt hfr_s hdisj ht (by wram_omega) hv).mono le_rfl
    fun _ t' ⟨ht', hfr', hmem'⟩ => ⟨ht', hfr', fun d hd => ?_, fun i _ => hmem' i⟩
  have hne : accWords + d ≠ m := by wram_omega
  simpa only [Nat.add_assoc, hne, ↓reduceIte] using hmem' (accWords + d)

private theorem rwkWriteProd_ft {d val : ℕ}
    (hc_lt : 2 * rChunk w₀ b b' < w) (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : RwkInv w w₀ b b' k hashBase θ s₀ t)
    (hd : d < 4 * rHalf w₀ b b') (hv : val < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t
      (rwkHornerOps.writeProd ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        d), val)) 1 (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      RwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) = t.mem (scratchBase + i)) ∧
      ∀ j < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + j) =
        if j = d then val else t.mem (scratchBase + accWords + j) := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  unfold rwkHornerOps rwkWriteProd
  dsimp only [rwkHornerEnv]
  rw [Nat.add_assoc]
  refine (rwkWriteScratch_ft hc_lt hfr_s hdisj ht (by wram_omega) hv).mono le_rfl
    fun _ t' ⟨ht', hfr', hmem'⟩ => ⟨ht', hfr', fun i hi => ?_, fun j _ => ?_⟩
  · have hne : i ≠ accWords + d := by wram_omega
    simpa only [hne, ↓reduceIte] using hmem' i
  · simpa only [Nat.add_assoc, Nat.add_left_cancel_iff] using hmem' (accWords + j)

private theorem rwkReadClmul_ft {u v : ℕ}
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (ht : RwkInv w w₀ b b' k hashBase θ s₀ t)
    (hu : u < 2 ^ rChunk w₀ b b') (hv : v < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t (rwkHornerOps.readClmul
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        (u <<< rChunk w₀ b b') + v)) 1 ∅ fun r t' => r = clmul u v ∧ t' = t := by
  obtain ⟨hfr, htab, _⟩ := ht
  have hidx_lt := (clmul_limb_bounds le_rfl hu hv).tabIdx_lt
  have hwIdx_lt := shiftRight_lt_reducedTableWords (w := w) hidx_lt
  unfold rwkHornerOps rwkReadClmul
  dsimp only [rwkHornerEnv, hpC_mk, hpP_mk, hpMaskP_mk, hpTwoC_mk, hpMask2C_mk, hpSeedWords_mk]
  dsimp only [ReducedKWise.space] at hfr_h
  framed_triple
  refine ⟨?_, rfl⟩
  have hidx_u : ((u <<< rChunk w₀ b b') + v) >>> rChunk w₀ b b' = u := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    stride_omega
  have hidx_v : ((u <<< rChunk w₀ b b') + v) &&& (2 ^ rChunk w₀ b b' - 1) = v := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    stride_omega
  change getLimb (2 * rChunk w₀ b b')
    (t.mem (ReducedKWise.tabBase hashBase w₀ b b' k +
      (((u <<< rChunk w₀ b b') + v) >>> rPack w w₀ b b')))
    (((u <<< rChunk w₀ b b') + v) &&& (2 ^ rPack w w₀ b b' - 1)) = _
  rw [htab.2 _ hidx_lt, hidx_u, hidx_v]

private theorem rwkZeroProd_ft
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : RwkInv w w₀ b b' k hashBase θ s₀ t) :
    Memory.FramedTriple w t
      (rwkHornerOps.zeroProd (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal))
      (1 + 4 * rHalf w₀ b b') (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      RwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) = t.mem (scratchBase + i)) ∧
      ∀ d < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + d) = 0 := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  obtain ⟨hfr, htab, hseed⟩ := ht
  let t₁ : Memory.State := ⟨Function.update t.mem (scratchBase + accWords) 0, t.frontier⟩
  obtain ⟨_, hv_z, hcost_z, hfr_z, hz_mem, hout_z⟩ :=
    zeroWordsLoop_spec (w := w) (baseAddr := scratchBase + accWords)
      (n := 4 * rHalf w₀ b b') (s₀ := t₁) (by wram_omega)
  have hIt := (Memory.FramedTriple.of_realization
      (S := Set.Ico scratchBase (scratchBase + scratchWords)) hv_z hfr_z fun a hne => by
        by_contra hnot
        rw [Set.mem_Ico] at hnot
        exact hne (hout_z a (by wram_omega))).mono hcost_z fun _ _ h => h
  unfold rwkHornerOps rwkZeroProd
  dsimp only [rwkHornerEnv, hpL0_mk]
  framed_triple
  have hfr_z' : ((Memory.spec 0).clientState t₁
      (iterate zeroWordsStepProg (scratchBase + accWords)
        (4 * rHalf w₀ b b') 0)).frontier = t.frontier := hfr_z
  refine ⟨⟨hfr_z'.trans hfr,
    tableRep_congr htab fun a h1 h2 => ?_,
    seedRep_congr (w := w) hseed fun a h1 h2 => ?_⟩, hfr_z', fun i hi => ?_, hz_mem⟩
  · rw [hout_z a (by wram_omega)]
    symm
    update_simp [t₁]
  · rw [hout_z a (by wram_omega)]
    symm
    update_simp [t₁]
  · rw [hout_z _ (Or.inl (by wram_omega))]
    update_simp [t₁]

private theorem rwkReadSeed_ft {m : ℕ}
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (coeffIdx : Fin k) (ht : RwkInv w w₀ b b' k hashBase θ s₀ t)
    (hm : m < 2 * rHalf w₀ b b') :
    Memory.FramedTriple w t
      (rwkHornerOps.readSeedLimb
        ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal, coeffIdx.val), m))
      1 ∅ fun r t' => r = getLimb (rChunk w₀ b b') (θ.bot coeffIdx).val m ∧ t' = t := by
  have h2L0 : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
  obtain ⟨hfr, _, hseed⟩ := ht
  have hmul_lt : 2 * rHalf w₀ b b' * coeffIdx.val + m < k * rLimbs w₀ b b' := by
    rw [h2L0, Nat.mul_comm _ coeffIdx.val]
    stride_omega [show m < rLimbs w₀ b b' from hm]
  unfold rwkHornerOps rwkReadSeedLimb
  dsimp only [rwkHornerEnv, hpL0_mk]
  dsimp only [ReducedKWise.space, ReducedKWise.seedWords] at hfr_h
  have haddr : hashBase + (1 + 2 * rHalf w₀ b b' * coeffIdx.val) + m =
      hashBase + 1 + (m + rLimbs w₀ b b' * coeffIdx.val) := by
    rw [h2L0]
    ring
  exact Memory.FramedTriple.read (w := w) (S := ∅) (s := t)
    (a := hashBase + (1 + 2 * rHalf w₀ b b' * coeffIdx.val) + m)
    (by wram_omega [hmul_lt])
    ⟨by
      rw [haddr]
      exact hseed.2 coeffIdx ⟨m, hm⟩, rfl⟩

private def rwkContract
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hr_fit : Fits w rVal) (hr_lt : rVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b')) :
    HornerContract rwkHornerOps w (rStep w₀ b b')
      (Set.Ico scratchBase (scratchBase + scratchWords))
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal) where
  accAt := fun mem m => mem (scratchBase + m)
  prodAt := fun mem d => mem (scratchBase + accWords + d)
  Inv := RwkInv w w₀ b b' k hashBase θ s₀
  θ := θ.bot
  costs := ⟨1, 1, 1, 1, 1, 1, 1 + 4 * rHalf w₀ b b'⟩
  hw_pos := by omega
  hc_pos := reducedChunkBits_pos _
  hc_le_b := le_rfl
  h2b_lt_w := hc_lt
  hmc := rfl
  hL0_pos := reducedHalfLimbs_pos _
  hmul := reducedHalfLimbs_mul_chunkBits _
  hr_fit := hr_fit
  hr_deg := (reducedLimbCount_mul_chunkBits _).symm ▸ hr_lt
  readAcc_ft := fun {t m} ⟨hfr, _, _⟩ hm =>
    Memory.FramedTriple.read (w := w) (S := ∅) (s := t) (a := scratchBase + m)
      (by
        have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
        dsimp only [rwkHornerEnv, hpL0_mk] at hm
        wram_omega) ⟨rfl, rfl⟩
  writeAcc_ft := fun ht hm hv => rwkWriteAcc_ft hc_lt hfr_s hdisj ht hm hv
  readProd_ft := fun {t d} ⟨hfr, _, _⟩ hd =>
    Memory.FramedTriple.read (w := w) (S := ∅) (s := t) (a := scratchBase + accWords + d)
      (by
        have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
        dsimp only [rwkHornerEnv, hpL0_mk] at hd
        wram_omega) ⟨rfl, rfl⟩
  writeProd_ft := fun ht hd hv => rwkWriteProd_ft hc_lt hfr_s hdisj ht hd hv
  readClmul_ft := fun ht hu hv => rwkReadClmul_ft hfr_h ht hu hv
  readSeed_ft := fun {_} coeffIdx {_} ht hm => rwkReadSeed_ft hfr_h coeffIdx ht hm
  zeroProd_ft := fun ht => rwkZeroProd_ft hfr_s hdisj ht

private theorem rwkSafe_rc {u v : ℕ} (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfit_fr : Fits w s₀.frontier) (hfr : t.frontier = s₀.frontier)
    (hu : u < 2 ^ rChunk w₀ b b') (hv : v < 2 ^ rChunk w₀ b b') :
    RwkReadClmulPre w (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
      (u <<< rChunk w₀ b b') + v) t := by
  have hidx_lt := (clmul_limb_bounds le_rfl hu hv).tabIdx_lt
  have hwIdx := shiftRight_lt_reducedTableWords (w := w) hidx_lt
  have hpos_twoC : 0 < 2 * rChunk w₀ b b' := by
    have := reducedChunkBits_pos (rStep w₀ b b')
    omega
  have hsh : (((u <<< rChunk w₀ b b') + v) &&& (2 ^ rPack w w₀ b b' - 1)) *
      (2 * rChunk w₀ b b') < w :=
    (Nat.mul_lt_mul_of_pos_right (Nat.and_two_pow_sub_one_lt _ _) hpos_twoC).trans_le
      (two_pow_reducedPackShift_mul_le hc_lt.le)
  dsimp only [ReducedKWise.space] at hfr_h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp only [rwkHornerEnv, hpC_mk, hpP_mk, hpMaskP_mk, hpTwoC_mk, hpSeedWords_mk]
  · wram_omega
  · wram_omega
  · exact hsh.trans Nat.lt_two_pow_self
  · exact hsh

private theorem rwkSafe_rs {cIdx m : ℕ}
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hfit_fr : Fits w s₀.frontier) (hfr : t.frontier = s₀.frontier)
    (hc : cIdx < k) (hm : m < 2 * rHalf w₀ b b') :
    rwkSrs w ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal, cIdx), m) t := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  have h2L0 : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
  dsimp only [rwkSrs, rwkHornerEnv, hpL0_mk, hpK_mk]
  have hmul_lt : 2 * rHalf w₀ b b' * cIdx + m < k * rLimbs w₀ b b' := by
    rw [h2L0, Nat.mul_comm _ cIdx]
    stride_omega
  dsimp only [ReducedKWise.space, ReducedKWise.seedWords] at hfr_h
  exact ⟨by wram_omega, by wram_omega [hmul_lt]⟩

private theorem rwkSafeBridge
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hfit_fr : Fits w s₀.frontier)
    (hr_fit : Fits w rVal) (hr_lt : rVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b')) :
    HornerSafeBridge rwkHornerOps w (rStep w₀ b b')
      (Set.Ico scratchBase (scratchBase + scratchWords))
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal)
      (rwkContract (θ := θ) hc_lt hfr_h hfr_s hdisj hr_fit hr_lt) rwkSafePreds := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  have hpowc : 2 ^ rChunk w₀ b b' < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  exact
    { hfit4 := by
        dsimp only [rwkHornerEnv, hpL0_mk]
        wram_omega
      hfitK := by
        dsimp only [rwkHornerEnv, hpK_mk, ReducedKWise.space, ReducedKWise.seedWords] at hfr_h ⊢
        wram_omega [Nat.le_mul_of_pos_right k (reducedLimbCount_pos (rStep w₀ b b'))]
      ra := fun _ m ⟨_, _, _⟩ hm => by
        dsimp only [rwkSafePreds, rwkSra, rwkHornerEnv, hpL0_mk] at hm ⊢
        wram_omega
      wa := fun _ m v ⟨_, _, _⟩ hm hv => by
        dsimp only [rwkSafePreds, rwkSwa, rwkHornerEnv, hpL0_mk, hpC_mk] at hm hv ⊢
        exact ⟨by wram_omega, hv.trans hpowc⟩
      rp := fun _ d ⟨_, _, _⟩ hd => by
        dsimp only [rwkSafePreds, rwkSrp, rwkHornerEnv, hpL0_mk] at hd ⊢
        wram_omega
      wp := fun _ d v ⟨_, _, _⟩ hd hv => by
        dsimp only [rwkSafePreds, rwkSwp, rwkHornerEnv, hpL0_mk, hpC_mk] at hd hv ⊢
        exact ⟨by wram_omega, hv.trans hpowc⟩
      rc := fun _ _ _ ⟨hfr, _, _⟩ hu hv => rwkSafe_rc hc_lt hfr_h hfit_fr hfr hu hv
      rs := fun _ _ _ ⟨hfr, _, _⟩ hc hm => rwkSafe_rs hfr_h hfr_s hfit_fr hfr hc hm
      zp := fun _ ⟨_, _, _⟩ => by
        dsimp only [rwkSafePreds, rwkSz, rwkHornerEnv, hpL0_mk]
        exact ⟨by wram_omega, by wram_omega⟩ }

end RwkContractHelpers

/-! ## Section 3: `hornerStepGenProg`, realization certificate, and `hornerLoop_spec` -/

/-- Post-head `RuntimeReducedKWise` Horner step body used by `hornerStepGenProg`. -/
def rwkHornerTail : (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((hp, hashBase, scratchBase, rVal), j) => do
    let _ ← iterate zeroWordsStepProg (scratchBase + accWords) (4 * hpL0 hp) 0
    hornerStepBodyProg rwkHornerOps (rwkHornerEnv hp hashBase scratchBase rVal, j)

/-- Single Horner polynomial step subroutine (`RuntimeReducedKWise` API). -/
@[expose] def hornerStepGenProg : (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((hp, hashBase, scratchBase, rVal), j) => do
    Memory.write (scratchBase + accWords) 0
    rwkHornerTail ((hp, hashBase, scratchBase, rVal), j)

private theorem hornerStepGenProg_eq (hp : HashParams) (hb sb rv j : ℕ) :
    hornerStepGenProg ((hp, hb, sb, rv), j) =
      hornerStepProg rwkHornerOps (rwkHornerEnv hp hb sb rv, j) := by
  dsimp only [hornerStepGenProg, rwkHornerTail, hornerStepProg, hornerStepBodyProg,
    rwkHornerOps, rwkZeroProd, rwkHornerEnv]
  simp only [bind_assoc, pure_bind]

/-- Structured precondition witness for `hornerStepGenProg` at unpacked arguments. -/
private structure HornerStepValid (w w₀ b b' k : ℕ) (θ : ReducedPolySeed w₀ b b' k)
    (hp : HashParams) (hashBase scratchBase rVal accVal j : ℕ)
    (s : Memory.State) : Prop where
  /-- Double limb bit-width fits strictly inside the machine word width `w`. -/
  two_chunk_lt_w : 2 * reducedChunkBits (reducedTrinomialStep w₀ b b') < w
  /-- Runtime parameter vector matches `mkHashParams w w₀ b b' k`. -/
  hp_eq : hp = mkHashParams w w₀ b b' k
  /-- Hash block fits within the current allocation frontier. -/
  hash_le_frontier : hashBase + ReducedKWise.space w w₀ b b' k ≤ s.frontier
  /-- Scratch block fits within the current allocation frontier. -/
  scratch_le_frontier : scratchBase + scratchWords ≤ s.frontier
  /-- Hash block and scratch block are disjoint. -/
  disjoint : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
    scratchBase + scratchWords ≤ hashBase
  /-- Carryless-multiplication table is populated at `hashBase`. -/
  tableRep : ReducedKWise.TableRep hashBase w w₀ b b' k s.mem
  /-- Polynomial seed `θ` is stored at `hashBase`. -/
  seedRep : ReducedKWise.SeedRep hashBase w₀ b b' k θ s.mem
  /-- Current Horner step index `j` is below `k`. -/
  step_lt : j < k
  /-- Evaluation point `rVal` fits in a `w`-bit word. -/
  rVal_fits : Fits w rVal
  /-- Evaluation point `rVal` lies below `2 ^ (L * c)`. -/
  rVal_lt : rVal < 2 ^ (reducedLimbCount (reducedTrinomialStep w₀ b b') *
    reducedChunkBits (reducedTrinomialStep w₀ b b'))
  /-- Accumulator value `accVal` lies below `2 ^ (L * c)`. -/
  accVal_lt : accVal < 2 ^ (reducedLimbCount (reducedTrinomialStep w₀ b b') *
    reducedChunkBits (reducedTrinomialStep w₀ b b'))
  /-- Scratch accumulator limbs match `getLimb (rChunk w₀ b b') accVal`. -/
  acc_eq : ∀ m < reducedLimbCount (reducedTrinomialStep w₀ b b'),
    s.mem (scratchBase + m) = getLimb (reducedChunkBits (reducedTrinomialStep w₀ b b')) accVal m

/-- Precondition for `hornerStepGenProg`. -/
def HornerStepPre (w : ℕ) : (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((hp, hashBase, scratchBase, rVal), j), s =>
    ∃ w₀ b b' k, ∃ θ : ReducedPolySeed w₀ b b' k, ∃ accVal : ℕ,
      HornerStepValid w w₀ b b' k θ hp hashBase scratchBase rVal accVal j s

/-- `RealizesBounded .exact` certificate for `hornerStepGenProg`. -/
theorem realizesBounded_hornerStepGen :
    RealizesBounded .exact hornerStepGenProg
      (WordEncoding.encode (α := (HashParams × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) HornerStepPre (fun _ _ => 0) := by
  have hBase := realizesBounded_hornerStepProg (preds := rwkSafePreds) rwkHornerOps
    realizesBounded_rwkZeroProd realizesBounded_rwkReadAcc realizesBounded_rwkWriteAcc
    realizesBounded_rwkReadProd realizesBounded_rwkWriteProd realizesBounded_rwkReadClmul
    realizesBounded_rwkReadSeedLimb
  let ix : Fin 14 → Fin 23 := ![9, 10, 9, 16, 17, 21, 19, 1, 20, 14, 15, 11, 13, 22]
  have hRe := hBase.reindex (fun ((hp, hb, sb, rVal), j) => (rwkHornerEnv hp hb sb rVal, j))
    (WordEncoding.encode (α := (HashParams × ℕ × ℕ × ℕ) × ℕ)) ix fun ⟨⟨hp, hb, sb, rv⟩, j⟩ i => by
      fin_cases i <;> rfl
  have hCg := hRe.congr (p' := hornerStepGenProg) fun ⟨⟨hp, hb, sb, rv⟩, j⟩ =>
    (hornerStepGenProg_eq hp hb sb rv j).symm
  refine hCg.consequence (fun w ⟨⟨hp, hb, sb, rv⟩, j⟩ s _ hmem h => ?_) (fun _ _ => le_rfl)
  obtain ⟨w₀, b, b', k, θ, accVal, hvalid⟩ := h
  obtain ⟨hc_lt, rfl, hfr_h, hfr_s, hdisj, htab, hseed, hj, hr_fit, hr_lt, hacc_lt, hacc⟩ := hvalid
  exact ⟨rStep w₀ b b', Set.Ico sb (sb + scratchWords),
    rwkContract hc_lt hfr_h hfr_s hdisj hr_fit hr_lt,
    rwkSafeBridge hc_lt hfr_h hfr_s hdisj hmem.frontier_fits hr_fit hr_lt, accVal,
    (reducedLimbCount_mul_chunkBits _).symm ▸ hacc_lt, ⟨rfl, htab, hseed⟩, hj, hacc⟩

private theorem iter_hornerStepGen_eq (hp : HashParams) (hb sb rv n st₀ : ℕ) :
    iterate hornerStepGenProg (hp, hb, sb, rv) n st₀ =
      iterate (hornerStepProg rwkHornerOps) (rwkHornerEnv hp hb sb rv) n st₀ := by
  induction n generalizing st₀ with
  | zero => rfl
  | succ _ ih =>
    dsimp only [iterate]
    rw [hornerStepGenProg_eq, funext ih]

private theorem hornerLoop_outside_mem {w scratchBase a : ℕ} {s₁ : Memory.State}
    {prog : Memory.Prog ℕ}
    (hv : (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog))
    (hfr : ((Memory.spec 0).clientState s₁ prog).frontier = s₁.frontier)
    (hmod : Memory.Modifies (Set.Ico scratchBase (scratchBase + scratchWords)) s₁
      ((Memory.spec 0).clientState s₁ prog))
    (ha : a < scratchBase ∨ scratchBase + scratchWords ≤ a) :
    ((Memory.spec 0).clientState s₁ prog).mem a = s₁.mem a := by
  by_cases hlt : a < s₁.frontier
  · exact hmod.2 a hlt (by
      simp only [Set.mem_Ico]
      omega)
  · have hfr' : ((Memory.spec w).clientState s₁ prog).frontier = s₁.frontier := by
      rw [clientState_width]
      exact hfr
    rw [← clientState_width (w := w)]
    exact Memory.mem_clientState_of_frontier_le s₁ _ hv (hfr'.symm ▸ not_lt.mp hlt)

/-- Postcondition bundle for the `k`-step `hornerStepGenProg` loop. -/
structure HornerLoopSpec (w w₀ b b' k hashBase scratchBase : ℕ)
    (θ : ReducedPolySeed w₀ b b' k) (r : Fin (2 ^ min w₀ (3 * b)))
    (s₁ : Memory.State) : Prop where
  /-- Every iteration satisfies `HornerStepPre`. -/
  safe : iterationSafe hornerStepGenProg HornerStepPre w
    (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0 s₁
  /-- The executed memory history is valid at word width `w`. -/
  validHistory : (Memory.spec w).ValidHistory s₁
    ((Memory.spec w).clientHistory s₁
      (iterate hornerStepGenProg (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0))
  /-- Memory operation count is bounded by the `O(L² * k)` per-step formula. -/
  cost_le : memoryCost
      (iterate hornerStepGenProg (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0) s₁ ≤
    (1 + 2 * reducedLimbCount (reducedTrinomialStep w₀ b b') +
      (1 + 5 * reducedLimbCount (reducedTrinomialStep w₀ b b')) *
        reducedLimbCount (reducedTrinomialStep w₀ b b') +
      5 * reducedLimbCount (reducedTrinomialStep w₀ b b')) * k
  /-- The allocation frontier is unchanged by the Horner loop. -/
  frontier_eq : ((Memory.spec 0).clientState s₁
      (iterate hornerStepGenProg
        (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0)).frontier = s₁.frontier
  /-- Scratch accumulator limbs match `getLimb (rChunk w₀ b b')` of `trinomialPolyEval`. -/
  acc_eq : ∀ m < reducedLimbCount (reducedTrinomialStep w₀ b b'),
    ((Memory.spec 0).clientState s₁
      (iterate hornerStepGenProg
        (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0)).mem (scratchBase + m) =
      getLimb (reducedChunkBits (reducedTrinomialStep w₀ b b'))
        (trinomialPolyEval (reducedTrinomialStep w₀ b b') k (2 ^ min w₀ (3 * b)) θ.bot r).val m
  /-- Every cell outside `[scratchBase, scratchBase + scratchWords)` is preserved. -/
  mem_eq_outside : ∀ a, (a < scratchBase ∨ scratchBase + scratchWords ≤ a) →
    ((Memory.spec 0).clientState s₁
      (iterate hornerStepGenProg
        (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0)).mem a = s₁.mem a

/-- `RuntimeReducedKWise` Horner loop specification matching `hornerStepGenProg`. -/
theorem hornerLoop_spec {w w₀ b b' k hashBase scratchBase : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {r : Fin (2 ^ min w₀ (3 * b))} {s₁ : Memory.State}
    (hw₀ : w₀ ≤ w) (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₁.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₁.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (htab₁ : ReducedKWise.TableRep hashBase w w₀ b b' k s₁.mem)
    (hseed₁ : ReducedKWise.SeedRep hashBase w₀ b b' k θ s₁.mem)
    (hz_mem : ∀ m < rLimbs w₀ b b', s₁.mem (scratchBase + m) = 0) :
    HornerLoopSpec w w₀ b b' k hashBase scratchBase θ r s₁ := by
  have hr_fit : Fits w r.val := by wram_omega [r.isLt]
  have hr_lt : r.val < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b') := by
    rw [reducedLimbCount_mul_chunkBits]
    exact r.isLt.trans_le (two_pow_min_le_two_pow_reducedTrinomialDeg w₀ b b')
  -- Instantiate the parameterized `FramedTriple` loop theorem with `rwkContract`.
  let C := rwkContract (θ := θ) (s₀ := s₁) hc_lt hfr_h hfr_s hdisj hr_fit hr_lt
  obtain ⟨hsafe, hft⟩ := hornerLoopProg_framedTriple C
    (fun w' (_, j) s =>
      HornerStepPre w' ((mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val), j) s)
    rfl ⟨rfl, htab₁, hseed₁⟩ hz_mem
    fun j hj t accVal ⟨hfr_t, htab_t, hseed_t⟩ _ hacc_deg hacc_t =>
      ⟨w₀, b, b', k, θ, accVal,
        ⟨hc_lt, rfl, hfr_t.symm ▸ hfr_h, hfr_t.symm ▸ hfr_s, hdisj,
          htab_t, hseed_t, hj, hr_fit, hr_lt, (reducedLimbCount_mul_chunkBits _).symm ▸ hacc_deg,
          hacc_t⟩⟩
  -- Transport `iterationSafe`, validity, cost, and frame across `iter_hornerStepGen_eq`.
  obtain ⟨hv, hcost, hmod, _, hfr', hacc'⟩ := framedTriple_iff_realization.mp hft
  have hiter_eq := iter_hornerStepGen_eq (mkHashParams w w₀ b b' k) hashBase scratchBase r.val k 0
  have hsafe' : iterationSafe hornerStepGenProg HornerStepPre w
      (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0 s₁ :=
    iterationSafe_comp hornerStepGenProg (hornerStepProg rwkHornerOps)
      (fun (hp, hb, sb, rv) => rwkHornerEnv hp hb sb rv)
      (fun ⟨⟨hp, hb, sb, rv⟩, j⟩ => hornerStepGenProg_eq hp hb sb rv j)
      HornerStepPre _ w _ _ _ _ (fun _ _ h => h) hsafe
  refine ⟨hsafe', hiter_eq ▸ hv, ?_, hiter_eq ▸ hfr', fun m hm => hiter_eq ▸ hacc' m hm,
    fun a ha => hornerLoop_outside_mem (hiter_eq ▸ hv) (hiter_eq ▸ hfr')
      (hiter_eq ▸ hmod) ha⟩
  have h2L : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
  have h4L : 4 * rHalf w₀ b b' = 2 * rLimbs w₀ b b' := by
    dsimp only [reducedLimbCount]
    ring
  rw [hiter_eq]
  simpa [C, rwkContract, HornerContract.stepCost, HornerContract.outerCost,
    HornerContract.innerCost, HornerContract.reduceCost, rwkHornerEnv, hpL0_mk, hpK_mk,
    h2L, h4L] using hcost

end Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
