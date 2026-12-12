/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map
import CslibFrontier.Tactic.Realize

/-!
# Exact-Basis Word-RAM Realization of `twoPassValPermProg`

Proves `realizes_twoPassValPermProg`: given any uniform exact-basis realizations of the higher-order
slot reader `rO` and slot writer `wN`, `twoPassValPermProg rO wN` admits a uniform parameter-free
`Realizes .exact` certificate under `TwoPassValPermPre rO wN rS wS`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.realizes_twoPassValPermProg`: uniform exact-basis
  realization of `twoPassValPermProg` parameterized by an arbitrary environment encoding `encEnv`.

## Implementation notes

* **Staged encoding abbreviations:** The step-realization proofs thread `(ValPermArrays × Env) × St`
  together with up to three temporary scalar words (`z0 = 0`, read result, next pointer). Private
  reducible `abbrev`s (`vpEnc0`–`vpEnc4`) and dedicated coordinate-evaluation lemmas (`vpEnc1_ix*`,
  `vpEnc2_last`, `vpEnc3_last`, `vpEnc4_last`) keep every reindexing obligation short without long
  `simp only` chains.
* **Uniformity across environments:** Because `encEnv` is parametric of width `kEnv`, both
  `openPathStepProg` and `cycleStepProg` are realized once and reused by `permutePackedProg` and
  any custom `(rO, wN)` client.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open ValPerm

section RealizeCombinators

private theorem vp_pureZero {δ : Type} {k : ℕ} (enc : δ ↪ (Fin k → ℕ)) :
    Realizes .exact (fun _ : δ => (pure 0 : Memory.Prog ℕ)) enc wordWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
  have h0 : Realizes .exact (fun _ : Unit => (pure 0 : Memory.Prog ℕ)) WordEncoding.encode wordWords
      (fun _ _ _ => True) (fun _ _ => 0) := by realize
  exact h0.reindex (fun _ => ()) enc (fun i => Fin.elim0 i) fun _ i => Fin.elim0 i

private theorem vp_branch₀ {B : Basis} {δ α : Type} {k l : ℕ} {enc : δ ↪ (Fin k → ℕ)}
    {out : α ↪ (Fin l → ℕ)} (i j : Fin k) {pos neg : δ → Memory.Prog α}
    {sPos sNeg : ℕ → δ → Memory.State → Prop}
    (hp : Realizes B pos enc out sPos (fun _ _ => 0))
    (hn : Realizes B neg enc out sNeg (fun _ _ => 0)) :
    Realizes B (fun d => if enc d i = enc d j then pos d else neg d) enc out
      (fun w d s => if enc d i = enc d j then sPos w d s else sNeg w d s) (fun _ _ => 0) :=
  Realizes.branch₀ (.eq i j) hp hn

private theorem openPathStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × OpenPathState)
    (s : Memory.State) : 1 ≤ memoryCost (openPathStepProg rO wN x) s := by
  rcases x with ⟨⟨a, env⟩, st⟩
  unfold openPathStepProg
  dsimp only
  rw [pure_bind]
  by_cases hm : st.mode = 0
  · simp only [hm, ite_true, memoryCost_bind', readPackedGenProg, memoryCost_readPackedProg]
    omega
  · simp only [hm, ite_false, memoryCost_bind', writePackedGenProg, memoryCost_writePackedProg]
    omega

private theorem cycleStep_cost_pos {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (x : (ValPermArrays × Env) × CycleState)
    (s : Memory.State) : 1 ≤ memoryCost (cycleStepProg rO wN x) s := by
  rcases x with ⟨⟨a, env⟩, st⟩
  unfold cycleStepProg
  dsimp only
  rw [pure_bind]
  by_cases hm : st.mode = 0
  · simp only [hm, ite_true, memoryCost_bind', readPackedGenProg, memoryCost_readPackedProg]
    omega
  · by_cases hcs : st.cur = st.start
    · simp only [hm, hcs, ite_false, ite_true, memoryCost_bind', writePackedGenProg,
        memoryCost_writePackedProg]
      omega
    · simp only [hm, hcs, ite_false, memoryCost_bind', writePackedGenProg,
        memoryCost_writePackedProg]
      omega

private def vpIxA {kEnv l : ℕ} (i : Fin 7) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.castAdd l (Fin.castAdd kEnv i))

private def vpIxE {kEnv l : ℕ} (i : Fin kEnv) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.castAdd l (Fin.natAdd 7 i))

private def vpIxS {kEnv l : ℕ} (i : Fin l) : Fin (((7 + kEnv) + l) + 1) :=
  Fin.castAdd 1 (Fin.natAdd (7 + kEnv) i)

private def vpIxZ {kEnv l : ℕ} : Fin (((7 + kEnv) + l) + 1) :=
  Fin.natAdd ((7 + kEnv) + l) 0

private abbrev vpEnc0 {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ)) :=
  appendWords (appendWords encValPermArrays encEnv) encSt

private abbrev vpEnc1 {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ)) :=
  appendWords (vpEnc0 encEnv encSt) wordWords

private abbrev vpEnc2 {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ)) :=
  appendWords (vpEnc1 encEnv encSt) wordWords

private abbrev vpEnc3 {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ)) :=
  appendWords (vpEnc2 encEnv encSt) wordWords

private abbrev vpEnc4 {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ)) :=
  appendWords (vpEnc3 encEnv encSt) wordWords

private theorem vpEnc1_ixA {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (x : ((ValPermArrays × Env) × St) × ℕ) (i : Fin 7) :
    vpEnc1 encEnv encSt x (vpIxA i) = encValPermArrays x.1.1.1 i := by
  simp [vpEnc1, vpEnc0, vpIxA, appendWords_castAdd]

private theorem vpEnc1_ixE {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (x : ((ValPermArrays × Env) × St) × ℕ) (i : Fin kEnv) :
    vpEnc1 encEnv encSt x (vpIxE i) = encEnv x.1.1.2 i := by
  simp [vpEnc1, vpEnc0, vpIxE, appendWords_castAdd, appendWords_natAdd]

private theorem vpEnc1_ixS {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (x : ((ValPermArrays × Env) × St) × ℕ) (i : Fin l) :
    vpEnc1 encEnv encSt x (vpIxS i) = encSt x.1.2 i := by
  simp [vpEnc1, vpEnc0, vpIxS, appendWords_castAdd, appendWords_natAdd]

private theorem vpEnc1_ixZ {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (x : ((ValPermArrays × Env) × St) × ℕ) :
    vpEnc1 encEnv encSt x vpIxZ = x.2 := by
  simp [vpEnc1, vpEnc0, vpIxZ, appendWords_natAdd]

private theorem vpEnc2_last {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : (((ValPermArrays × Env) × St) × ℕ) × ℕ) :
    vpEnc2 encEnv encSt p (Fin.natAdd (((7 + kEnv) + l) + 1) 0) = p.2 := by
  simp [vpEnc2, appendWords_natAdd]

private theorem vpEnc2_ixZ {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : (((ValPermArrays × Env) × St) × ℕ) × ℕ) :
    vpEnc2 encEnv encSt p (Fin.castAdd 1 vpIxZ) = p.1.2 := by
  rw [appendWords_castAdd, vpEnc1_ixZ]

private theorem vpEnc3_last {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : ((((ValPermArrays × Env) × St) × ℕ) × ℕ) × ℕ) :
    vpEnc3 encEnv encSt p (Fin.natAdd ((((7 + kEnv) + l) + 1) + 1) 0) = p.2 := by
  simp [vpEnc3, appendWords_natAdd]

private theorem vpEnc3_ixZ {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : ((((ValPermArrays × Env) × St) × ℕ) × ℕ) × ℕ) :
    vpEnc3 encEnv encSt p (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ)) = p.1.1.2 := by
  rw [appendWords_castAdd, vpEnc2_ixZ]

private theorem vpEnc4_last {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : (((((ValPermArrays × Env) × St) × ℕ) × ℕ) × ℕ) × ℕ) :
    vpEnc4 encEnv encSt p (Fin.natAdd (((((7 + kEnv) + l) + 1) + 1) + 1) 0) = p.2 := by
  simp [vpEnc4, appendWords_natAdd]

private theorem vpEnc4_ixZ {Env St : Type} {kEnv l : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin l → ℕ))
    (p : (((((ValPermArrays × Env) × St) × ℕ) × ℕ) × ℕ) × ℕ) :
    vpEnc4 encEnv encSt p (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ))) = p.1.1.1.2 := by
  rw [appendWords_castAdd, vpEnc3_ixZ]

private theorem vp_liftAS {Env St α : Type} {kEnv l m : ℕ} {encEnv : Env ↪ (Fin kEnv → ℕ)}
    {encSt : St ↪ (Fin l → ℕ)} {out : α ↪ (Fin m → ℕ)}
    {p : ValPermArrays × St → Memory.Prog α} {safe : ℕ → ValPermArrays × St → Memory.State → Prop}
    (hp : Realizes .exact p (appendWords encValPermArrays encSt) out safe (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × St) × ℕ => p (x.1.1.1, x.1.2))
      (vpEnc1 encEnv encSt) out
      (fun w x s => safe w (x.1.1.1, x.1.2) s) (fun _ _ => 0) :=
  hp.reindex (fun x : ((ValPermArrays × Env) × St) × ℕ => (x.1.1.1, x.1.2))
    (vpEnc1 encEnv encSt) (Fin.addCases vpIxA vpIxS) fun x => Fin.addCases
      (fun i => by simp [vpEnc1_ixA])
      (fun i => by simp [vpEnc1_ixS])

private theorem vp_liftAS1 {Env St α β : Type} {kEnv l m : ℕ} {encEnv : Env ↪ (Fin kEnv → ℕ)}
    {encSt : St ↪ (Fin l → ℕ)} {out : α ↪ (Fin m → ℕ)} {encB : β ↪ (Fin 1 → ℕ)}
    {p : ValPermArrays × St × β → Memory.Prog α}
    {safe : ℕ → ValPermArrays × St × β → Memory.State → Prop}
    (hp : Realizes .exact p (appendWords encValPermArrays (appendWords encSt encB)) out safe
      (fun _ _ => 0)) :
    Realizes .exact
      (fun x : (((ValPermArrays × Env) × St) × ℕ) × β => p (x.1.1.1.1, x.1.1.2, x.2))
      (appendWords (vpEnc1 encEnv encSt) encB) out
      (fun w x s => safe w (x.1.1.1.1, x.1.1.2, x.2) s) (fun _ _ => 0) :=
  hp.reindex (fun x : (((ValPermArrays × Env) × St) × ℕ) × β => (x.1.1.1.1, x.1.1.2, x.2))
    (appendWords (vpEnc1 encEnv encSt) encB)
    (Fin.addCases (fun i => Fin.castAdd 1 (vpIxA i))
      (Fin.addCases (fun i => Fin.castAdd 1 (vpIxS i)) (Fin.natAdd (((7 + kEnv) + l) + 1))))
    fun x => Fin.addCases
      (fun i => by simp [appendWords_castAdd, vpEnc1_ixA])
      (Fin.addCases
        (fun i => by simp [appendWords_castAdd, vpEnc1_ixS])
        (fun i => by simp [appendWords_natAdd]))

private theorem vp_liftR {Env δ : Type} {kEnv m : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {encD : δ ↪ (Fin m → ℕ)} {rO : Env × ℕ → Memory.Prog ℕ}
    {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (envOf : δ → Env) (idxOf : δ → ℕ)
    (ixE : Fin kEnv → Fin m) (ixI : Fin m)
    (hE : ∀ d i, encEnv (envOf d) i = encD d (ixE i))
    (hI : ∀ d, idxOf d = encD d ixI) :
    Realizes .exact (fun d => rO (envOf d, idxOf d)) encD wordWords
      (fun w d s => rS w (envOf d, idxOf d) s) (fun _ _ => 0) :=
  hR.reindex (fun d => (envOf d, idxOf d)) encD
    (Fin.addCases ixE (fun _ => ixI))
    (fun d => Fin.addCases (fun i => by simp [hE]) (fun i => by
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp [hI, wordWords]))

private theorem vp_liftW {Env δ : Type} {kEnv m : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))
    {encD : δ ↪ (Fin m → ℕ)} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0))
    (envOf : δ → Env) (idxOf valOf : δ → ℕ)
    (ixE : Fin kEnv → Fin m) (ixI ixV : Fin m)
    (hE : ∀ d i, encEnv (envOf d) i = encD d (ixE i))
    (hI : ∀ d, idxOf d = encD d ixI) (hV : ∀ d, valOf d = encD d ixV) :
    Realizes .exact (fun d => wN ((envOf d, idxOf d), valOf d)) encD WordEncoding.encode
      (fun w d s => wS w ((envOf d, idxOf d), valOf d) s) (fun _ _ => 0) :=
  hW.reindex (fun d => ((envOf d, idxOf d), valOf d)) encD
    (Fin.addCases (Fin.addCases ixE (fun _ => ixI)) (fun _ => ixV))
    (fun d => Fin.addCases
      (Fin.addCases (fun i => by simp [hE]) (fun i => by simp [Fin.eq_zero i, hI, wordWords]))
      (fun i => by simp [Fin.eq_zero i, hV, wordWords]))

end RealizeCombinators

/-! ## Realization of `openPathStepProg` -/

section OpenPathRealize

private theorem open_rDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        readPackedGenProg (((x.1.doneBase, 0), (1, x.1.w)), x.2.k))
      (appendWords encValPermArrays encOpenPathState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.k < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hk, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hk, hmem.frontier_fits.of_le hfr⟩

private theorem open_rNext_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        readPackedGenProg (((x.1.nextBase, 0), (x.1.ptrBits, x.1.w)), x.2.k))
      (appendWords encValPermArrays encOpenPathState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.k < x.1.len ∧
        x.1.nextBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st⟩
  obtain ⟨hw, hw_pos, hpb, hk, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hk, hmem.frontier_fits.of_le hfr⟩

private theorem open_wDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        writePackedGenProg ((((x.1.doneBase, 0), (1, x.1.w)), x.2.2), 1))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.2 < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨a, st, idx⟩
    obtain ⟨hw, hw_pos, hidx, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem open_rPrev_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        readPackedGenProg (((x.1.prevBase, 0), (x.1.ptrBits, x.1.w)), x.2.2))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.2 < x.1.len ∧
        x.1.prevBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem open_pureStep_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState =>
        (pure ⟨0, x.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      (appendWords encValPermArrays encOpenPathState) encOpenPathState
      (fun w x _ => Fits w (x.2.k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem open_pureBranch_realizes :
    Realizes .exact
      (fun x : ValPermArrays × OpenPathState × ℕ =>
        (pure ⟨1, x.2.1.k, x.2.2 - 1⟩ : Memory.Prog OpenPathState))
      (appendWords encValPermArrays (appendWords encOpenPathState wordWords)) encOpenPathState
      (fun w x _ => 0 < w ∧ 1 ≤ x.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

section OpenParam

variable {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))

private theorem open_liftIdx_realizes {α : Type} {kα : ℕ}
    {encα : α ↪ (Fin kα → ℕ)} {f : ValPermArrays × OpenPathState × ℕ → Memory.Prog α}
    {P : ℕ → ValPermArrays × OpenPathState × ℕ → Memory.State → Prop}
    (hf : Realizes .exact f (appendWords encValPermArrays (appendWords encOpenPathState wordWords))
      encα P (fun _ _ => 0))
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    Realizes .exact
      (fun p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
        f (p.1.1.1.1, p.1.1.2, idxOf p.1.1.2))
      (vpEnc2 encEnv encOpenPathState) encα
      (fun w p s => P w (p.1.1.1.1, p.1.1.2, idxOf p.1.1.2) s) (fun _ _ => 0) :=
  (vp_liftAS1 (encEnv := encEnv) (encSt := encOpenPathState) (encB := wordWords) hf).reindex
    (fun p : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ => (p.1, idxOf p.1.1.2))
    (vpEnc2 encEnv encOpenPathState)
    (Fin.addCases (fun i => Fin.castAdd 1 i) (fun _ => Fin.castAdd 1 (vpIxS ixIdx)))
    (fun p => Fin.addCases (fun _ => by simp [vpEnc2, appendWords_castAdd])
      fun i => by simp [Fin.eq_zero i, vpEnc2, appendWords_castAdd, vpEnc1_ixS, hIdx])

private theorem open_writeSlot_tail_realizes
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    Realizes .exact
      (fun x : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
        (do
          writePackedGenProg ((((x.1.1.1.1.doneBase, 0), (1, x.1.1.1.1.w)), idxOf x.1.1.2), 1)
          let pv ← readPackedGenProg
            (((x.1.1.1.1.prevBase, 0), (x.1.1.1.1.ptrBits, x.1.1.1.1.w)), idxOf x.1.1.2)
          if pv = x.1.2 then pure ⟨0, x.1.1.2.k + 1, 0⟩
          else pure ⟨1, x.1.1.2.k, pv - 1⟩))
      (vpEnc2 encEnv encOpenPathState) encOpenPathState
      (fun w p s => p.1.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.1.ptrBits ≤ w ∧
        Fits w (p.1.1.2.k + 1) ∧ idxOf p.1.1.2 < p.1.1.1.1.len ∧ p.1.2 = 0 ∧
        p.1.1.1.1.doneBase + packedWords p.1.1.1.1.len 1 w ≤ s.frontier ∧
        p.1.1.1.1.prevBase + packedWords p.1.1.1.1.len p.1.1.1.1.ptrBits w ≤ s.frontier)
      (fun _ _ => 0) := by
  -- Lift `writeDone`, `readPrev`, and the two pure branch arms onto `vpEnc2` / `vpEnc3`
  have hwd := open_liftIdx_realizes encEnv open_wDone_realizes idxOf ixIdx hIdx
  have hrp := open_liftIdx_realizes encEnv open_rPrev_realizes idxOf ixIdx hIdx
  have hbr0 : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨0, p.1.1.1.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      (vpEnc3 encEnv encOpenPathState) encOpenPathState
      (fun w p _ => Fits w (p.1.1.1.2.k + 1)) (fun _ _ => 0) :=
    open_pureStep_realizes.reindex
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1, p.1.1.1.2))
      (vpEnc3 encEnv encOpenPathState)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i)))
        (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i))))
      (fun p => Fin.addCases
        (fun i => by simp [vpIxA, appendWords, Fin.appendEquiv])
        (fun i => by simp [vpIxS, appendWords, Fin.appendEquiv]))
  have hbr1 : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨1, p.1.1.1.2.k, p.2 - 1⟩ : Memory.Prog OpenPathState))
      (vpEnc3 encEnv encOpenPathState) encOpenPathState
      (fun w p _ => 0 < w ∧ 1 ≤ p.2) (fun _ _ => 0) :=
    (vp_liftAS1 (encEnv := encEnv) open_pureBranch_realizes).reindex
      (fun p : ((((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ) × ℕ => (p.1.1, p.2))
      (vpEnc3 encEnv encOpenPathState)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
        (fun i => Fin.natAdd ((((7 + kEnv) + 3) + 1) + 1) i))
      (fun _ => Fin.addCases (fun _ => by simp [vpEnc3, vpEnc2, appendWords_castAdd])
        (fun _ => by simp [vpEnc3, appendWords_natAdd]))
  -- Chain `writeDone`, `readPrev`, and the `pv = z0` branch
  have hif := vp_branch₀ (enc := vpEnc3 encEnv encOpenPathState)
    (Fin.natAdd ((((7 + kEnv) + 3) + 1) + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ)) hbr0 hbr1
  have hstep3 := Realizes.seq₀ hwd (hrp.bind₀ hif)
  refine (hstep3.congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind, vpEnc3_last, vpEnc3_ixZ]).consequence
    (fun w p s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk1, hidx_lt, hz0, hd_fr, hp_fr⟩ := h
  simp only [vpEnc3_last, vpEnc3_ixZ]
  exact ⟨⟨hw, hw_pos, hidx_lt, hd_fr⟩, ⟨hw, hw_pos, hpb, hidx_lt, hp_fr⟩,
    by split_ifs <;> [exact hk1; exact ⟨hw_pos, by omega⟩]⟩

private theorem open_writeSlot_realizes
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0))
    (idxOf : OpenPathState → ℕ) (ixIdx : Fin 3)
    (hIdx : ∀ st : OpenPathState, idxOf st = encOpenPathState st ixIdx) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (do
          let v ← rO (x.1.1.2, idxOf x.1.2)
          wN ((x.1.1.2, idxOf x.1.2), v)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), idxOf x.1.2), 1)
          let pv ← readPackedGenProg
            (((x.1.1.1.prevBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), idxOf x.1.2)
          if pv = x.2 then pure ⟨0, x.1.2.k + 1, 0⟩ else pure ⟨1, x.1.2.k, pv - 1⟩))
      (vpEnc1 encEnv encOpenPathState) encOpenPathState
      (fun w x s => x.1.1.1.w = w ∧ 0 < w ∧ x.1.1.1.ptrBits ≤ w ∧ Fits w (x.1.2.k + 1) ∧
        idxOf x.1.2 < x.1.1.1.len ∧ x.2 = 0 ∧
        OpenPathSlotSafe rS wS rO wN w x.1.1.1 x.1.1.2 (idxOf x.1.2) s)
      (fun _ _ => 0) := by
  have hr_o := vp_liftR encEnv (encD := vpEnc1 encEnv encOpenPathState) hR
    (fun x => x.1.1.2) (fun x => idxOf x.1.2) vpIxE (vpIxS ixIdx)
    (fun x i => (vpEnc1_ixE encEnv encOpenPathState x i).symm)
    (fun x => by rw [vpEnc1_ixS, hIdx])
  have hw_n := vp_liftW encEnv (encD := vpEnc2 encEnv encOpenPathState) hW
    (fun p => p.1.1.1.2) (fun p => idxOf p.1.1.2) (fun p => p.2)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS ixIdx))
    (Fin.natAdd (((7 + kEnv) + 3) + 1) 0)
    (fun p i => by rw [appendWords_castAdd, vpEnc1_ixE])
    (fun p => by rw [appendWords_castAdd, vpEnc1_ixS, hIdx])
    (fun p => (vpEnc2_last encEnv encOpenPathState p).symm)
  have htail := open_writeSlot_tail_realizes encEnv idxOf ixIdx hIdx
  have hfull := hr_o.bind₀ (Realizes.seq₀ hw_n htail)
  refine hfull.consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk1, hidx_lt, hx0, hslot⟩ := h
  exact ⟨hslot.read_safe, hslot.write_safe, hw, hw_pos, hpb, hk1, hidx_lt, hx0,
    hslot.done_le_frontier, hslot.prev_le_frontier⟩

private theorem open_word_branch
    {p1 p2 : ((ValPermArrays × Env) × OpenPathState) × ℕ → Memory.Prog OpenPathState}
    {P1 P2 : ℕ → ((ValPermArrays × Env) × OpenPathState) × ℕ → Memory.State → Prop}
    (h1 : Realizes .exact p1 (vpEnc1 encEnv encOpenPathState) encOpenPathState P1 (fun _ _ => 0))
    (h2 : Realizes .exact p2 (vpEnc1 encEnv encOpenPathState) encOpenPathState P2 (fun _ _ => 0)) :
    Realizes .exact (fun q : (((ValPermArrays × Env) × OpenPathState) × ℕ) × ℕ =>
      if q.2 = q.1.2 then p1 q.1 else p2 q.1)
      (vpEnc2 encEnv encOpenPathState) encOpenPathState
      (fun w q s => if q.2 = q.1.2 then P1 w q.1 s else P2 w q.1 s)
      (fun _ _ => 0) :=
    ((vp_branch₀ (enc := vpEnc2 encEnv encOpenPathState)
      (Fin.natAdd (((7 + kEnv) + 3) + 1) 0) (Fin.castAdd 1 vpIxZ)
      (h1.reindex Prod.fst _ (Fin.castAdd 1) (fun _ _ => by simp [vpEnc2, appendWords_castAdd]))
      (h2.reindex Prod.fst _ (Fin.castAdd 1)
        (fun _ _ => by simp [vpEnc2, appendWords_castAdd]))).congr
      fun q => by rw [vpEnc2_last, vpEnc2_ixZ]).consequence
    (fun w q s _ _ h => by rwa [vpEnc2_last, vpEnc2_ixZ]) (fun _ _ => le_rfl)

private theorem open_mode0_realizes
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (do
          let dk ← readPackedGenProg (((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k)
          if dk = x.2 then
            let nk ← readPackedGenProg
              (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), x.1.2.k)
            if nk = x.2 then
              let v ← rO (x.1.1.2, x.1.2.k)
              wN ((x.1.1.2, x.1.2.k), v)
              writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k), 1)
              let pv ← readPackedGenProg
                (((x.1.1.1.prevBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)), x.1.2.k)
              if pv = x.2 then pure ⟨0, x.1.2.k + 1, 0⟩ else pure ⟨1, x.1.2.k, pv - 1⟩
            else pure ⟨0, x.1.2.k + 1, 0⟩
          else pure ⟨0, x.1.2.k + 1, 0⟩))
      (vpEnc1 encEnv encOpenPathState) encOpenPathState
      (fun w x s => x.1.1.1.w = w ∧ 0 < w ∧ x.1.1.1.ptrBits ≤ w ∧ x.1.2.k < x.1.1.1.len ∧
        Fits w (x.1.2.k + 1) ∧ x.2 = 0 ∧
        x.1.1.1.doneBase + packedWords x.1.1.1.len 1 w ≤ s.frontier ∧
        (readPacked x.1.1.1.doneBase 1 w s.mem x.1.2.k = x.2 →
          x.1.1.1.nextBase + packedWords x.1.1.1.len x.1.1.1.ptrBits w ≤ s.frontier ∧
          (readPacked x.1.1.1.nextBase x.1.1.1.ptrBits w s.mem x.1.2.k = x.2 →
            OpenPathSlotSafe rS wS rO wN w x.1.1.1 x.1.1.2 x.1.2.k s)))
      (fun _ _ => 0) := by
  have hsink := open_writeSlot_realizes encEnv hR hW OpenPathState.k 1
    (fun st => by simp [encOpenPathState_coord_1])
  have hskip0 : Realizes .exact
      (fun x : ((ValPermArrays × Env) × OpenPathState) × ℕ =>
        (pure ⟨0, x.1.2.k + 1, 0⟩ : Memory.Prog OpenPathState))
      (vpEnc1 encEnv encOpenPathState) encOpenPathState
      (fun w x _ => Fits w (x.1.2.k + 1)) (fun _ _ => 0) :=
    vp_liftAS open_pureStep_realizes
  have hrNext := vp_liftAS (encEnv := encEnv) open_rNext_realizes
  have hnx_seq := hrNext.bind₀ (open_word_branch encEnv hsink hskip0)
  have hrDone := vp_liftAS (encEnv := encEnv) open_rDone_realizes
  refine ((hrDone.bind₀ (open_word_branch encEnv hnx_seq hskip0)).congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind]).consequence (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk, hk1, hx0, hd_fr, hrest⟩ := h
  refine ⟨⟨hw, hw_pos, hk, hd_fr⟩, ?_⟩
  have hcs1 (b k n : ℕ) (t : Memory.State) :
      (Memory.spec 0).clientState t (readPackedProg b 0 k w n) = t := rfl
  simp only [hw, readPackedGenProg, clientResult_readPackedProg, hcs1, Nat.add_zero]
  by_cases hdk : readPacked x.1.1.1.doneBase 1 w s.mem x.1.2.k = x.2
  · rw [ite_eq_left hdk]
    obtain ⟨hn_fr, hrest2⟩ := hrest hdk
    refine ⟨⟨trivial, hw_pos, hpb, hk, hn_fr⟩, ?_⟩
    by_cases hnk : readPacked x.1.1.1.nextBase x.1.1.1.ptrBits w s.mem x.1.2.k = x.2
    · rw [ite_eq_left hnk]
      exact ⟨trivial, hw_pos, hpb, hk1, hk, hx0, hrest2 hnk⟩
    · rw [ite_eq_right hnk]
      exact hk1
  · rw [ite_eq_right hdk]
    exact hk1

private theorem realizes_openPathStepProg
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (openPathStepProg rO wN)
      (vpEnc0 encEnv encOpenPathState) encOpenPathState
      (OpenPathStepSafe rS wS rO wN) (fun _ _ => 0) := by
  have hz := vp_pureZero (vpEnc0 encEnv encOpenPathState)
  have hmode1 := open_writeSlot_realizes encEnv hR hW OpenPathState.cur 2
    (fun st => by simp [encOpenPathState_coord_2])
  have hmode0 := open_mode0_realizes encEnv hR hW
  have hfull := hz.bind₀
    (vp_branch₀ (enc := vpEnc1 encEnv encOpenPathState) (vpIxS 0) vpIxZ hmode0 hmode1)
  refine (hfull.congr fun x => by
    rcases x with ⟨⟨a, env⟩, st⟩
    unfold openPathStepProg
    dsimp only
    rw [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext z0
    simp only [vpEnc1_ixS, vpEnc1_ixZ, encOpenPathState_coord_0]
    rfl).consequence
    (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases x with ⟨⟨a, env⟩, st⟩
  refine ⟨trivial, ?_⟩
  have hcr0 : (Memory.spec 0).clientResult s (pure 0) = 0 := rfl
  have hcs0 : (Memory.spec 0).clientState s (pure 0) = s := rfl
  have hww : ∀ n, wordWords n 0 = n := fun _ => rfl
  rw [hcr0, hcs0, vpEnc1_ixS, vpEnc1_ixZ, encOpenPathState_coord_0, hww]
  dsimp only
  by_cases hm0 : st.mode = 0
  · rw [ite_eq_left hm0]
    exact ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0, h.k_succ_fits, rfl,
      h.done_le_frontier, fun hdk => ⟨h.mode0_next_le_frontier hm0 hdk,
        fun hnk => h.mode0_slot hm0 hdk hnk⟩⟩
  · rw [ite_eq_right hm0]
    exact ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.k_succ_fits, h.mode1_cur_lt hm0, rfl,
      h.mode1_slot hm0⟩

end OpenParam

end OpenPathRealize

/-! ## Realization of `cycleStepProg` -/

section CycleRealize

private theorem cyc_rDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        readPackedGenProg (((x.1.doneBase, 0), (1, x.1.w)), x.2.k))
      (appendWords encValPermArrays encCycleState) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.k < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hk, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hk, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_rNext_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × ℕ =>
        readPackedGenProg (((x.1.nextBase, 0), (x.1.ptrBits, x.1.w)), x.2.2))
      (appendWords encValPermArrays (appendWords encCycleState wordWords)) wordWords
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.1.ptrBits ≤ w ∧ x.2.2 < x.1.len ∧
        x.1.nextBase + packedWords x.1.len x.1.ptrBits w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨a, st, idx⟩
  obtain ⟨hw, hw_pos, hpb, hidx, hfr⟩ := h
  exact ⟨a.len, hw.symm, hw_pos, hpb, hidx, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_wDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        writePackedGenProg ((((x.1.doneBase, 0), (1, x.1.w)), x.2.pending), 1))
      (appendWords encValPermArrays encCycleState) WordEncoding.encode
      (fun w x s => x.1.w = w ∧ 0 < w ∧ x.2.pending < x.1.len ∧
        x.1.doneBase + packedWords x.1.len 1 w ≤ s.frontier) (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨a, st⟩
    obtain ⟨hw, hw_pos, hp, hfr⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne' |
      exact ⟨a.len, hw.symm, hw_pos, hw_pos, hp, hmem.frontier_fits.of_le hfr⟩

private theorem cyc_pureDone_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState =>
        (pure ⟨0, x.2.k + 1, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays encCycleState) encCycleState
      (fun w x _ => Fits w (x.2.k + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem cyc_pureEnter_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × (ℕ × ℕ) =>
        (pure ⟨1, x.2.1.k, x.2.1.k, x.2.1.k, x.2.2.2 - 1, x.2.2.1⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays (appendWords encCycleState (appendWords wordWords wordWords)))
      encCycleState (fun w x _ => 0 < w ∧ 1 ≤ x.2.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

private theorem cyc_pureStep_realizes :
    Realizes .exact
      (fun x : ValPermArrays × CycleState × (ℕ × ℕ) =>
        (pure ⟨1, x.2.1.k, x.2.1.start, x.2.1.cur, x.2.2.2 - 1, x.2.2.1⟩ : Memory.Prog CycleState))
      (appendWords encValPermArrays (appendWords encCycleState (appendWords wordWords wordWords)))
      encCycleState (fun w x _ => 0 < w ∧ 1 ≤ x.2.2.2) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw, h1⟩ := h
    first | exact Nat.one_lt_two_pow_iff.mpr hw.ne' | exact h1

section CycleParam

variable {Env : Type} {kEnv : ℕ} (encEnv : Env ↪ (Fin kEnv → ℕ))

private theorem cyc_liftPureDone :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      (vpEnc1 encEnv encCycleState) encCycleState
      (fun w x _ => Fits w (x.1.2.k + 1)) (fun _ _ => 0) :=
  vp_liftAS cyc_pureDone_realizes

private theorem cycle_mode0_enter_realizes
    {rO : Env × ℕ → Memory.Prog ℕ} {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0)) :
    Realizes .exact
      (fun p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ =>
        (do
          let sv ← rO (p.1.1.1.2, p.1.1.2.k)
          let nx ← readPackedGenProg (((p.1.1.1.1.nextBase, 0),
            (p.1.1.1.1.ptrBits, p.1.1.1.1.w)), p.1.1.2.k)
          if nx = p.1.2 then pure ⟨0, p.1.1.2.k + 1, 0, 0, 0, 0⟩
          else pure ⟨1, p.1.1.2.k, p.1.1.2.k, p.1.1.2.k, nx - 1, sv⟩))
      (vpEnc2 encEnv encCycleState) encCycleState
      (fun w p s => rS w (p.1.1.1.2, p.1.1.2.k) s ∧
        p.1.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.1.ptrBits ≤ w ∧ p.1.1.2.k < p.1.1.1.1.len ∧
        p.1.1.1.1.nextBase + packedWords p.1.1.1.1.len p.1.1.1.1.ptrBits w ≤
          ((Memory.spec 0).clientState s (rO (p.1.1.1.2, p.1.1.2.k))).frontier ∧
        Fits w (p.1.1.2.k + 1) ∧ p.1.2 = 0)
      (fun _ _ => 0) := by
  let m1 := ((7 + kEnv) + 6) + 1
  -- Lift `rO`, `readNext`, and the cycle-entry pure state constructor onto `vpEnc2`–`vpEnc4`
  have hpureDone := cyc_liftPureDone encEnv
  have hr_k := vp_liftR encEnv (encD := vpEnc2 encEnv encCycleState) hR
    (fun p => p.1.1.1.2) (fun p => p.1.1.2.k)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS 1))
    (fun p i => by simp [vpEnc2, appendWords_castAdd, vpEnc1_ixE])
    (fun p => by simp [vpEnc2, appendWords_castAdd, vpEnc1_ixS, encCycleState_coord_1])
  have hnx_k := (vp_liftAS1 (encEnv := encEnv) (encSt := encCycleState) (encB := wordWords)
    cyc_rNext_realizes).reindex
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ => (p.1.1, p.1.1.1.2.k))
      (vpEnc3 encEnv encCycleState)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
        (fun _ => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS 1))))
      (fun p => Fin.addCases (fun _ => by simp [vpEnc3, vpEnc2, appendWords_castAdd]) fun i => by
        simp [Fin.eq_zero i, vpEnc3, vpEnc2, appendWords_castAdd, vpEnc1_ixS,
          encCycleState_coord_1])
  have hent_pure := cyc_pureEnter_realizes.reindex
      (fun p : (((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1.1, p.1.1.1.1.2, (p.1.2, p.2)))
      (vpEnc4 encEnv encCycleState)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i))))
        (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i))))
          (Fin.addCases (Fin.castAdd 1 ∘ Fin.natAdd (m1 + 1)) (Fin.natAdd (m1 + 1 + 1)))))
      (fun p => Fin.addCases
        (fun i => by simp [vpIxA, appendWords, Fin.appendEquiv])
        (Fin.addCases
          (fun i => by simp [vpIxS, appendWords, Fin.appendEquiv])
          (Fin.addCases
            (fun i => by simp [m1, appendWords, Fin.appendEquiv])
            (fun i => by simp only [m1, appendWords_natAdd, Fin.addCases_right]))))
  -- Branch on `nx = z0` and discharge the resulting precondition
  have hent_if := vp_branch₀ (enc := vpEnc4 encEnv encCycleState)
    (Fin.natAdd (m1 + 1 + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ)))
    (hpureDone.reindex (fun p => p.1.1.1) _
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
      (fun _ _ => by simp [vpEnc4, vpEnc3, vpEnc2, appendWords_castAdd])) hent_pure
  refine ((hr_k.bind₀ (hnx_k.bind₀ hent_if)).congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext sv
    congr 1
    funext nx
    rw [vpEnc4_last, vpEnc4_ixZ]).consequence (fun w p s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hrS, hw, hw_pos, hpb, hk, hn_fr, hk1, hz0⟩ := h
  refine ⟨hrS, ⟨hw, hw_pos, hpb, hk, hn_fr⟩, ?_⟩
  simp only [m1, vpEnc4_last, vpEnc4_ixZ, hw, readPackedGenProg, clientResult_readPackedProg,
    Nat.add_zero, hz0]
  split_ifs with hnx0
  · exact hk1
  · exact ⟨hw_pos, by omega⟩

private theorem cycle_mode0_realizes
    {rO : Env × ℕ → Memory.Prog ℕ} {rS : ℕ → Env × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          let d ← readPackedGenProg (((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.k)
          if d = x.2 then
            let sv ← rO (x.1.1.2, x.1.2.k)
            let nx ← readPackedGenProg (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)),
              x.1.2.k)
            if nx = x.2 then pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩
            else pure ⟨1, x.1.2.k, x.1.2.k, x.1.2.k, nx - 1, sv⟩
          else pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩))
      (vpEnc1 encEnv encCycleState) encCycleState
      (fun w p s => p.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.ptrBits ≤ w ∧ p.1.2.k < p.1.1.1.len ∧
        Fits w (p.1.2.k + 1) ∧ p.2 = 0 ∧
        p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤ s.frontier ∧
        (readPacked p.1.1.1.doneBase 1 w s.mem p.1.2.k = p.2 →
          rS w (p.1.1.2, p.1.2.k) s ∧
          p.1.1.1.nextBase + packedWords p.1.1.1.len p.1.1.1.ptrBits w ≤
            ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.k))).frontier))
      (fun _ _ => 0) := by
  let m1 := ((7 + kEnv) + 6) + 1
  have hpureDone := cyc_liftPureDone encEnv
  have henter := cycle_mode0_enter_realizes encEnv hR
  refine (((vp_liftAS (encEnv := encEnv) cyc_rDone_realizes).bind₀
    (vp_branch₀ (enc := vpEnc2 encEnv encCycleState) (Fin.natAdd m1 0) (Fin.castAdd 1 vpIxZ)
      henter (hpureDone.reindex Prod.fst _ (Fin.castAdd 1)
        (fun _ _ => by simp [vpEnc2, appendWords_castAdd])))).congr fun x => by
    simp only [PFunctor.FreeM.bind_eq_bind, m1, vpEnc2_last, vpEnc2_ixZ]).consequence
    (fun w p s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨hw, hw_pos, hpb, hk, hk1, hz0, hd_fr, hrest⟩ := h
  refine ⟨⟨hw, hw_pos, hk, hd_fr⟩, ?_⟩
  simp only [m1, vpEnc2_last, vpEnc2_ixZ, hw, readPackedGenProg, clientResult_readPackedProg,
    Nat.add_zero]
  by_cases hdk : readPacked p.1.1.1.doneBase 1 w s.mem p.1.2.k = p.2
  · rw [ite_eq_left hdk]
    obtain ⟨hrS, hn_fr⟩ := hrest hdk
    exact ⟨hrS, trivial, hw_pos, hpb, hk, hn_fr, hk1, hz0⟩
  · rw [ite_eq_right hdk]
    exact hk1

private theorem cycle_mode1_close_realizes
    {wN : (Env × ℕ) × ℕ → Memory.Prog Unit} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          wN ((x.1.1.2, x.1.2.pending), x.1.2.saved)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.pending), 1)
          pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩))
      (vpEnc1 encEnv encCycleState) encCycleState
      (fun w p s => wS w ((p.1.1.2, p.1.2.pending), p.1.2.saved) s ∧
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.2.pending < p.1.1.1.len ∧
          p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤
            ((Memory.spec 0).clientState s (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved))).frontier) ∧
        Fits w (p.1.2.k + 1))
      (fun _ _ => 0) := by
  have hpureDone := cyc_liftPureDone encEnv
  have hwd_pend := vp_liftAS (encEnv := encEnv) cyc_wDone_realizes
  have hw_close := vp_liftW encEnv (encD := vpEnc1 encEnv encCycleState) hW
    (fun x => x.1.1.2) (fun x => x.1.2.pending) (fun x => x.1.2.saved)
    vpIxE (vpIxS 3) (vpIxS 5)
    (fun x i => (vpEnc1_ixE encEnv encCycleState x i).symm)
    (fun x => by simp [vpEnc1_ixS, encCycleState_coord_3])
    (fun x => by simp [vpEnc1_ixS, encCycleState_coord_5])
  exact (Realizes.seq₀ hw_close (Realizes.seq₀ hwd_pend hpureDone)).congr fun _ => rfl

private theorem cycle_mode1_branch_realizes :
    Realizes .exact
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (if p.2 = p.1.1.2 then pure ⟨0, p.1.1.1.2.k + 1, 0, 0, 0, 0⟩
         else pure ⟨1, p.1.1.1.2.k, p.1.1.1.2.start, p.1.1.1.2.cur, p.2 - 1, p.1.2⟩ :
          Memory.Prog CycleState))
      (vpEnc3 encEnv encCycleState) encCycleState
      (fun w p _ => Fits w (p.1.1.1.2.k + 1) ∧ (p.2 ≠ p.1.1.2 → 0 < w ∧ 1 ≤ p.2))
      (fun _ _ => 0) := by
  let m1 := ((7 + kEnv) + 6) + 1
  have hpureDone := cyc_liftPureDone encEnv
  have hstep_pure : Realizes .exact
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (pure ⟨1, p.1.1.1.2.k, p.1.1.1.2.start, p.1.1.1.2.cur, p.2 - 1, p.1.2⟩ :
          Memory.Prog CycleState))
      (vpEnc3 encEnv encCycleState) encCycleState
      (fun w p _ => 0 < w ∧ 1 ≤ p.2) (fun _ _ => 0) :=
    cyc_pureStep_realizes.reindex
      (fun p : ((((ValPermArrays × Env) × CycleState) × ℕ) × ℕ) × ℕ =>
        (p.1.1.1.1.1, p.1.1.1.2, (p.1.2, p.2)))
      (vpEnc3 encEnv encCycleState)
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxA i)))
        (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (vpIxS i)))
          (Fin.addCases (Fin.castAdd 1 ∘ Fin.natAdd m1) (Fin.natAdd (m1 + 1)))))
      (fun p => Fin.addCases
        (fun i => by simp [vpIxA, appendWords, Fin.appendEquiv])
        (Fin.addCases
          (fun i => by simp [vpIxS, appendWords, Fin.appendEquiv])
          (Fin.addCases
            (fun i => by simp [m1, appendWords, Fin.appendEquiv])
            (fun i => by simp only [m1, appendWords_natAdd, Fin.addCases_right]))))
  refine ((vp_branch₀ (enc := vpEnc3 encEnv encCycleState)
    (Fin.natAdd (m1 + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 vpIxZ))
    (hpureDone.reindex (fun p => p.1.1) (vpEnc3 encEnv encCycleState)
      (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
      (fun _ _ => by simp [vpEnc3, vpEnc2, appendWords_castAdd]))
    hstep_pure).congr fun p => by
      simp only [m1, vpEnc3_last, vpEnc3_ixZ]).consequence
    (fun w p _ _ _ h => ?_) (fun _ _ => le_rfl)
  simp only [m1, vpEnc3_last, vpEnc3_ixZ]
  split_ifs with hpeq
  · exact h.1
  · exact h.2 hpeq

private theorem cycle_mode1_step_realizes
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact
      (fun x : ((ValPermArrays × Env) × CycleState) × ℕ =>
        (do
          let v ← rO (x.1.1.2, x.1.2.cur)
          wN ((x.1.1.2, x.1.2.pending), x.1.2.saved)
          writePackedGenProg ((((x.1.1.1.doneBase, 0), (1, x.1.1.1.w)), x.1.2.pending), 1)
          let nx ← readPackedGenProg (((x.1.1.1.nextBase, 0), (x.1.1.1.ptrBits, x.1.1.1.w)),
            x.1.2.cur)
          if nx = x.2 then pure ⟨0, x.1.2.k + 1, 0, 0, 0, 0⟩
          else pure ⟨1, x.1.2.k, x.1.2.start, x.1.2.cur, nx - 1, v⟩))
      (vpEnc1 encEnv encCycleState) encCycleState
      (fun w p s => rS w (p.1.1.2, p.1.2.cur) s ∧
        wS w ((p.1.1.2, p.1.2.pending), p.1.2.saved)
          ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur))) ∧
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.2.pending < p.1.1.1.len ∧
          p.1.1.1.doneBase + packedWords p.1.1.1.len 1 w ≤
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur)))
              (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved))).frontier) ∧
        (p.1.1.1.w = w ∧ 0 < w ∧ p.1.1.1.ptrBits ≤ w ∧ p.1.2.cur < p.1.1.1.len ∧
          p.1.1.1.nextBase + packedWords p.1.1.1.len p.1.1.1.ptrBits w ≤
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState
                ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur)))
                (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved)))
              (writePackedGenProg
                ((((p.1.1.1.doneBase, 0), (1, p.1.1.1.w)), p.1.2.pending), 1))).frontier) ∧
        Fits w p.1.2.k.succ ∧
        ((Memory.spec 0).clientResult
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState
                ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur)))
                (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved)))
              (writePackedGenProg
                ((((p.1.1.1.doneBase, 0), (1, p.1.1.1.w)), p.1.2.pending), 1)))
            (readPackedGenProg
              (((p.1.1.1.nextBase, 0), (p.1.1.1.ptrBits, p.1.1.1.w)), p.1.2.cur)) ≠ p.2 →
          0 < w ∧
          1 ≤ (Memory.spec 0).clientResult
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState
                ((Memory.spec 0).clientState s (rO (p.1.1.2, p.1.2.cur)))
                (wN ((p.1.1.2, p.1.2.pending), p.1.2.saved)))
              (writePackedGenProg
                ((((p.1.1.1.doneBase, 0), (1, p.1.1.1.w)), p.1.2.pending), 1)))
            (readPackedGenProg
              (((p.1.1.1.nextBase, 0), (p.1.1.1.ptrBits, p.1.1.1.w)), p.1.2.cur))))
      (fun _ _ => 0) := by
  -- Lift `rO`, `wN`, `writeDone`, and `readNext` onto `vpEnc1` / `vpEnc2`
  have hwd_pend := vp_liftAS (encEnv := encEnv) cyc_wDone_realizes
  have hr_cur := vp_liftR encEnv (encD := vpEnc1 encEnv encCycleState) hR
    (fun x => x.1.1.2) (fun x => x.1.2.cur) vpIxE (vpIxS 4)
    (fun x i => (vpEnc1_ixE encEnv encCycleState x i).symm)
    (fun x => by simp [vpEnc1_ixS, encCycleState_coord_4])
  have hw_step := vp_liftW encEnv (encD := vpEnc2 encEnv encCycleState) hW
    (fun p => p.1.1.1.2) (fun p => p.1.1.2.pending) (fun p => p.1.1.2.saved)
    (fun i => Fin.castAdd 1 (vpIxE i)) (Fin.castAdd 1 (vpIxS 3)) (Fin.castAdd 1 (vpIxS 5))
    (fun p i => by simp [vpEnc2, appendWords_castAdd, vpEnc1_ixE])
    (fun p => by simp [vpEnc2, appendWords_castAdd, vpEnc1_ixS, encCycleState_coord_3])
    (fun p => by simp [vpEnc2, appendWords_castAdd, vpEnc1_ixS, encCycleState_coord_5])
  have hnx_cur := (vp_liftAS1 (encEnv := encEnv) (encSt := encCycleState) (encB := wordWords)
    cyc_rNext_realizes).reindex
      (fun p : (((ValPermArrays × Env) × CycleState) × ℕ) × ℕ => (p.1, p.1.1.2.cur))
      (vpEnc2 encEnv encCycleState)
      (Fin.addCases (fun i => Fin.castAdd 1 i) (fun _ => Fin.castAdd 1 (vpIxS 4)))
      (fun p => Fin.addCases (fun _ => by simp [vpEnc2, appendWords_castAdd])
        (fun i => by
          simp [Fin.eq_zero i, vpEnc2, appendWords_castAdd, vpEnc1_ixS, encCycleState_coord_4]))
  have hwd_pend' := hwd_pend.reindex Prod.fst (vpEnc2 encEnv encCycleState) (Fin.castAdd 1)
    (fun _ _ => by simp [vpEnc2, appendWords_castAdd])
  have hstep_tail :=
    Realizes.seq₀ hw_step
      (Realizes.seq₀ hwd_pend' (hnx_cur.bind₀ (cycle_mode1_branch_realizes encEnv)))
  refine (hr_cur.bind₀ hstep_tail).congr fun _ => by
    simp only [PFunctor.FreeM.bind_eq_bind]

private theorem realizes_cycleStepProg
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (cycleStepProg rO wN)
      (vpEnc0 encEnv encCycleState) encCycleState
      (CycleStepSafe rS wS rO wN) (fun _ _ => 0) := by
  have hz := vp_pureZero (vpEnc0 encEnv encCycleState)
  have hmode0 := cycle_mode0_realizes encEnv hR
  have hclose := cycle_mode1_close_realizes encEnv hW
  have hstep := cycle_mode1_step_realizes encEnv hR hW
  have hmode1 := vp_branch₀ (enc := vpEnc1 encEnv encCycleState) (vpIxS 4) (vpIxS 2) hclose hstep
  have hfull := hz.bind₀
    (vp_branch₀ (enc := vpEnc1 encEnv encCycleState) (vpIxS 0) vpIxZ hmode0 hmode1)
  refine (hfull.congr fun x => by
    rcases x with ⟨⟨a, env⟩, st⟩
    unfold cycleStepProg
    dsimp only
    rw [PFunctor.FreeM.bind_eq_bind]
    congr 1
    funext z0
    simp only [vpEnc1_ixS, vpEnc1_ixZ, encCycleState_coord_0, encCycleState_coord_2,
      encCycleState_coord_4]
    rfl).consequence
    (fun w x s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases x with ⟨⟨a, env⟩, st⟩
  refine ⟨trivial, ?_⟩
  have hcr0 : (Memory.spec 0).clientResult s (pure 0) = 0 := rfl
  have hcs0 : (Memory.spec 0).clientState s (pure 0) = s := rfl
  have hww : ∀ n, wordWords n 0 = n := fun _ => rfl
  rw [hcr0, hcs0, vpEnc1_ixS, vpEnc1_ixS, vpEnc1_ixS, vpEnc1_ixZ, encCycleState_coord_0,
    encCycleState_coord_2, encCycleState_coord_4, hww, hww, hww]
  dsimp only
  by_cases hm0 : st.mode = 0
  · rw [ite_eq_left hm0]
    exact ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.mode0_k_lt hm0, h.k_succ_fits, rfl,
      h.mode0_done_le_frontier hm0, fun hdk => ⟨h.mode0_read_safe hm0 hdk,
        h.mode0_next_le_frontier hm0 hdk⟩⟩
  · rw [ite_eq_right hm0]
    by_cases hcs : st.cur = st.start
    · rw [ite_eq_left hcs]
      exact ⟨h.mode1_close_write hm0 hcs,
        ⟨h.w_eq, h.w_pos, h.mode1_pending_lt hm0, h.mode1_close_done hm0 hcs⟩, h.k_succ_fits⟩
    · rw [ite_eq_right hcs]
      exact ⟨h.mode1_step_read hm0 hcs, h.mode1_step_write hm0 hcs,
        ⟨h.w_eq, h.w_pos, h.mode1_pending_lt hm0, h.mode1_step_done hm0 hcs⟩,
        ⟨h.w_eq, h.w_pos, h.ptrBits_le, h.mode1_step_cur_lt hm0 hcs, h.mode1_step_next hm0 hcs⟩,
        h.k_succ_fits, fun hne => ⟨h.w_pos, by omega⟩⟩

end CycleParam

end CycleRealize

/-! ## Top-Level Realization of `twoPassValPermProg` -/

section TopLevelRealize

private theorem fillDone_realizes :
    Realizes .exact (fun a : ValPermArrays => fillConstProg a.doneBase 0 a.doneWords)
      encValPermArrays WordEncoding.encode (fun _ a s => a.doneBase + a.doneWords ≤ s.frontier)
      (fun _ _ => 0) := by
  realize [realizes_fillConstProg]
  exact h

private theorem openInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0⟩ : Memory.Prog OpenPathState))
      encValPermArrays encOpenPathState (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem cycInit_realizes :
    Realizes .exact (fun _ : ValPermArrays => (pure ⟨0, 0, 0, 0, 0, 0⟩ : Memory.Prog CycleState))
      encValPermArrays encCycleState (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem vp_lt_len_cond {Env St : Type} {kEnv kSt : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ)) (encSt : St ↪ (Fin kSt → ℕ))
    (kIdx : Fin kSt) (kOf : St → ℕ) (hcoord : ∀ st, encSt st kIdx = kOf st)
    (d : ValPermArrays × Env) (st : St) :
    test (.lt (Fin.natAdd (7 + kEnv) kIdx) (Fin.castAdd kSt (Fin.castAdd kEnv 4)))
      (vpEnc0 encEnv encSt (d, st)) ↔ kOf st < d.1.len := by
  simp [vpEnc0, test, Cond.Holds, hcoord, appendWords_castAdd, appendWords_natAdd,
    encValPermArrays_coord_4]

end TopLevelRealize

/-- Uniform parameter-free `Realizes .exact` certificate for `twoPassValPermProg`. -/
theorem realizes_twoPassValPermProg {Env : Type} {kEnv : ℕ}
    (encEnv : Env ↪ (Fin kEnv → ℕ))
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (hR : Realizes .exact rO (appendWords encEnv wordWords) wordWords rS (fun _ _ => 0))
    (hW : Realizes .exact wN (appendWords (appendWords encEnv wordWords) wordWords)
      WordEncoding.encode wS (fun _ _ => 0)) :
    Realizes .exact (twoPassValPermProg rO wN) (appendWords encValPermArrays encEnv)
      WordEncoding.encode (TwoPassValPermPre rO wN rS wS) (fun _ _ => 0) := by
  let encD := appendWords encValPermArrays encEnv
  let hr {α : Type} {k : ℕ} {f : ValPermArrays → Memory.Prog α} {eo : α ↪ (Fin k → ℕ)}
      {S : ℕ → ValPermArrays → Memory.State → Prop}
      (hf : Realizes .exact f encValPermArrays eo S (fun _ _ => 0)) :=
    hf.reindex Prod.fst encD (Fin.castAdd kEnv)
      (fun _ _ => by simp [encD, appendWords_castAdd])
  -- Realize Pass 1 and Pass 2 bounded-while loops uniformly over `encD`
  have hopen_w := Realizes.while₀ encD encOpenPathState
    (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 3 (Fin.castAdd kEnv 4)))
    (fun x => 2 * x.1.1.len) (realizes_openPathStepProg encEnv hR hW)
    (openPathStep_cost_pos rO wN)
  have hcyc_w := Realizes.while₀ encD encCycleState
    (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 6 (Fin.castAdd kEnv 4)))
    (fun x => 3 * x.1.1.len) (realizes_cycleStepProg encEnv hR hW) (cycleStep_cost_pos rO wN)
  have hopen_cond := vp_lt_len_cond encEnv encOpenPathState 1 OpenPathState.k
    (fun st => by simp [encOpenPathState_coord_1])
  have hcyc_cond := vp_lt_len_cond encEnv encCycleState 1 CycleState.k
    (fun st => by simp [encCycleState_coord_1])
  have hunit : Realizes .exact (fun _ : Unit => (pure () : Memory.Prog Unit)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by realize
  have hpure_u := hunit.reindex (fun _ : (ValPermArrays × Env) × CycleState => ())
    (appendWords encD encCycleState) (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  -- Compose zero-fill, Pass 1, Pass 2, and final `pure ()`
  have hseq := (Realizes.seq₀ (hr fillDone_realizes)
    (Realizes.seq₀ ((hr openInit_realizes).bind₀ hopen_w)
      ((hr cycInit_realizes).bind₀ hcyc_w))).bind₀ hpure_u
  have hcongr_open (d : ValPermArrays × Env) := boundedWhile_congr
    (fun (d : ValPermArrays × Env) (st : OpenPathState) =>
      test (.lt (Fin.natAdd (7 + kEnv) 1) (Fin.castAdd 3 (Fin.castAdd kEnv 4)))
        (appendWords encD encOpenPathState (d, st)))
    (fun (d : ValPermArrays × Env) (st : OpenPathState) => st.k < d.1.len)
    (d := d) (d' := d) (body := openPathStepProg rO wN) (body' := openPathStepProg rO wN)
    (fun st => hopen_cond d st) (fun _ => rfl) (2 * d.1.len) ⟨0, 0, 0⟩
  refine (hseq.congr (p' := twoPassValPermProg rO wN) fun d => by
    rw [twoPassValPermProg_eq]
    unfold openPhaseProg cyclePhaseProg
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, bind_assoc]
    congr 1
    funext _
    congr 1
    · exact hcongr_open d
    · funext _
      congr 1
      · exact boundedWhile_congr _ _ (d := d) (d' := d)
          (body := cycleStepProg rO wN) (body' := cycleStepProg rO wN)
          (fun st => hcyc_cond d st) (fun _ => rfl) (3 * d.1.len) ⟨0, 0, 0, 0, 0, 0⟩).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  have hcr_p (s : Memory.State) (a : CycleState) :
      (Memory.spec 0).clientResult s (pure a) = a := rfl
  have hcs_p (s : Memory.State) (a : CycleState) :
      (Memory.spec 0).clientState s (pure a) = s := rfl
  refine ⟨⟨h.done_le_frontier, ⟨trivial, whileSafe_imp _ _ (fun st => (hopen_cond d st).symm)
    (fun _ => rfl) (fun _ _ _ hs => hs) h.openPath_safe⟩, trivial,
    whileSafe_imp _ _ (fun st => (hcyc_cond d st).symm)
      (fun _ => rfl) (fun _ _ _ hs => hs)
      (by simpa only [openPhaseProg, PFunctor.FreeM.bind_eq_bind, pure_bind, hcongr_open d,
        hcr_p, hcs_p] using h.cycle_safe)⟩,
    trivial⟩

end Cslib.DataStructure.Dictionary.WordRAM

end
