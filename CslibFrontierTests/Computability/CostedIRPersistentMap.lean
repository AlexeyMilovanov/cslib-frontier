/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set
import Mathlib.Tactic.FinCases

/-!
# Tests of `CostedIR.WordRAM.PersistentMap.{AVL, Get, Set}` through their public interface

This file is a `module` client verifying `MapAVL`, `mGetCode`, and `mSetCode` via both concrete
`#guard` `Code.eval` tests and proof-level `example` witnesses:

1. Computed `MapAVL.get` hit/miss results on a 6-node balanced tree and a boundary counterexample
   showing `MapAVL.get` disagrees with `mapLookup` when `MapAVL.Ordered` fails;
2. `ValRep (.map 3 .nat .nat)` via `MapAVL.Rep.to_valRep`, together with `mGet_execWithin` (hit)
   and `PrefixFrame` on a `MapAVL.Rep` singleton;
3. Concrete `#guard` (`Code.eval`) checks of `mGetCode` on empty, singleton, and 3-node arenas
   (both hit and miss);
4. An opaque two-valued base sort (`Bool` under `.base ()`) with a shared `boolOrdRealization`,
   exercising `mGet_execWithin` on hit and miss;
5. Concrete `#guard` (`Code.eval`) tests of `mSetCode` covering empty-map insertion, `cap = 0`
   empty-map refusal, overwrite + persistence, capacity-overflow refusal, `RR`/`LL` single and
   `LR`/`RL` double rotations, deep non-root overwrite at full capacity (`size = cap = 7`),
   historical root persistence, and a proof-level satisfiability witness for `mSet_execWithin`.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM

set_option linter.privateModule false
set_option linter.hashCommand false

private abbrev emptyS₀ : SortInterp Empty :=
  { den := Empty.elim, words := fun b => b.elim }

private abbrev emptyO₀ : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev emptyOI₀ : OpsInterp emptyS₀ emptyO₀ :=
  { eval := fun o => o.elim }

private abbrev emptyBRep {w : ℕ} : BaseRepr emptyS₀ w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

private def natOrdRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) :
    OrdRealization OI BRep (MapKeyOrd.nat O).eqE (MapKeyOrd.nat O).ltE 5 where
  lhsReg := 0
  rhsReg := 1
  resReg := 2
  hpReg := 3
  oneReg := 4
  inputs_nodup := by decide
  eqTime := 3
  ltTime := 3
  eqSpace := 0
  ltSpace := 0
  eqCode := Code.branch (.eq 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  ltCode := Code.branch (.lt 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  eq_isRandFree := ⟨trivial, trivial⟩
  lt_isRandFree := ⟨trivial, trivial⟩
  eq_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  lt_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  eq_exec x a b _ _ hone _ _ _ haRep hbRep _ := by
    have ha : x.regs 0 = a := haRep.1
    have hb : x.regs 1 = b := hbRep.1
    by_cases hab : a = b
    · refine ⟨x.set 2 (x.regs 4), ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_pos (by simp [Cond.Holds, ha, hb, hab]) Exec.copy).within).mono
          (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab, hone]
    · refine ⟨x.set 2 0, ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_neg (by simp [Cond.Holds, ha, hb, hab])
          (Exec.const (fits_zero w))).within).mono (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab]
  lt_exec x a b _ _ hone _ _ _ haRep hbRep _ := by
    have ha : x.regs 0 = a := haRep.1
    have hb : x.regs 1 = b := hbRep.1
    by_cases hab : a < b
    · refine ⟨x.set 2 (x.regs 4), ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_pos (by simp [Cond.Holds, ha, hb, hab]) Exec.copy).within).mono
          (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab, hone]
    · refine ⟨x.set 2 0, ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_neg (by simp [Cond.Holds, ha, hb, hab])
          (Exec.const (fits_zero w))).within).mono (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab]

private abbrev boolS₀ : SortInterp Unit :=
  { den := fun _ => Bool, words := fun _ _ => 1 }

private abbrev boolO₀ : OpSig Unit :=
  { Op := Bool, dom := fun _ => .prod (.base ()) (.base ()), cod := fun _ => .bool,
    cost := fun _ => 1 }

private abbrev boolOI₀ : OpsInterp boolS₀ boolO₀ :=
  { eval := fun isLt p => if isLt then (!p.1 && p.2) else (p.1 == p.2) }

private abbrev boolBRep : BaseRepr boolS₀ 16 where
  Rep _ _ _ b ptr := ptr = if b then 1 else 0
  fits { _ _ _ b _ } h := by cases b <;> subst h <;> decide
  frame _ h := h
  unique { _ _ _ b₁ b₂ _ } h₁ h₂ := by cases b₁ <;> cases b₂ <;> simp_all

private abbrev boolEqE : Expr boolO₀ [.base (), .base ()] .bool :=
  .op false (.pair .v0 .v1)

private abbrev boolLtE : Expr boolO₀ [.base (), .base ()] .bool :=
  .op true (.pair .v0 .v1)

private theorem boolLawfulOrd : LawfulMapOrd boolOI₀ boolEqE boolLtE where
  eq_refl a := by cases a <;> rfl
  eq_symm a b := by cases a <;> cases b <;> rfl
  eq_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_irrefl a := by cases a <;> rfl
  lt_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_congr_left a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_congr_right a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  trichotomy a b := by
    cases a <;> cases b <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]

private def boolOrdRealization : OrdRealization boolOI₀ boolBRep boolEqE boolLtE 8 where
  lhsReg := 0
  rhsReg := 1
  resReg := 2
  hpReg := 3
  oneReg := 4
  inputs_nodup := by decide
  eqTime := 3
  ltTime := 3
  eqSpace := 0
  ltSpace := 0
  eqCode := Code.branch (.eq 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  ltCode := Code.branch (.lt 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  eq_isRandFree := ⟨trivial, trivial⟩
  lt_isRandFree := ⟨trivial, trivial⟩
  eq_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  lt_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  eq_exec x a b _ _ hone _ _ _ ha hb _ := by
    cases a <;> cases b <;> simp only [ValRep, Fin.isValue] at ha hb
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
  lt_exec x a b _ _ hone _ _ _ ha hb _ := by
    cases a <;> cases b <;> simp only [ValRep, Fin.isValue] at ha hb
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩

/-! ## 1. Computed `MapAVL.get` Evaluation and Unordered Boundary Counterexample -/

/-- Computed `MapAVL.get` hit (`12 ↦ some 120`) and miss (`99 ↦ none`) on a 6-node balanced tree,
together with an unordered tree `tBad` on which `get` misses key `20` while `mapLookup` finds
`some 200`, demonstrating that `Ordered` is necessary for `Ordered.get_eq_mapLookup`. -/
example :
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    let ltE := (MapKeyOrd.nat emptyO₀).ltE
    let leaf (k v : ℕ) : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (k, v) 1 .nil .nil
    let t : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
        (.node (20, 200) 2 .nil (leaf 30 300))
    let tBad : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (10, 100) 2 (leaf 20 200) .nil
    t.get emptyOI₀ eqE ltE 12 = some 120 ∧
      t.get emptyOI₀ eqE ltE 99 = none ∧
      ¬tBad.Ordered emptyOI₀ ltE ∧
      tBad.get emptyOI₀ eqE ltE 20 = none ∧
      mapLookup (v := .nat) emptyOI₀ eqE tBad.toList 20 = some 200 := by
  intro eqE ltE leaf t tBad
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro h
    simp [tBad, leaf, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get] at h
  · simp [tBad, leaf, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-! ## 2. Proof-Level `MapAVL.Rep.to_valRep`, `ValRep (.map)`, and `mGet_execWithin` -/

/-- Verify `ValRep (.map 3 .nat .nat)` at address `22` via `MapAVL.Rep.to_valRep` and exercise the
public `mGet_execWithin` certificate (`10 ↦ some 100`) together with `PrefixFrame`. -/
example :
    let BRep : BaseRepr emptyS₀ 16 := emptyBRep
    let R := natOrdRealization emptyOI₀ BRep
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 22 => 10 | 23 => 100 | 26 => 1 | 27 => 1 | _ => 0
    ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(10, 100)] 22 ∧
      ∃ y : Data 16,
        ExecWithin 16 (mGetCode R.toOrdCode)
          ⟨![28, 0, 22, 10, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
          y (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        PrefixFrame 28 28 (y.regs 0) mem₀ y.mem ∧
        ValRep BRep (y.regs (mGetHpReg 5)) y.mem (.opt .nat) (some 100)
          (y.regs (mGetResReg 5)) := by
  intro BRep R mem₀
  let eqE := (MapKeyOrd.nat emptyO₀).eqE
  let ltE := (MapKeyOrd.nat emptyO₀).ltE
  let hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  let t₁ : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (10, 100) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat)
      t₁ 22 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid emptyOI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have hval : ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(10, 100)] 22 :=
    ht₁Rep.to_valRep hord ht₁V.1 (by decide)
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits emptyS₀ 8 p.1 := fun p hp => by
    simp only [t₁, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; change RAM.bitLength _ ≤ 8; decide
  have hlog : RAM.bitLength 3 = 2 := by decide
  have hSp : Fits 16 (28 + mGetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    simp only [mGetSpaceBudget, R, natOrdRealization, hlog]; decide
  obtain ⟨y, hy, hext, -, hOpt⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat)
    R hord 10 ht₁V (by decide) ⟨![28, 0, 22, 10, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by change RAM.bitLength 10 ≤ 8; decide) ht₁Keys hSp
    ⟨rfl, by decide⟩ ht₁Rep
  have hl : mapLookup (v := .nat) emptyOI₀ eqE t₁.toList 10 = some 100 := by
    simp [t₁, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨hval, y, hy, hext, hl ▸ hOpt⟩

/-! ## 3. Concrete `#guard` Evaluation of `mGetCode` -/

private def natMGetCode : Code .standard 16 :=
  mGetCode (natOrdRealization emptyOI₀ (emptyBRep (w := 16))).toOrdCode

private def singleMem : ℕ → ℕ
  | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1 | _ => 0

private def threeNodeMem : ℕ → ℕ
  | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
  | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1
  | 22 => 10 | 23 => 100 | 24 => 10 | 25 => 16 | 26 => 2 | 27 => 3
  | _ => 0

private def mkMGetData (mem : ℕ → ℕ) (root key : ℕ) (hp : ℕ := 28) : Data 16 :=
  ⟨![hp, 0, root, key, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

-- Empty root (`0`): misses immediately within 10 instructions, returns `0` (`none`).
#guard (natMGetCode.eval 16 0 (mkMGetData singleMem 0 20)).map
  (fun p => (decide (p.2 ≤ 10), p.1.regs 0, p.1.regs 1)) == some (true, 28, 0)

-- Singleton (`20 ↦ 200` at address `16`): hits and allocates `[28 ↦ 200]` (`some 200`).
#guard (natMGetCode.eval 16 2 (mkMGetData singleMem 16 20)).map
  (fun p => (decide (p.2 ≤ 40), p.1.regs 0, p.1.regs 1, p.1.mem (p.1.regs 1))) ==
  some (true, 29, 28, 200)

-- 3-node balanced arena: left hit (`5 ↦ 50`), right hit (`20 ↦ 200`), and miss (`15 ↦ none`).
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 5)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1, p.1.mem 28)) ==
  some (true, 29, 28, 50)
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 20)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1, p.1.mem 28)) ==
  some (true, 29, 28, 200)
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 15)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1)) ==
  some (true, 28, 0)

/-! ## 4. Opaque Base Sort (`Bool` under `.base ()` with Custom `OrdRealization`) -/

/-- Instantiate `mGet_execWithin` over the opaque `Bool` base sort with `boolOrdRealization`,
verifying both lookup hit (`true ↦ some 42`) and miss (`false ↦ none`). -/
example :
    ∃ (gHit gMiss : Data 19),
      ExecWithin 16 (mGetCode boolOrdRealization.toOrdCode)
        ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          fun a => match a with
            | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gHit
        (mGetTimeBudget 2 boolOrdRealization.eqTime boolOrdRealization.ltTime) ∧
      ValRep boolBRep (gHit.regs (mGetHpReg 8)) gHit.mem (.opt .nat) (some 42)
        (gHit.regs (mGetResReg 8)) ∧
      ExecWithin 16 (mGetCode boolOrdRealization.toOrdCode)
        ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          fun a => match a with
            | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gMiss
        (mGetTimeBudget 2 boolOrdRealization.eqTime boolOrdRealization.ltTime) ∧
      ValRep boolBRep (gMiss.regs (mGetHpReg 8)) gMiss.mem (.opt .nat) none
        (gMiss.regs (mGetResReg 8)) := by
  let mem₀ : ℕ → ℕ := fun a => match a with
    | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0
  let t₁ : MapAVL ((Ty.base ()).denote boolS₀) (Ty.nat.denote boolS₀) :=
    .node (true, 42) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 20 mem₀ (ValRep boolBRep 20 mem₀ (.base ()))
      (ValRep boolBRep 20 mem₀ .nat) t₁ 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) rfl ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid boolOI₀ boolLtE := ⟨by
    simp [t₁, MapAVL.Ordered], by simp [t₁, AVLTree.HeightConsistent],
    by simp [t₁, AVLTree.Balanced]⟩
  have hSp :
      Fits 16 (20 + mGetSpaceBudget 2 boolOrdRealization.eqSpace boolOrdRealization.ltSpace) := by
    simp only [mGetSpaceBudget, boolOrdRealization]; decide
  obtain ⟨gHit, hgHit, -, -, hOptHit⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat)
    boolOrdRealization boolLawfulOrd true ht₁V (by decide)
    ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits]) hSp rfl ht₁Rep
  obtain ⟨gMiss, hgMiss, -, -, hOptMiss⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat)
    boolOrdRealization boolLawfulOrd false ht₁V (by decide)
    ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits]) hSp rfl ht₁Rep
  have hlHit : mapLookup (v := .nat) boolOI₀ boolEqE t₁.toList true = some 42 := by
    simp [t₁, boolOI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hlMiss : mapLookup (v := .nat) boolOI₀ boolEqE t₁.toList false = none := by
    simp [t₁, boolOI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨gHit, gMiss, hgHit, hlHit ▸ hOptHit, hgMiss, hlMiss ▸ hOptMiss⟩

/-! ## 5. Concrete `#guard` Persistence and Rebalancing Tests for `mSetCode` -/

private def natMSetCode (cap : ℕ) : Code .standard 47 :=
  mSetCode cap (natOrdRealization emptyOI₀ (emptyBRep (w := 16))).toOrdCode

private abbrev mkSetData (mem : ℕ → ℕ) (hp root key val : ℕ) : Data 47 :=
  ⟨fun i => match i.val with
    | 0 => hp | 2 => root | 3 => key | 4 => val | 6 => 1 | _ => 0, mem⟩

private def runSetStep (cap : ℕ) (st : Option (ℕ × ℕ × (ℕ → ℕ))) (kv : ℕ × ℕ) :
    Option (ℕ × ℕ × (ℕ → ℕ)) :=
  match st with
  | none => none
  | some (hp, root, mem) =>
    match (natMSetCode cap).eval 16 12 (mkSetData mem hp root kv.1 kv.2) with
    | none => none
    | some (d, t) =>
      if t ≤ mSetTimeBudget cap 3 3 ∧ d.regs 0 ≤ hp + mSetSpaceBudget cap 0 0 then
        some (d.regs 0, d.regs 1, d.mem)
      else none

private def runLookup (mem : ℕ → ℕ) (hp root key : ℕ) : Option ℕ :=
  match natMGetCode.eval 16 12 (mkMGetData mem root key hp) with
  | none => none
  | some (d, _) => if d.regs 1 == 0 then none else some (d.mem (d.regs 1))

private def readNode6 (mem : ℕ → ℕ) (p : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (mem p, mem (p + 1), mem (p + 2), mem (p + 3), mem (p + 4), mem (p + 5))

-- Empty insert: `42 ↦ 420` allocates `[42, 420, 0, 0, 1, 1]` at `10`, advancing `hp` to `16`.
#guard match (natMSetCode 2).eval 16 2 (mkSetData (fun _ => 0) 10 0 42 420) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 2 3 3) && d.regs 0 == 16 && d.regs 1 == 10 &&
      readNode6 d.mem 10 == (42, 420, 0, 0, 1, 1) &&
      runLookup d.mem (d.regs 0) 10 42 == some 420 && runLookup d.mem (d.regs 0) 10 99 == none

-- `cap = 0` empty-map refusal: returns empty root `0` unchanged without allocating.
#guard match (natMSetCode 0).eval 16 2 (mkSetData (fun _ => 0) 10 0 42 420) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 0 3 3) && d.regs 0 == 10 && d.regs 1 == 0

-- Overwrite at `cap = 1`: `20 ↦ 999` creates new root at `22`, preserving `20 ↦ 200` at old root.
#guard match (natMSetCode 1).eval 16 3 (mkSetData singleMem 22 16 20 999) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 1 3 3) && d.regs 0 == 28 && d.regs 1 == 22 &&
      readNode6 d.mem 22 == (20, 999, 0, 0, 1, 1) &&
      runLookup d.mem (d.regs 0) 22 20 == some 999 &&
      runLookup d.mem (d.regs 0) 16 20 == some 200

-- Capacity-overflow refusal at `cap = 1`: missing key `30` returns old root `16` unchanged.
#guard match (natMSetCode 1).eval 16 3 (mkSetData singleMem 22 16 30 300) with
  | none => false
  | some (d, t) =>
    decide (t ≤ mSetTimeBudget 1 3 3) && d.regs 0 == 25 && d.regs 1 == 16 &&
      runLookup d.mem (d.regs 0) 16 20 == some 200 &&
      runLookup d.mem (d.regs 0) 16 30 == none

-- `RR` single-rotation sequence (`10, 20, 30`): balances to height 2, size 3 with root key `20`
-- while preserving the 2-node intermediate root.
private def seqRR2 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(10, 100), (20, 200)].foldl (runSetStep 4) (some (10, 0, fun _ => 0))

private def seqRR3 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  runSetStep 4 seqRR2 (30, 300)

#guard match seqRR2, seqRR3 with
  | some (_, r2, _), some (hp3, r3, m3) =>
    m3 r3 == 20 && m3 (r3 + 4) == 2 && m3 (r3 + 5) == 3 &&
      runLookup m3 hp3 r2 10 == some 100 && runLookup m3 hp3 r2 20 == some 200 &&
      runLookup m3 hp3 r2 30 == none &&
      runLookup m3 hp3 r3 10 == some 100 && runLookup m3 hp3 r3 20 == some 200 &&
      runLookup m3 hp3 r3 30 == some 300
  | _, _ => false

private def seqRoot3 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(30, 300), (10, 100), (20, 200)].foldl (runSetStep 7) (some (10, 0, fun _ => 0))

private def seqRoot5 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(50, 500), (40, 400)].foldl (runSetStep 7) seqRoot3

private def seqRoot7 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  [(5, 50), (2, 20)].foldl (runSetStep 7) seqRoot5

private def seqRoot8 : Option (ℕ × ℕ × (ℕ → ℕ)) :=
  runSetStep 7 seqRoot7 (50, 505)

-- Verify LR double rotation (`seqRoot3`: height 2, size 3), RL double rotation (`seqRoot5`: height
-- 3, size 5), LL single rotation (`seqRoot7`: complete height-3 size-7 tree), deep non-root
-- overwrite at full capacity `size = cap = 7` (`seqRoot8`: leaf `50 ↦ 505` with non-empty Phase 3
-- zipper unwind), and persistence of every earlier root against final arena memory.
#guard match seqRoot3, seqRoot5, seqRoot7, seqRoot8 with
  | some (_, r3, _), some (_, r5, _), some (_, r7, _), some (hp8, r8, m8) =>
    decide (hp8 ≤ 10 + 8 * mSetSpaceBudget 7 0 0) &&
      m8 (r3 + 4) == 2 && m8 (r3 + 5) == 3 &&
      m8 (r5 + 4) == 3 && m8 (r5 + 5) == 5 &&
      m8 (r7 + 4) == 3 && m8 (r7 + 5) == 7 &&
      m8 (r8 + 4) == 3 && m8 (r8 + 5) == 7 &&
      runLookup m8 hp8 r3 10 == some 100 && runLookup m8 hp8 r3 20 == some 200 &&
      runLookup m8 hp8 r3 30 == some 300 && runLookup m8 hp8 r3 40 == none &&
      runLookup m8 hp8 r5 40 == some 400 && runLookup m8 hp8 r5 50 == some 500 &&
      runLookup m8 hp8 r5 5 == none &&
      runLookup m8 hp8 r7 2 == some 20 && runLookup m8 hp8 r7 5 == some 50 &&
      runLookup m8 hp8 r7 50 == some 500 &&
      runLookup m8 hp8 r8 2 == some 20 && runLookup m8 hp8 r8 5 == some 50 &&
      runLookup m8 hp8 r8 10 == some 100 && runLookup m8 hp8 r8 20 == some 200 &&
      runLookup m8 hp8 r8 30 == some 300 && runLookup m8 hp8 r8 40 == some 400 &&
      runLookup m8 hp8 r8 50 == some 505
  | _, _, _, _ => false

/-! ## 6. Proof-Level Satisfiability Witness for `mSet_execWithin` -/

/-- Concrete proof-level witness instantiating every hypothesis of `mSet_execWithin` with
`natOrdRealization` (`20 ↦ 200` updated by inserting `30 ↦ 300` at capacity `3`), producing a
valid `t'` with both `ValRep (.map 3 .nat .nat)` and certified `mapLookup` values. -/
example :
    let BRep : BaseRepr emptyS₀ 16 := emptyBRep
    let R := natOrdRealization emptyOI₀ BRep
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    ∃ (y : Data 47) (t' : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀)),
      ExecWithin 16 (mSetCode 3 R.toOrdCode) (mkSetData singleMem 22 16 30 300) y
        (mSetTimeBudget 3 R.eqTime R.ltTime) ∧
      PrefixFrame 22 22 (y.regs 0) singleMem y.mem ∧
      ValRep BRep (y.regs (mSetHpReg 5)) y.mem (.map 3 .nat .nat) t'.toList
        (y.regs (mSetResReg 5)) ∧
      mapLookup (v := .nat) emptyOI₀ eqE t'.toList 20 = some 200 ∧
      mapLookup (v := .nat) emptyOI₀ eqE t'.toList 30 = some 300 := by
  intro BRep R eqE
  let ltE := (MapKeyOrd.nat emptyO₀).ltE
  let hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  let t₁ : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (20, 200) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 22 singleMem (ValRep BRep 22 singleMem .nat)
      (ValRep BRep 22 singleMem .nat) t₁ 16 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> simp [Block.read, singleMem])
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid emptyOI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits emptyS₀ 8 p.1 := fun p hp => by
    simp only [t₁, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    change RAM.bitLength _ ≤ 8
    decide
  have hlog : RAM.bitLength 3 = 2 := by decide
  have hSp : Fits 16 (22 + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog]
    decide
  obtain ⟨y, t', hy, hext, -, -, -, -, ht'Eq, -, hval⟩ :=
    mSet_execWithin (cap := 3) (W := 8) R hord 30 300 ht₁V (by decide)
      (mkSetData singleMem 22 16 30 300) (by decide) rfl rfl (by decide) (by decide)
      (by change RAM.bitLength 30 ≤ 8; decide) ht₁Keys hSp ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
      ht₁Rep
  have hk20 : mapLookup (v := .nat) emptyOI₀ eqE t'.toList 20 = some 200 := by
    rw [ht'Eq 20, mapLookup_mSetVal hord.toLawfulMapEq (t₁.numNodes_eq_length_toList ▸ by decide)]
    simp [t₁, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hk30 : mapLookup (v := .nat) emptyOI₀ eqE t'.toList 30 = some 300 := by
    rw [ht'Eq 30, mapLookup_mSetVal hord.toLawfulMapEq (t₁.numNodes_eq_length_toList ▸ by decide)]
    simp [t₁, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨y, t', hy, hext, hval, hk20, hk30⟩

/-- Fixed `w = 64` witness for `mSet_execWithin` at `W = 64` and `cap = 2 ^ 40`: both the
cost-coupled comparator guard `64 + max eqE.cost ltE.cost ≤ 64` and the `MapOpsRealization` guard
`mapSetOverhead cap eqE.cost ltE.cost ≤ 64` fail at `w = 64`, yet the decoupled `Expr.staticWidth`
guard is satisfied. -/
example :
    let BRep : BaseRepr emptyS₀ 64 := emptyBRep
    let R := natOrdRealization emptyOI₀ BRep
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    let ltE := (MapKeyOrd.nat emptyO₀).ltE
    let cap : ℕ := 2 ^ 40
    64 < 64 + max eqE.cost ltE.cost ∧
      64 < mapSetOverhead cap eqE.cost ltE.cost ∧
      ∃ (y : Data 47) (t' : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀)),
        ExecWithin 64 (mSetCode cap R.toOrdCode) (mkSetData singleMem 22 16 30 300) y
          (mSetTimeBudget cap R.eqTime R.ltTime) ∧
        ValRep BRep (y.regs (mSetHpReg 5)) y.mem (.map cap .nat .nat) t'.toList
          (y.regs (mSetResReg 5)) ∧
        mapLookup (v := .nat) emptyOI₀ eqE t'.toList 30 = some 300 := by
  intro BRep R eqE ltE cap
  have hlog : RAM.bitLength cap = 41 := by
    simp only [cap, RAM.bitLength, Nat.log_pow (by decide : 1 < 2)]
  have hcost : 64 < 64 + max eqE.cost ltE.cost := by
    simp only [eqE, ltE, MapKeyOrd.nat, Expr.cost, Expr.v0, Expr.v1]
    omega
  have hov : 64 < mapSetOverhead cap eqE.cost ltE.cost := by
    simp only [mapSetOverhead, hlog, eqE, ltE, MapKeyOrd.nat, Expr.cost, Expr.v0, Expr.v1]
    omega
  let hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  let t₁ : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (20, 200) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 64 22 singleMem (ValRep BRep 22 singleMem .nat)
      (ValRep BRep 22 singleMem .nat) t₁ 16 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> simp [Block.read, singleMem])
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid emptyOI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits emptyS₀ 64 p.1 := fun p hp => by
    simp only [t₁, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    change RAM.bitLength _ ≤ 64
    decide
  have hfitCap : Fits 64 cap := (RAM.bitLength_le_iff (by decide)).mp (by omega)
  have hSp : Fits 64 (22 + mSetSpaceBudget cap R.eqSpace R.ltSpace) := by
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog]
    decide
  have hW : max (eqE.staticWidth 64) (ltE.staticWidth 64) ≤ 64 := by
    simp only [eqE, ltE, MapKeyOrd.nat, Expr.staticWidth, Expr.v0, Expr.v1, max_self, le_refl]
  have ht₁Num : t₁.numNodes = 1 := rfl
  have hCapLe : t₁.numNodes ≤ cap := by
    rw [ht₁Num]
    decide
  obtain ⟨y, t', hy, -, -, -, -, -, ht'Eq, -, hval⟩ :=
    mSet_execWithin (cap := cap) (W := 64) R hord 30 300 ht₁V hCapLe
      (mkSetData singleMem 22 16 30 300) (by decide) rfl rfl hW hfitCap
      (by change RAM.bitLength 30 ≤ 64; decide) ht₁Keys hSp ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
      ht₁Rep
  have hcap1 : 1 < cap := by decide
  have hk30 : mapLookup (v := .nat) emptyOI₀ eqE t'.toList 30 = some 300 := by
    rw [ht'Eq 30, mapLookup_mSetVal hord.toLawfulMapEq (t₁.numNodes_eq_length_toList ▸ hCapLe)]
    simp [t₁, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hcap1]
  exact ⟨hcost, hov, y, t', hy, hval, hk30⟩
