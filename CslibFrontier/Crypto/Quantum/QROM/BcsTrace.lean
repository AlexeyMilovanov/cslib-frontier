/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.TwoChannelStability
public import CslibFrontier.Crypto.Protocols.BCS.ROM.State
import Mathlib.Tactic.Positivity

/-!
# Compressed-Oracle BCS Trace Bridge, Unordered Bad Events, and Readout Soundness Engine

This module bridges two-channel compressed random-oracle databases
(`CslibFrontier.Crypto.Quantum.QROM.TwoChannelStability`) to `Cslib.Crypto.Protocols.BCS`
straight-line extraction and
round-by-round soundness / knowledge soundness ([CMS2019]; [Zhandry2019]; [CFHL2021]).

## Main definitions

* `Cslib.Crypto.QROM.dbToTrace`: canonical association-list trace projection from a compressed
  Merkle database.
* `Cslib.Crypto.QROM.bcsBadColl`, `Cslib.Crypto.QROM.bcsBadFSAtWith`,
  `Cslib.Crypto.QROM.bcsBadDBWith`, `Cslib.Crypto.QROM.bcsBadFSAt`, `Cslib.Crypto.QROM.bcsBadFS`,
  `Cslib.Crypto.QROM.bcsBadDB`: pure unordered compressed-database bad events capturing Merkle
  collisions and round-by-round escapes (both generic in a per-round table extractor and
  specialized to `bcsExtractTable`).
## Main results

* `Cslib.Crypto.QROM.bcsExtractTable_update_eq_of_avoid`,
  `Cslib.Crypto.QROM.bcsExtractTranscript_update_eq_of_avoid`: arbitrary-position insertion
  invariance
  for straight-line Merkle extraction.
* `Cslib.Crypto.QROM.norm_projTwoDB_bcsBadDBWith_le`,
  `Cslib.Crypto.QROM.bcsBadDB_stable_MT`, `Cslib.Crypto.QROM.bcsBadDB_stable_FS`,
  `Cslib.Crypto.QROM.norm_projTwoDB_bcsBadDB_le`: compressed-oracle stability bounds for generic
  per-round-extractor bad events and for `bcsBadDB`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Unordered trace projection from compressed databases & insertion invariance -/

section TraceBridge

private def listToBitString (σ : ℕ) (l : List Bool) : Option (BitString σ) :=
  if h : l.length = σ then some (fun i : Fin σ => l[i.val]'(h ▸ i.isLt)) else none

private theorem listToBitString_ofFn {σ : ℕ} (y : BitString σ) :
    listToBitString σ (List.ofFn y) = some y := by
  have hlen : (List.ofFn y).length = σ := List.length_ofFn
  simp only [listToBitString, hlen, ↓reduceDIte, Option.some.injEq]
  funext i
  exact List.getElem_ofFn (h := by omega)

/-- Canonical association-list Merkle trace of `D_MT : OracleDB ι_MT (BitString σ)`. -/
@[expose] noncomputable def dbToTrace {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) :
    List (List Bool × List Bool) :=
  (univ : Finset ι_MT).toList.filterMap fun q =>
    (D_MT q).map fun y => (toBits q, List.ofFn y)

private noncomputable def dbToFsTrace {ι_FS : Type*} {Stmt Chal : Type} [Fintype ι_FS]
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (D_FS : OracleDB ι_FS Chal) :
    List (BCSFSQuery Stmt Chal × Chal) :=
  (univ : Finset ι_FS).toList.filterMap fun z =>
    (D_FS z).map fun c => (fsDecode z, c)

/-- Membership characterization for `dbToTrace`. -/
theorem mem_dbToTrace_iff {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ))
    (p : List Bool × List Bool) :
    p ∈ dbToTrace toBits D_MT ↔
      ∃ q : ι_MT, ∃ y : BitString σ, D_MT q = some y ∧ (toBits q, List.ofFn y) = p := by
  simp only [dbToTrace, List.mem_filterMap, Finset.mem_toList, mem_univ, true_and,
    Option.map_eq_some_iff]

private theorem mem_dbToFsTrace_iff {ι_FS : Type*} {Stmt Chal : Type} [Fintype ι_FS]
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (D_FS : OracleDB ι_FS Chal)
    (p : BCSFSQuery Stmt Chal × Chal) :
    p ∈ dbToFsTrace fsDecode D_FS ↔
      ∃ z : ι_FS, ∃ c : Chal, D_FS z = some c ∧ (fsDecode z, c) = p := by
  simp only [dbToFsTrace, List.mem_filterMap, Finset.mem_toList, mem_univ, true_and,
    Option.map_eq_some_iff]

private theorem length_filterMap_db_eq_card_support {ι α β : Type*} [Fintype ι]
    (D : OracleDB ι α) (f : ι → α → β) :
    ((univ : Finset ι).toList.filterMap fun x => (D x).map (f x)).length =
      (dbSupport D).card := by
  classical
  have haux (l : List ι) :
      (l.filterMap fun x => (D x).map (f x)).length =
        (l.filter fun x => decide (D x ≠ none)).length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases hDx : D x with
      | none =>
        simp only [List.filterMap_cons, hDx, Option.map_none, List.filter_cons, ne_eq,
          not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      | some y =>
        simp only [List.filterMap_cons, hDx, Option.map_some, List.length_cons, List.filter_cons,
          ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte, ih]
  rw [haux]
  have hnd : ((univ : Finset ι).toList.filter fun x => decide (D x ≠ none)).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, mem_univ, true_and,
    decide_eq_true_eq, dbSupport, mem_filter]

/-- Length of `dbToTrace` equals `(dbSupport D_MT).card`. -/
theorem length_dbToTrace {ι_MT : Type*} [Fintype ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) :
    (dbToTrace toBits D_MT).length = (dbSupport D_MT).card :=
  length_filterMap_db_eq_card_support D_MT fun q y => (toBits q, List.ofFn y)

private theorem length_dbToFsTrace {ι_FS : Type*} {Stmt Chal : Type} [Fintype ι_FS]
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (D_FS : OracleDB ι_FS Chal) :
    (dbToFsTrace fsDecode D_FS).length = (dbSupport D_FS).card :=
  length_filterMap_db_eq_card_support D_FS fun z c => (fsDecode z, c)

private theorem findQueryInTrace_filterMap_update_eq {ι_MT : Type*} [DecidableEq ι_MT]
    (l : List ι_MT) (q₀ : ι_MT) (bits₀ ans : List Bool)
    (f : ι_MT → Option (List Bool × List Bool))
    (hf0 : f q₀ = none) {digest : List Bool} (hne : ans ≠ digest) :
    findQueryInTrace (l.filterMap (Function.update f q₀ (some (bits₀, ans)))) digest =
      findQueryInTrace (l.filterMap f) digest := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : q = q₀
    · subst hq
      simp only [List.filterMap_cons, Function.update_self, hf0]
      rw [findQueryInTrace_cons_of_ne _ _ hne, ih]
    · simp only [List.filterMap_cons, Function.update_of_ne hq]
      cases hfq : f q with
      | none => exact ih
      | some p =>
        simp only [findQueryInTrace, List.find?_cons]
        by_cases hp : (p.2 == digest) = true
        · simp only [hp]
        · have hpf : (p.2 == digest) = false := Bool.eq_false_iff.mpr hp
          simp only [hpf]
          exact ih

private theorem dbToTrace_update_some {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT] {σ : ℕ}
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) :
    dbToTrace toBits (Function.update D_MT q₀ (some y₀)) =
      (univ : Finset ι_MT).toList.filterMap
        (Function.update
          (fun q => (Function.update D_MT q₀ none q).map fun y => (toBits q, List.ofFn y))
          q₀ (some (toBits q₀, List.ofFn y₀))) := by
  rw [dbToTrace]
  refine congrArg (List.filterMap · _) (funext fun q => ?_)
  by_cases hq : q = q₀
  · subst hq
    simp only [Function.update_self, Option.map_some]
  · simp only [Function.update_of_ne hq]

private theorem extractNodeFromTrace_update_eq_of_avoid {ι_MT : Type*}
    [Fintype ι_MT] [DecidableEq ι_MT]
    {σ : ℕ} (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (d : ℕ) (rt : List Bool) (i : ℕ)
    (hrt : List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) d rt i =
      extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ none)) d rt i := by
  let f : ι_MT → Option (List Bool × List Bool) := fun q =>
    (Function.update D_MT q₀ none q).map fun y => (toBits q, List.ofFn y)
  have hf0 : f q₀ = none := by simp only [f, Function.update_self, Option.map_none]
  induction d generalizing rt with
  | zero => rfl
  | succ d ih =>
    simp only [extractNodeFromTrace_succ, findPreimageInTrace]
    have hfind :
        findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
          findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ none)) rt := by
      rw [dbToTrace_update_some toBits D_MT q₀ y₀]
      exact findQueryInTrace_filterMap_update_eq _ q₀ (toBits q₀) (List.ofFn y₀) f hf0 hrt
    rw [hfind]
    cases hq : findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ none)) rt with
    | none => rfl
    | some qbits =>
      have hmem : (qbits, rt) ∈ dbToTrace toBits (Function.update D_MT q₀ none) :=
        mem_of_findQueryInTrace_eq_some hq
      have hch := hchildren (qbits, rt) hmem
      simp only [Option.map_some, Option.bind_some]
      split_ifs
      · exact ih (undelimit qbits) hch.1
      · exact ih (dropDelimited qbits) hch.2

/-- Arbitrary-position `bcsExtractTable` invariance under single-slot Merkle DB update. -/
theorem bcsExtractTable_update_eq_of_avoid {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT]
    {σ d : ℕ} {Sym : Type} (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (rt : List Bool)
    (hrt : List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    bcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) d rt =
      bcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ none)) d rt := by
  let f : ι_MT → Option (List Bool × List Bool) := fun q =>
    (Function.update D_MT q₀ none q).map fun y => (toBits q, List.ofFn y)
  have hf0 : f q₀ = none := by simp only [f, Function.update_self, Option.map_none]
  funext idx
  simp only [bcsExtractTable, extractLeafFromTrace]
  rw [extractNodeFromTrace_update_eq_of_avoid toBits D_MT q₀ y₀ d rt idx.val hrt hchildren]
  cases hnode : extractNodeFromTrace (dbToTrace toBits (Function.update D_MT q₀ none)) d rt idx.val
    with
  | none => rfl
  | some digest =>
    have hne : List.ofFn y₀ ≠ digest := by
      rcases eq_or_mem_of_extractNodeFromTrace_eq_some hnode with rfl | ⟨p, hp, hleft | hright⟩
      · exact hrt
      · rw [hleft]
        exact (hchildren p hp).1
      · rw [hright]
        exact (hchildren p hp).2
    simp only [Option.bind_some]
    have hfind :
        findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) digest =
          findQueryInTrace (dbToTrace toBits (Function.update D_MT q₀ none)) digest := by
      rw [dbToTrace_update_some toBits D_MT q₀ y₀]
      exact findQueryInTrace_filterMap_update_eq _ q₀ (toBits q₀) (List.ofFn y₀) f hf0 hne
    rw [hfind]

/-- Arbitrary-position `bcsExtractTranscript` invariance under single-slot Merkle DB update. -/
theorem bcsExtractTranscript_update_eq_of_avoid {ι_MT : Type*} [Fintype ι_MT] [DecidableEq ι_MT]
    {σ d : ℕ} {Sym Chal : Type} (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT)
    (y₀ : BitString σ) (rts : List (List Bool)) (chals : List Chal)
    (hrts : ∀ rt ∈ rts, List.ofFn y₀ ≠ rt)
    (hchildren : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    bcsExtractTranscript decSym defaultSym d
        (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rts chals =
      bcsExtractTranscript decSym defaultSym d
        (dbToTrace toBits (Function.update D_MT q₀ none)) rts chals :=
  List.map_congr_left fun ⟨rt, _⟩ hmem =>
    congrArg (·, _) (bcsExtractTable_update_eq_of_avoid decSym defaultSym toBits D_MT q₀ y₀ rt
      (hrts rt (List.of_mem_zip hmem).1) hchildren)

/-- `bcsExtractTranscript` on length-`m` prefixes of `List.ofFn roots` and `List.ofFn chals`
matches `(List.ofFn fun i => (bcsExtractOracles ... i, chals i)).take m`. -/
theorem bcsExtractTranscript_take_ofFn {r d : ℕ} {Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (tr_MT : List (List Bool × List Bool))
    (roots : Fin r → List Bool) (chals : Fin r → Chal) (m : ℕ) :
    bcsExtractTranscript decSym defaultSym d tr_MT
        ((List.ofFn roots).take m) ((List.ofFn chals).take m) =
      (List.ofFn fun i : Fin r =>
        (bcsExtractOracles decSym defaultSym tr_MT d roots i, chals i)).take m := by
  rw [← bcsExtractTranscript_ofFn decSym defaultSym tr_MT roots chals, bcsExtractTranscript,
    bcsExtractTranscript, ← List.map_take]
  congr 1
  refine List.ext_getElem ?_ fun k hk₁ hk₂ => ?_
  · simp only [List.length_zip, List.length_take, List.length_ofFn, min_self]
  · simp only [List.getElem_zip, List.getElem_take]

end TraceBridge

/-! ### Pure unordered compressed-database bad events and stability bounds -/

section BcsBadDB

variable {r d σ : ℕ} {Stmt Sym Chal : Type}
variable {ι_MT ι_FS : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]

/-- Merkle-channel collision bad event on a compressed database `D_MT`: two entries with distinct
bit-string encodings share the same `σ`-bit digest. -/
@[expose] def bcsBadColl (toBits : ι_MT → List Bool)
    (D_MT : OracleDB ι_MT (BitString σ)) : Prop :=
  ∃ q₁ q₂ : ι_MT, ∃ y : BitString σ,
    D_MT q₁ = some y ∧ D_MT q₂ = some y ∧ toBits q₁ ≠ toBits q₂

omit [DecidableEq ι_MT] in
/-- Avoiding `bcsBadColl` ensures `TraceCollisionFree (dbToTrace toBits D_MT)`. -/
theorem traceCollisionFree_dbToTrace_of_not_bcsBadColl (toBits : ι_MT → List Bool)
    {D_MT : OracleDB ι_MT (BitString σ)} (hno : ¬ bcsBadColl toBits D_MT) :
    TraceCollisionFree (dbToTrace toBits D_MT) := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨q₁, y₁, hD₁, rfl⟩ := (mem_dbToTrace_iff toBits D_MT p₁).mp hp₁
  obtain ⟨q₂, y₂, hD₂, rfl⟩ := (mem_dbToTrace_iff toBits D_MT p₂).mp hp₂
  dsimp only at heq ⊢
  have hy : y₁ = y₂ := List.ofFn_injective heq
  subst hy
  by_contra hne
  exact hno ⟨q₁, q₂, y₁, hD₁, hD₂, hne⟩

/-- Single Fiat–Shamir slot round-by-round escape predicate parameterized by a per-round table
extractor `extractTable i tr rt` (where `i` is the zero-based round index). -/
@[expose] def bcsBadFSAtWith (r : ℕ)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (z : ι_FS) (c : Chal) : Prop :=
  let (x, rts, prevChals) := fsDecode z
  1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
    let tr_MT := dbToTrace toBits D_MT
    let pref := (rts.dropLast.zip prevChals).mapIdx fun i (rt, c') => (extractTable i tr_MT rt, c')
    let π := extractTable (rts.length - 1) tr_MT (rts.getLastD [])
    doomed x pref ∧ ¬ goodStep x pref π c

/-- Combined unordered compressed-database bad event `bcsBadColl ∨ ∃ z c, D_FS z = some c ∧
bcsBadFSAtWith ...`, parameterized by a per-round table extractor `extractTable`. -/
@[expose] def bcsBadDBWith (r : ℕ)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  bcsBadColl toBits Ds.1 ∨
    ∃ z : ι_FS, ∃ c : Chal, Ds.2 z = some c ∧
      bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep Ds.1 z c

/-- Single Fiat–Shamir slot round-by-round escape predicate relative to `D_MT`. -/
@[expose] noncomputable def bcsBadFSAt (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (z : ι_FS) (c : Chal) : Prop :=
  let (x, rts, prevChals) := fsDecode z
  1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
    let tr_MT := dbToTrace toBits D_MT
    let pref := bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals
    let π := bcsExtractTable decSym defaultSym tr_MT d (rts.getLastD [])
    doomed x pref ∧ ¬ goodStep x pref π c

/-- Unordered Fiat–Shamir RBR escape bad event on `(D_MT, D_FS)`. -/
@[expose] noncomputable def bcsBadFS (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  ∃ z : ι_FS, ∃ c : Chal, Ds.2 z = some c ∧
    bcsBadFSAt r d decSym defaultSym toBits fsDecode doomed goodStep Ds.1 z c

/-- Combined pure unordered compressed-database bad event `bcsBadColl ∨ bcsBadFS`. -/
@[expose] noncomputable def bcsBadDB (r d : ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  bcsBadColl toBits Ds.1 ∨
    bcsBadFS r d decSym defaultSym toBits fsDecode doomed goodStep Ds

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] in
/-- `bcsBadDB` is false on the pair of empty compressed databases. -/
theorem not_bcsBadDB_empty (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop) :
    ¬ bcsBadDB (σ := σ) r d decSym defaultSym toBits fsDecode doomed goodStep
        (fun _ => none, fun _ => none) := by
  rintro (⟨q₁, _, _, hD, _, _⟩ | ⟨z, _, hD, _⟩) <;> cases hD

private theorem bcsBadColl_update_iff_of_avoid (toBits : ι_MT → List Bool)
    (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
    (havoid : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none), p.2 ≠ List.ofFn y₀) :
    bcsBadColl toBits (Function.update D_MT q₀ (some y₀)) ↔
      bcsBadColl toBits (Function.update D_MT q₀ none) := by
  have hno {q : ι_MT} (hq : q ≠ q₀) (h : Function.update D_MT q₀ (some y₀) q = some y₀) : False :=
    havoid _ ((mem_dbToTrace_iff _ _ _).mpr ⟨q, y₀, by
      simpa only [Function.update_of_ne hq] using h, rfl⟩) rfl
  constructor
  · rintro ⟨q₁, q₂, y, h1, h2, hne⟩
    by_cases hq₁ : q₁ = q₀
    · subst hq₁
      simp only [Function.update_self, Option.some.injEq] at h1
      subst h1
      exact (hno (fun h => hne (by rw [h])) h2).elim
    · by_cases hq₂ : q₂ = q₀
      · subst hq₂
        simp only [Function.update_self, Option.some.injEq] at h2
        subst h2
        exact (hno hq₁ h1).elim
      · exact ⟨q₁, q₂, y, by simpa only [Function.update_of_ne hq₁] using h1,
          by simpa only [Function.update_of_ne hq₂] using h2, hne⟩
  · rintro ⟨q₁, q₂, y, h1, h2, hne⟩
    have hq₁ : q₁ ≠ q₀ := fun h => by subst h; simp only [Function.update_self] at h1; cases h1
    have hq₂ : q₂ ≠ q₀ := fun h => by subst h; simp only [Function.update_self] at h2; cases h2
    exact ⟨q₁, q₂, y, by simpa only [Function.update_of_ne hq₁] using h1,
      by simpa only [Function.update_of_ne hq₂] using h2, hne⟩

omit [DecidableEq ι_FS] in
private theorem bcsBadFSWith_update_iff_of_avoid
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (q₀ : ι_MT) (y₀ : BitString σ)
    (hextract : ∀ (i : ℕ) (rt : List Bool), List.ofFn y₀ ≠ rt →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    (hfs_roots : List.ofFn y₀ ∉
      (dbToFsTrace fsDecode D_FS).flatMap (fun ((_, rts, _), _) => rts.take r)) :
    (∃ z c, D_FS z = some c ∧ bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep
        (Function.update D_MT q₀ (some y₀)) z c) ↔
      (∃ z c, D_FS z = some c ∧ bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep
        (Function.update D_MT q₀ none) z c) := by
  refine exists_congr fun z => exists_congr fun c => and_congr_right fun hDz => ?_
  unfold bcsBadFSAtWith
  rcases hdec : fsDecode z with ⟨x, rts, prevChals⟩
  dsimp only
  refine and_congr_right fun hlen1 => and_congr_right fun hlen2 => and_congr_right fun _ => ?_
  have hrts : ∀ rt ∈ rts, List.ofFn y₀ ≠ rt := fun rt hrt heq =>
    hfs_roots (List.mem_flatMap.mpr ⟨((x, rts, prevChals), c),
      (mem_dbToFsTrace_iff _ _ _).mpr ⟨z, c, hDz, by rw [hdec]⟩, by
        dsimp only; rwa [List.take_of_length_le hlen2, heq]⟩)
  have hlast_mem : rts.getLastD [] ∈ rts := by
    cases h : rts.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.ne_nil_of_length_pos hlen1)
    | some a =>
      rw [List.getLastD_eq_getLast?, h, Option.getD_some]
      exact List.mem_of_getLast? h
  have hpref :
      (rts.dropLast.zip prevChals).mapIdx (fun i (rt, c') =>
        (extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt, c')) =
      (rts.dropLast.zip prevChals).mapIdx (fun i (rt, c') =>
        (extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt, c')) := by
    refine List.ext_getElem (by simp only [List.length_mapIdx]) fun i hi _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_zip]
    have hmem : rts.dropLast[i]'(by
        simp only [List.length_mapIdx, List.length_zip] at hi; omega) ∈ rts.dropLast :=
      List.getElem_mem _
    rw [hextract i _ (hrts _ (List.dropLast_subset rts hmem))]
  rw [hpref, hextract (rts.length - 1) _ (hrts _ hlast_mem)]

omit [DecidableEq ι_FS] in
private theorem bcsBadDBWith_stable_MT
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (hextract : ∀ (i : ℕ) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
      (rt : List Bool), List.ofFn y₀ ≠ rt →
      (∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
        List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    (t_MT t_FS : ℕ) (q₀ : ι_MT) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (h1 : (dbSupport D_MT).card ≤ t_MT) (h2 : (dbSupport D_FS).card ≤ t_FS) :
    ∃ F : Finset (BitString σ), (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) ∧
      ((∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          ¬ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS)) ∨
       (∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS))) := by
  let D_MT₀ := Function.update D_MT q₀ none
  let forb := bcsForbiddenDigests r (dbToTrace toBits D_MT₀, dbToFsTrace fsDecode D_FS)
  let F : Finset (BitString σ) := (forb.filterMap (listToBitString σ)).toFinset
  have hsub₀ : dbSupport D_MT₀ ⊆ dbSupport D_MT := by
    intro q hq
    rw [dbSupport, mem_filter] at hq ⊢
    by_cases hqq : q = q₀
    · subst hqq
      simp only [D_MT₀, Function.update_self, ne_eq, not_true_eq_false, and_false] at hq
    · simp only [D_MT₀, Function.update_of_ne hqq] at hq
      exact ⟨mem_univ _, hq.2⟩
  have hFcard : (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) := by
    have hnat : F.card ≤ 3 * t_MT + r * t_FS := calc
      F.card ≤ (forb.filterMap (listToBitString σ)).length := List.toFinset_card_le _
      _ ≤ forb.length := List.length_filterMap_le _ _
      _ ≤ 3 * (dbToTrace toBits D_MT₀).length + r * (dbToFsTrace fsDecode D_FS).length :=
        length_bcsForbiddenDigests_le r _
      _ = 3 * (dbSupport D_MT₀).card + r * (dbSupport D_FS).card := by
        rw [length_dbToTrace, length_dbToFsTrace]
      _ ≤ 3 * t_MT + r * t_FS :=
        Nat.add_le_add (Nat.mul_le_mul_left 3 ((card_le_card hsub₀).trans h1))
          (Nat.mul_le_mul_left r h2)
    exact_mod_cast hnat
  have hiff (d₀ : Option (BitString σ)) (hav : ∀ y ∈ F, d₀ ≠ some y) :
      bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
          (Function.update D_MT q₀ d₀, D_FS) ↔
        bcsBadDBWith r extractTable toBits fsDecode doomed goodStep (D_MT₀, D_FS) := by
    cases d₀ with
    | none => exact Iff.rfl
    | some y₀ =>
      have hnot_forb : List.ofFn y₀ ∉ forb := fun hmem =>
        hav y₀ (List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨List.ofFn y₀, hmem, listToBitString_ofFn y₀⟩)) rfl
      obtain ⟨hcoll, hchild, hfs⟩ := mem_bcsForbiddenDigests_not_elim hnot_forb
      exact or_congr (bcsBadColl_update_iff_of_avoid toBits D_MT q₀ y₀ hcoll)
        (bcsBadFSWith_update_iff_of_avoid extractTable toBits fsDecode doomed goodStep
          D_MT D_FS q₀ y₀ (fun i rt hrt => hextract i D_MT q₀ y₀ rt hrt hchild) hfs)
  refine ⟨F, hFcard, ?_⟩
  by_cases hbase : bcsBadDBWith r extractTable toBits fsDecode doomed goodStep (D_MT₀, D_FS)
  · exact Or.inr fun d₀ hav => (hiff d₀ hav).mpr hbase
  · exact Or.inl fun d₀ hav h => hbase ((hiff d₀ hav).mp h)

omit [DecidableEq ι_MT] [Fintype ι_FS] in
private theorem bcsBadDBWith_update_FS_iff
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (z₀ : ι_FS) (d₀ : Option Chal) :
    bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
        (D_MT, Function.update D_FS z₀ d₀) ↔
      bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
          (D_MT, Function.update D_FS z₀ none) ∨
        ∃ c : Chal, d₀ = some c ∧
          bcsBadFSAtWith r extractTable toBits fsDecode doomed goodStep D_MT z₀ c := by
  constructor
  · rintro (hcoll | ⟨z, c, hDz, hat⟩)
    · exact Or.inl (Or.inl hcoll)
    · dsimp only at hDz hat
      by_cases hzz : z = z₀
      · subst hzz
        rw [Function.update_self] at hDz
        exact Or.inr ⟨c, hDz, hat⟩
      · rw [Function.update_of_ne hzz] at hDz
        exact Or.inl (Or.inr ⟨z, c, by dsimp only; rwa [Function.update_of_ne hzz], hat⟩)
  · rintro ((hcoll | ⟨z, c, hDz, hat⟩) | ⟨c, hd₀, hat⟩)
    · exact Or.inl hcoll
    · dsimp only at hDz hat
      have hzz : z ≠ z₀ := fun h => by
        subst h
        rw [Function.update_self] at hDz
        cases hDz
      rw [Function.update_of_ne hzz] at hDz
      exact Or.inr ⟨z, c, by dsimp only; rwa [Function.update_of_ne hzz], hat⟩
    · exact Or.inr ⟨z₀, c, by dsimp only; rwa [Function.update_self], hat⟩

omit [DecidableEq ι_MT] [Fintype ι_FS] in
private theorem bcsBadDBWith_stable_FS [Fintype Chal]
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          ¬ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀)) ∨
       (∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          bcsBadDBWith r extractTable toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀))) := by
  let D_FS₀ := Function.update D_FS z₀ none
  have hiff := bcsBadDBWith_update_FS_iff (r := r) extractTable toBits fsDecode doomed
    goodStep D_MT D_FS z₀
  have hzero_le : ((∅ : Finset Chal).card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) := by
    simp only [card_empty, Nat.cast_zero]; positivity
  by_cases hbase : bcsBadDBWith r extractTable toBits fsDecode doomed goodStep (D_MT, D_FS₀)
  · exact ⟨∅, hzero_le, Or.inr fun d₀ _ => (hiff d₀).mpr (Or.inl hbase)⟩
  · rcases hdec : fsDecode z₀ with ⟨x, rts, prevChals⟩
    let tr_MT := dbToTrace toBits D_MT
    let pref := (rts.dropLast.zip prevChals).mapIdx fun i (rt, c') => (extractTable i tr_MT rt, c')
    let π := extractTable (rts.length - 1) tr_MT (rts.getLastD [])
    by_cases hcond : 1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
        doomed x pref
    · obtain ⟨_, _, _, hdom⟩ := hcond
      refine ⟨univ.filter fun c : Chal => ¬ goodStep x pref π c, hε x pref π hdom,
        Or.inl fun d₀ hav hbad => ?_⟩
      rcases (hiff d₀).mp hbad with hb | ⟨c, hd₀, hat⟩
      · exact hbase hb
      · unfold bcsBadFSAtWith at hat
        rw [hdec] at hat
        exact hav c (mem_filter.mpr ⟨mem_univ _, hat.2.2.2.2⟩) hd₀
    · refine ⟨∅, hzero_le, Or.inl fun d₀ _ hbad => ?_⟩
      rcases (hiff d₀).mp hbad with hb | ⟨c, _, hat⟩
      · exact hbase hb
      · unfold bcsBadFSAtWith at hat
        rw [hdec] at hat
        exact hcond ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1⟩

/-- Global two-channel compressed-oracle stability bound for any bad event `Bad` equivalent to
`bcsBadDBWith` for a per-round table extractor `extractTable` that is invariant under single-slot
Merkle-database updates avoiding the target root and existing trace children. -/
theorem norm_projTwoDB_bcsBadDBWith_le [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal]
    {W : Type*} [Fintype W] (R_FS : QromRange Chal)
    (extractTable : ℕ → List (List Bool × List Bool) → List Bool → OracleTable d Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    (hextract : ∀ (i : ℕ) (D_MT : OracleDB ι_MT (BitString σ)) (q₀ : ι_MT) (y₀ : BitString σ)
      (rt : List Bool), List.ofFn y₀ ≠ rt →
      (∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
        List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) →
      extractTable i (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) rt =
        extractTable i (dbToTrace toBits (Function.update D_MT q₀ none)) rt)
    {Bad : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal → Prop} [DecidablePred Bad]
    (hBad : ∀ Ds, Bad Ds ↔ bcsBadDBWith r extractTable toBits fsDecode doomed goodStep Ds)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ) :
    ‖projTwoDB Bad (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) * ‖A.init‖ := by
  let Q₁ := schedCountChan1 A.sched k
  let Q₂ := schedCountChan2 A.sched k
  have hmain := norm_projTwoDB_compTwoRun_le (bitStringQromRange σ) R_FS Bad
    (fun h => by rcases (hBad _).mp h with ⟨_, _, _, hD, _, _⟩ | ⟨_, _, hD, _⟩ <;> cases hD)
    A k (3 * (Q₁ : ℝ) + (r : ℝ) * (Q₂ : ℝ)) (ε * (Fintype.card Chal : ℝ))
    (fun q₀ D_MT D_FS h1 h2 => by
      obtain ⟨F, hFc, h | h⟩ := bcsBadDBWith_stable_MT (r := r) extractTable toBits fsDecode doomed
        goodStep hextract Q₁ Q₂ q₀ D_MT D_FS h1 h2
      · exact ⟨F, hFc, Or.inl fun d₀ hav hb => h d₀ hav ((hBad _).mp hb)⟩
      · exact ⟨F, hFc, Or.inr fun d₀ hav => (hBad _).mpr (h d₀ hav)⟩)
    (fun z₀ D_MT D_FS _ _ => by
      obtain ⟨F, hFc, h | h⟩ := bcsBadDBWith_stable_FS (r := r) extractTable toBits fsDecode doomed
        goodStep hε0 hε z₀ D_MT D_FS
      · exact ⟨F, hFc, Or.inl fun d₀ hav hb => h d₀ hav ((hBad _).mp hb)⟩
      · exact ⟨F, hFc, Or.inr fun d₀ hav => (hBad _).mpr (h d₀ hav)⟩)
  have hcard1 : (Fintype.card (BitString σ) : ℝ) = (2 : ℝ) ^ σ := by
    rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hcard2_pos : (0 : ℝ) < (Fintype.card Chal : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hcard1, show 6 * (ε * (Fintype.card Chal : ℝ)) / (Fintype.card Chal : ℝ) = 6 * ε by
    field_simp [hcard2_pos.ne']] at hmain
  exact hmain

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] in
private theorem bcsBadDB_iff_bcsBadDBWith (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) :
    bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep Ds ↔
      bcsBadDBWith r (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt)
        toBits fsDecode doomed goodStep Ds := by
  refine or_congr_right (exists_congr fun z => exists_congr fun c => and_congr_right fun _ => ?_)
  unfold bcsBadFSAt bcsBadFSAtWith bcsExtractTranscript
  rcases fsDecode z with ⟨x, rts, prevChals⟩
  dsimp only
  have hmap : (rts.dropLast.zip prevChals).mapIdx
        (fun _ (rt, c') => (bcsExtractTable decSym defaultSym (dbToTrace toBits Ds.1) d rt, c')) =
      (rts.dropLast.zip prevChals).map
        (fun (rt, c') => (bcsExtractTable decSym defaultSym (dbToTrace toBits Ds.1) d rt, c')) :=
    List.ext_getElem (by simp only [List.length_mapIdx, List.length_map]) fun _ _ _ => by
      simp only [List.getElem_mapIdx, List.getElem_map]
  rw [hmap]

omit [DecidableEq ι_FS] in
/-- **Merkle-channel stability of `bcsBadDB`**: reusing
`Cslib.Crypto.Protocols.BCS.bcsForbiddenDigests`, on any database pair `(D_MT, D_FS)` with
`|dom(D_MT)| ≤ t_MT` and `|dom(D_FS)| ≤ t_FS`, there exists a forbidden digest set
`F : Finset (BitString σ)` of size `≤ 3 * t_MT + r * t_FS` outside which updating slot `q₀`
preserves `bcsBadDB`. -/
theorem bcsBadDB_stable_MT (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (t_MT t_FS : ℕ) (q₀ : ι_MT) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal)
    (h1 : (dbSupport D_MT).card ≤ t_MT) (h2 : (dbSupport D_FS).card ≤ t_FS) :
    ∃ F : Finset (BitString σ), (F.card : ℝ) ≤ 3 * (t_MT : ℝ) + (r : ℝ) * (t_FS : ℝ) ∧
      ((∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS)) ∨
       (∀ d₀ : Option (BitString σ), (∀ y ∈ F, d₀ ≠ some y) →
          bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (Function.update D_MT q₀ d₀, D_FS))) := by
  have hiff := bcsBadDB_iff_bcsBadDBWith (r := r) (d := d) (σ := σ) decSym defaultSym toBits
    fsDecode doomed goodStep
  obtain ⟨F, hFc, h | h⟩ := bcsBadDBWith_stable_MT (r := r)
    (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits fsDecode doomed goodStep
    (fun _ => bcsExtractTable_update_eq_of_avoid decSym defaultSym toBits)
    t_MT t_FS q₀ D_MT D_FS h1 h2
  · exact ⟨F, hFc, Or.inl fun d₀ hav hb => h d₀ hav ((hiff _).mp hb)⟩
  · exact ⟨F, hFc, Or.inr fun d₀ hav => (hiff _).mpr (h d₀ hav)⟩

open Classical in
omit [DecidableEq ι_MT] [Fintype ι_FS] in
/-- **Fiat–Shamir-channel stability of `bcsBadDB`**: if every doomed prefix escapes under `goodStep`
with probability at most `ε` (`|bad challenges| ≤ ε * |Chal|`), then `bcsBadDB` is stable on the
Fiat–Shamir channel with forbidden-set budget `ε * |Chal|`. -/
theorem bcsBadDB_stable_FS [Fintype Chal] (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D_MT : OracleDB ι_MT (BitString σ)) (D_FS : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀)) ∨
       (∀ d₀ : Option Chal, (∀ c ∈ F, d₀ ≠ some c) →
          bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep
              (D_MT, Function.update D_FS z₀ d₀))) := by
  have hiff := bcsBadDB_iff_bcsBadDBWith (r := r) (d := d) (σ := σ) decSym defaultSym toBits
    fsDecode doomed goodStep
  obtain ⟨F, hFc, h | h⟩ := bcsBadDBWith_stable_FS (r := r)
    (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits fsDecode doomed goodStep
    hε0 hε z₀ D_MT D_FS
  · exact ⟨F, hFc, Or.inl fun d₀ hav hb => h d₀ hav ((hiff _).mp hb)⟩
  · exact ⟨F, hFc, Or.inr fun d₀ hav => (hiff _).mpr (h d₀ hav)⟩

open Classical in
/-- **Global Compressed-Oracle Stability Bound for `bcsBadDB`**: after `k` interleaved queries with
`Q_MT = schedCountChan1 A.sched k` and `Q_FS = schedCountChan2 A.sched k`,
`‖projTwoDB bcsBadDB (compTwoRun A k)‖` is at most
`(Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε)) * ‖A.init‖`. -/
theorem norm_projTwoDB_bcsBadDB_le [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal]
    {W : Type*} [Fintype W] (R_FS : QromRange Chal)
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ) :
    ‖projTwoDB (bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep)
        (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) * ‖A.init‖ :=
  norm_projTwoDB_bcsBadDBWith_le (r := r) R_FS
    (fun _ tr rt => bcsExtractTable decSym defaultSym tr d rt) toBits fsDecode doomed goodStep
    (fun _ => bcsExtractTable_update_eq_of_avoid decSym defaultSym toBits)
    (bcsBadDB_iff_bcsBadDBWith decSym defaultSym toBits fsDecode doomed goodStep) hε0 hε A k

end BcsBadDB

end Cslib.Crypto.QROM
