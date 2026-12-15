/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set
public import CslibFrontier.Computability.CostedIR.WordRAM.Realize
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits

/-!
# Width-Uniform `MapOpsRealization` from Persistent AVL Maps

Wires the logarithmic-depth persistent AVL lookup (`mGetCode`/`mGet_execWithin` in
`PersistentMap.Get`) and path-copying balanced update (`mSetCode`/`mSet_execWithin` in
`PersistentMap.Set`) into `Cslib.Computability.CostedIR.MapOpsRealization` (part of `#2205`).

## Main definitions

- `Cslib.Computability.CostedIR.UniformOrdFamily`,
  `Cslib.Computability.CostedIR.UniformOrdFamily.CodeSizeBounded`: width-uniform comparator
  family contract and its code-size bound predicate.
- `Cslib.Computability.CostedIR.UniformOrdFamily.toMapOpsRealization`: persistent-AVL
  `MapOpsRealization` builder on `42 + rOrd` registers with `timeFactor = F.ordTimeFactor + 15`
  and `spaceFactor = F.ordSpaceFactor + 2`.
- `Cslib.Computability.CostedIR.natKeyOrd`, `Cslib.Computability.CostedIR.OrdRealization.nat`,
  `Cslib.Computability.CostedIR.UniformOrdFamily.nat`: built-in `.nat` comparator registration
  and width-uniform Word-RAM realization (`ordTimeFactor = 1`, `ordSpaceFactor = 0`, 4 assembled
  instructions per comparator, taking any `OI` and `BRep` without hypotheses).

## Main results

- `Cslib.Computability.CostedIR.UniformOrdFamily.toMapOpsRealization_codeSizeBounded`:
  capacity-independent `MapOpsRealization.CodeSizeBounded` certificate (lookup cap
  `eqCap + ltCap + 37`, update cap `eqCap + ltCap + balanceCode.size + 129`, relative to
  `balanceCode.size`).
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

/-! ## 1. Width-Uniform Comparator Family (`UniformOrdFamily`) -/

/-- Width-uniform family of certified `OrdRealization` comparators for every key type registered
in `keyOrd`, sharing a single width-independent `OrdCode rOrd` per key type with uniform linear
time and space multipliers `ordTimeFactor` and `ordSpaceFactor`. -/
structure UniformOrdFamily {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (rOrd : ℕ) where
  /-- Width-independent compiled comparator code for each registered key type. -/
  code : (k : Ty B) → (ord : MapKeyOrd O k) → keyOrd k = some ord → OrdCode rOrd
  /-- Every registered comparator satisfies `LawfulMapOrd`. -/
  lawful : ∀ (k : Ty B) (ord : MapKeyOrd O k), keyOrd k = some ord →
    LawfulMapOrd OI ord.eqE ord.ltE
  /-- Uniform linear instruction multiplier bounding `eqTime` and `ltTime`. -/
  ordTimeFactor : ℕ
  /-- Uniform linear arena-word multiplier bounding `eqSpace` and `ltSpace`. -/
  ordSpaceFactor : ℕ
  /-- Width-indexed `OrdRealization` certifying `code` at every physical word width `w`. -/
  realize : ∀ (w : ℕ) (k : Ty B) (ord : MapKeyOrd O k), keyOrd k = some ord →
    OrdRealization OI (BRep w) ord.eqE ord.ltE rOrd
  /-- At every width `w`, `realize w` certifies the shared width-independent `code`. -/
  toOrdCode_eq : ∀ w k ord h, (realize w k ord h).toOrdCode = code k ord h
  /-- Uniform linear bound on `eqTime`. -/
  eqTime_le : ∀ w k ord h, (realize w k ord h).eqTime ≤ ordTimeFactor * (ord.eqE.cost + 1)
  /-- Uniform linear bound on `ltTime`. -/
  ltTime_le : ∀ w k ord h, (realize w k ord h).ltTime ≤ ordTimeFactor * (ord.ltE.cost + 1)
  /-- Uniform linear bound on `eqSpace`. -/
  eqSpace_le : ∀ w k ord h, (realize w k ord h).eqSpace ≤ ordSpaceFactor * (ord.eqE.cost + 1)
  /-- Uniform linear bound on `ltSpace`. -/
  ltSpace_le : ∀ w k ord h, (realize w k ord h).ltSpace ≤ ordSpaceFactor * (ord.ltE.cost + 1)

/-- Uniform upper bound on the compiled comparator sizes `(eqCode.size, ltCode.size)` across all
registered key types in a `UniformOrdFamily`. -/
@[expose] def UniformOrdFamily.CodeSizeBounded {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOrd : ℕ}
    (F : UniformOrdFamily OI BRep keyOrd rOrd) (eqCap ltCap : ℕ) : Prop :=
  ∀ (k : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord),
    (F.code k ord h).eqCode.size ≤ eqCap ∧ (F.code k ord h).ltCode.size ≤ ltCap

/-! ## 2. Register Embedding and Budget Helpers -/

section Helpers

/-- Embed the `11 + rOrd` registers of `mGetCode` into the `42 + rOrd` registers of `mSetCode`,
aligning `(hp, res, root, key, zero, one)` with `mSetCode`'s caller registers and mapping the
comparator bank `11 + i` to `42 + i`. -/
private def mGetToSetMap (rOrd : ℕ) (i : Fin (11 + rOrd)) : Fin (42 + rOrd) :=
  if h0 : i.val < 4 then ⟨i.val, by omega⟩
  else if h1 : i.val < 11 then ⟨i.val + 1, by omega⟩
  else ⟨i.val + 31, by omega⟩

private theorem mGetToSetMap_injective (rOrd : ℕ) : Function.Injective (mGetToSetMap rOrd) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [mGetToSetMap] at hv
  split_ifs at hv <;> exact Fin.ext (by
    dsimp only at hv
    omega)

private theorem mGetTimeBudget_le_overhead (cap eqCost ltCost eqTime ltTime tf : ℕ)
    (heq : eqTime ≤ tf * (eqCost + 1)) (hlt : ltTime ≤ tf * (ltCost + 1)) :
    mGetTimeBudget cap eqTime ltTime ≤ (tf + 15) * mapGetOverhead cap eqCost ltCost := by
  simp only [mGetTimeBudget, mapGetOverhead]
  nlinarith [RAM.one_le_bitLength cap]

private theorem mGetSpaceBudget_le_overhead (cap eqCost ltCost eqSpace ltSpace sf : ℕ)
    (heq : eqSpace ≤ sf * (eqCost + 1)) (hlt : ltSpace ≤ sf * (ltCost + 1)) :
    mGetSpaceBudget cap eqSpace ltSpace ≤ (sf + 2) * mapGetOverhead cap eqCost ltCost := by
  simp only [mGetSpaceBudget, mapGetOverhead]
  nlinarith [RAM.one_le_bitLength cap]

private theorem mSetTimeBudget_le_overhead (cap eqCost ltCost eqTime ltTime tf : ℕ)
    (heq : eqTime ≤ tf * (eqCost + 1)) (hlt : ltTime ≤ tf * (ltCost + 1)) :
    mSetTimeBudget cap eqTime ltTime ≤ (tf + 15) * mapSetOverhead cap eqCost ltCost := by
  simp only [mSetTimeBudget, mapSetOverhead]
  nlinarith [RAM.one_le_bitLength cap]

private theorem mSetSpaceBudget_le_overhead (cap eqCost ltCost eqSpace ltSpace sf : ℕ)
    (heq : eqSpace ≤ sf * (eqCost + 1)) (hlt : ltSpace ≤ sf * (ltCost + 1)) :
    mSetSpaceBudget cap eqSpace ltSpace ≤ (sf + 2) * mapSetOverhead cap eqCost ltCost := by
  simp only [mSetSpaceBudget, mapSetOverhead]
  nlinarith [RAM.one_le_bitLength cap]

private theorem inputRegs_nodup_mSet (rOrd : ℕ) :
    List.Nodup [mSetRootReg rOrd, mSetKeyReg rOrd, mSetValReg rOrd,
      mSetHpReg rOrd, mSetZeroReg rOrd, mSetOneReg rOrd] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, Fin.ext_iff, mSetRootReg, mSetKeyReg, mSetValReg, mSetHpReg,
    mSetZeroReg, mSetOneReg]
  omega

private theorem map_fits_of_mapEquiv_mSetVal {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {cap W : ℕ} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}
    (hord : LawfulMapOrd OI eqE ltE) {l : List (k.denote S × v.denote S)}
    {key : k.denote S} {val : v.denote S}
    {t' : MapAVL (k.denote S) (v.denote S)}
    (ht'V : MapAVL.Valid OI ltE t') (ht'Cap : t'.numNodes ≤ cap)
    (hkFits' : ∀ p ∈ t'.toList, k.Fits S W p.1)
    (ht'Eq : MapEquiv OI eqE t'.toList (mSetVal OI cap eqE l key val))
    (hlF : (Ty.map cap k v).Fits S W l) (hkF : k.Fits S W key) (hvF : v.Fits S W val) :
    (Ty.map cap k v).Fits S (max W (RAM.bitLength cap)) t'.toList := by
  have hmSet : (Ty.map cap k v).Fits S (max W (RAM.bitLength cap))
      (mSetVal OI cap eqE l key val) := by
    simpa only [max_self] using Ty.fits_mSetVal OI eqE hlF hkF hvF
  refine ⟨(RAM.bitLength_mono (MapAVL.numNodes_eq_length_toList t' ▸ ht'Cap)).trans
      (le_max_right ..), fun p hp => ⟨Ty.fits_mono (le_max_left ..) k p.1 (hkFits' p hp), ?_⟩⟩
  have hlk : mapLookup OI eqE (mSetVal OI cap eqE l key val) p.1 = some p.2 :=
    (ht'Eq p.1).symm.trans (mapLookup_eq_some_of_pairwise hord.toLawfulMapEq
      (ht'V.1.mapWellFormed hord ht'Cap).2 hp)
  have hopt := Ty.fits_mapLookup OI eqE (fun q hq => (hmSet.2 q hq).2) p.1
  rw [hlk] at hopt
  exact hopt

end Helpers

/-! ## 3. `MapOpsRealization` Builder (`UniformOrdFamily.toMapOpsRealization`) -/

section MapOpsBuilder

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOrd : ℕ}

private theorem UniformOrdFamily.code_syntactic (F : UniformOrdFamily OI BRep keyOrd rOrd)
    (k : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord) :
    (F.code k ord h).eqCode.IsRandFree ∧ (F.code k ord h).ltCode.IsRandFree ∧
      ¬(F.code k ord h).eqCode.ReadsWidth ∧ ¬(F.code k ord h).ltCode.ReadsWidth := by
  let R := F.realize 0 k ord h
  have hEq : R.toOrdCode = F.code k ord h := F.toOrdCode_eq 0 k ord h
  exact ⟨hEq ▸ R.eq_isRandFree, hEq ▸ R.lt_isRandFree,
    hEq ▸ R.eq_not_readsWidth, hEq ▸ R.lt_not_readsWidth⟩

private theorem toMapOps_get_exec (F : UniformOrdFamily OI BRep keyOrd rOrd)
    (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
    (x : Data (42 + rOrd)) (l : List (k.denote S × v.denote S)) (key : k.denote S) (W : ℕ)
    (hvm : v.mapFree = true) (hpos : 1 ≤ x.regs (mSetHpReg rOrd))
    (hzero : x.regs (mSetZeroReg rOrd) = 0) (hone : x.regs (mSetOneReg rOrd) = 1)
    (hlF : (Ty.map cap k v).Fits S W l) (hkF : k.Fits S W key)
    (hW : max (ord.eqE.staticWidth W) (ord.ltE.staticWidth W) ≤ w)
    (hlV : ValMapValid OI keyOrd (BRep w) (x.regs (mSetHpReg rOrd)) x.mem (.map cap k v) l
      (x.regs (mSetRootReg rOrd)))
    (hkR : ValRep (BRep w) (x.regs (mSetHpReg rOrd)) x.mem k key (x.regs (mSetKeyReg rOrd)))
    (hSp : Fits w (x.regs (mSetHpReg rOrd) +
      (F.ordSpaceFactor + 2) * mapGetOverhead cap ord.eqE.cost ord.ltE.cost)) :
    ∃ y res,
      ExecWithin w ((mGetCode (F.code k ord h)).rename (mGetToSetMap rOrd)) x y
        ((F.ordTimeFactor + 15) * mapGetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs (mSetHpReg rOrd)) (x.regs (mSetHpReg rOrd))
        (y.regs (mSetHpReg rOrd)) x.mem y.mem ∧
      y.regs (mSetHpReg rOrd) ≤ x.regs (mSetHpReg rOrd) +
        (F.ordSpaceFactor + 2) * mapGetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.opt v) res ∧
      SemEquiv OI keyOrd (.opt v) res (mapLookup OI ord.eqE (l.take cap) key) ∧
      (Ty.opt v).Fits S W res ∧
      ValRep (BRep w) (y.regs (mSetHpReg rOrd)) y.mem (.opt v) res (y.regs (mSetResReg rOrd)) := by
  obtain ⟨ko, hko, t, hvt, hcap, htRep, hlist⟩ := hlV
  rw [h] at hko
  cases hko
  let R := F.realize w k ord h
  have hCode : R.toOrdCode = F.code k ord h := F.toOrdCode_eq w k ord h
  let f := mGetToSetMap rOrd
  have hf := mGetToSetMap_injective rOrd
  have hSpB := mGetSpaceBudget_le_overhead cap ord.eqE.cost ord.ltE.cost R.eqSpace R.ltSpace
    F.ordSpaceFactor (F.eqSpace_le w k ord h) (F.ltSpace_le w k ord h)
  have hTB := mGetTimeBudget_le_overhead cap ord.eqE.cost ord.ltE.cost R.eqTime R.ltTime
    F.ordTimeFactor (F.eqTime_le w k ord h) (F.ltTime_le w k ord h)
  have hf0 : f (mGetHpReg rOrd) = mSetHpReg rOrd := rfl
  have hf1 : f (mGetResReg rOrd) = mSetResReg rOrd := rfl
  have hf2 : f (mGetRootReg rOrd) = mSetRootReg rOrd := rfl
  have hf3 : f (mGetKeyReg rOrd) = mSetKeyReg rOrd := rfl
  have hf4 : f (mGetZeroReg rOrd) = mSetZeroReg rOrd := rfl
  have hf5 : f (mGetOneReg rOrd) = mSetOneReg rOrd := rfl
  obtain ⟨y₀, hy₀, hext₀, hsp₀, hopt₀⟩ := mGet_execWithin R (F.lawful k ord h) key hvt hcap
    (x.comap f) (by simpa [Data.comap_regs, hf0] using hpos)
    (by simpa [Data.comap_regs, hf4] using hzero)
    (by simpa [Data.comap_regs, hf5] using hone) hW hkF
    (fun p hp => (hlF.2 p (hlist ▸ hp)).1)
    (by simpa [Data.comap_regs, hf0] using (by fits : Fits w
      (x.regs (mSetHpReg rOrd) + mGetSpaceBudget cap R.eqSpace R.ltSpace)))
    (by simpa [Data.comap_regs, Data.comap_mem, hf0, hf3] using hkR)
    (by simpa [Data.comap_regs, Data.comap_mem, hf0, hf2] using htRep)
  set y := y₀.extend f x
  have hy0 : y.regs (mSetHpReg rOrd) = y₀.regs (mGetHpReg rOrd) :=
    Data.extend_regs_of_eq hf y₀ x (mGetHpReg rOrd) (mSetHpReg rOrd) hf0
  have hy1 : y.regs (mSetResReg rOrd) = y₀.regs (mGetResReg rOrd) :=
    Data.extend_regs_of_eq hf y₀ x (mGetResReg rOrd) (mSetResReg rOrd) hf1
  have htake : l.take cap = l :=
    List.take_of_length_le (hlist ▸ MapAVL.numNodes_eq_length_toList t ▸ hcap)
  refine ⟨y, mapLookup OI ord.eqE l key, (hCode ▸ hy₀.rename hf).mono hTB,
    by simpa only [Data.comap_regs, Data.comap_mem, hf0, ← hy0,
      show y.mem = y₀.mem from rfl] using hext₀,
    by
      rw [hy0]
      simp only [Data.comap_regs, hf0] at hsp₀
      omega,
    WellFormedVal.of_mapFree (t := .opt v) hvm _,
    by
      rw [htake]
      exact SemEquiv.refl (WellFormedVal.of_mapFree (t := .opt v) hvm _),
    Ty.fits_mapLookup OI ord.eqE (fun p hp => (hlF.2 p hp).2) key,
    by simpa only [hy0, hy1, hlist, show y.mem = y₀.mem from rfl] using hopt₀⟩

private theorem toMapOps_set_exec (F : UniformOrdFamily OI BRep keyOrd rOrd)
    (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
    (x : Data (42 + rOrd)) (l : List (k.denote S × v.denote S))
    (key : k.denote S) (val : v.denote S) (W : ℕ)
    (hpos : 1 ≤ x.regs (mSetHpReg rOrd))
    (hzero : x.regs (mSetZeroReg rOrd) = 0) (hone : x.regs (mSetOneReg rOrd) = 1)
    (hlF : (Ty.map cap k v).Fits S W l) (hkF : k.Fits S W key) (hvF : v.Fits S W val)
    (hW : max (max (ord.eqE.staticWidth W) (ord.ltE.staticWidth W)) (RAM.bitLength cap) ≤ w)
    (hlV : ValMapValid OI keyOrd (BRep w) (x.regs (mSetHpReg rOrd)) x.mem (.map cap k v) l
      (x.regs (mSetRootReg rOrd)))
    (hkR : ValRep (BRep w) (x.regs (mSetHpReg rOrd)) x.mem k key (x.regs (mSetKeyReg rOrd)))
    (hvR : ValRep (BRep w) (x.regs (mSetHpReg rOrd)) x.mem v val (x.regs (mSetValReg rOrd)))
    (hSp : Fits w (x.regs (mSetHpReg rOrd) +
      (F.ordSpaceFactor + 2) * mapSetOverhead cap ord.eqE.cost ord.ltE.cost)) :
    ∃ y res,
      ExecWithin w (mSetCode cap (F.code k ord h)) x y
        ((F.ordTimeFactor + 15) * mapSetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs (mSetHpReg rOrd)) (x.regs (mSetHpReg rOrd))
        (y.regs (mSetHpReg rOrd)) x.mem y.mem ∧
      y.regs (mSetHpReg rOrd) ≤ x.regs (mSetHpReg rOrd) +
        (F.ordSpaceFactor + 2) * mapSetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.map cap k v) res ∧
      SemEquiv OI keyOrd (.map cap k v) res (mSetVal OI cap ord.eqE l key val) ∧
      (Ty.map cap k v).Fits S (max W (RAM.bitLength cap)) res ∧
      ValRep (BRep w) (y.regs (mSetHpReg rOrd)) y.mem (.map cap k v) res
        (y.regs (mSetResReg rOrd)) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs (mSetHpReg rOrd)) y.mem (.map cap k v) res
        (y.regs (mSetResReg rOrd)) := by
  obtain ⟨ko, hko, t, hvt, hcap, htRep, hlist⟩ := hlV
  rw [h] at hko
  cases hko
  let R := F.realize w k ord h
  have hCode : R.toOrdCode = F.code k ord h := F.toOrdCode_eq w k ord h
  have hSpB := mSetSpaceBudget_le_overhead cap ord.eqE.cost ord.ltE.cost R.eqSpace R.ltSpace
    F.ordSpaceFactor (F.eqSpace_le w k ord h) (F.ltSpace_le w k ord h)
  have hTB := mSetTimeBudget_le_overhead cap ord.eqE.cost ord.ltE.cost R.eqTime R.ltTime
    F.ordTimeFactor (F.eqTime_le w k ord h) (F.ltTime_le w k ord h)
  obtain ⟨y, t', hy, hext, hsp, ht'V, ht'Cap, hkFits', ht'Eq, ht'Rep, ht'ValRep⟩ :=
    mSet_execWithin R (F.lawful k ord h) key val hvt hcap x hpos hzero hone
      ((le_max_left _ _).trans hW) (fits_of_bitLength_le ((le_max_right _ _).trans hW)) hkF
      (fun p hp => (hlF.2 p (hlist ▸ hp)).1) (by fits) hkR hvR htRep
  have hwf : WellFormedVal OI keyOrd (.map cap k v) t'.toList :=
    ⟨ord, h, ht'V.1.mapWellFormed (F.lawful k ord h) ht'Cap⟩
  refine ⟨y, t'.toList, (hCode ▸ hy).mono hTB, hext, by omega, hwf,
    ⟨ord, h, hlist ▸ ht'Eq⟩,
    map_fits_of_mapEquiv_mSetVal (F.lawful k ord h) ht'V ht'Cap hkFits' (hlist ▸ ht'Eq)
      hlF hkF hvF,
    ht'ValRep, ⟨ord, h, t', ht'V, ht'Cap, ht'Rep, rfl⟩⟩

/-- Construct a width-uniform `MapOpsRealization` on `42 + rOrd` registers from any
`UniformOrdFamily OI BRep keyOrd rOrd`, combining `mGetCode`/`mGet_execWithin` with
`mSetCode`/`mSet_execWithin`, with `timeFactor = F.ordTimeFactor + 15` and
`spaceFactor = F.ordSpaceFactor + 2`. -/
def UniformOrdFamily.toMapOpsRealization
    (F : UniformOrdFamily OI BRep keyOrd rOrd) :
    MapOpsRealization OI BRep keyOrd (42 + rOrd) where
  mapReg := mSetRootReg rOrd
  keyReg := mSetKeyReg rOrd
  valReg := mSetValReg rOrd
  resReg := mSetResReg rOrd
  hpReg := mSetHpReg rOrd
  zeroReg := mSetZeroReg rOrd
  oneReg := mSetOneReg rOrd
  inputRegs_nodup := inputRegs_nodup_mSet rOrd
  timeFactor := F.ordTimeFactor + 15
  spaceFactor := F.ordSpaceFactor + 2
  getCode _ k _ ord h := (mGetCode (F.code k ord h)).rename (mGetToSetMap rOrd)
  setCode cap k _ ord h := mSetCode cap (F.code k ord h)
  get_isRandFree _ k _ ord h :=
    have ⟨heq, hlt, _, _⟩ := F.code_syntactic k ord h
    Code.isRandFree_rename _ (mGet_isRandFree _ heq hlt)
  set_isRandFree cap k _ ord h :=
    have ⟨heq, hlt, _, _⟩ := F.code_syntactic k ord h
    mSet_isRandFree cap _ heq hlt
  get_not_readsWidth _ k _ ord h :=
    have ⟨_, _, heq, hlt⟩ := F.code_syntactic k ord h
    mt (Code.readsWidth_rename _ _).mp (mGet_not_readsWidth _ heq hlt)
  set_not_readsWidth cap k _ ord h :=
    have ⟨_, _, heq, hlt⟩ := F.code_syntactic k ord h
    mSet_not_readsWidth cap _ heq hlt
  get_exec w cap k v ord h x l key W _ hvm _ hpos hzero hone _ hlF hkF hW _ hlV hkR hSp :=
    toMapOps_get_exec F w cap k v ord h x l key W hvm hpos hzero hone hlF hkF hW hlV hkR hSp
  set_exec w cap k v ord h x l key val W _ _ _ hpos hzero hone _ hlF hkF hvF hW _ hlV hkR
      hvR hSp :=
    toMapOps_set_exec F w cap k v ord h x l key val W hpos hzero hone hlF hkF hvF hW hlV
      hkR hvR hSp

/-- Time factor of `F.toMapOpsRealization`. -/
@[simp] theorem UniformOrdFamily.toMapOpsRealization_timeFactor
    (F : UniformOrdFamily OI BRep keyOrd rOrd) :
    F.toMapOpsRealization.timeFactor = F.ordTimeFactor + 15 := by rfl

/-- Space factor of `F.toMapOpsRealization`. -/
@[simp] theorem UniformOrdFamily.toMapOpsRealization_spaceFactor
    (F : UniformOrdFamily OI BRep keyOrd rOrd) :
    F.toMapOpsRealization.spaceFactor = F.ordSpaceFactor + 2 := by rfl

/-- `UniformOrdFamily.CodeSizeBounded` yields capacity-independent
`MapOpsRealization.CodeSizeBounded` for `F.toMapOpsRealization`, with lookup cap
`eqCap + ltCap + 37` and update cap `eqCap + ltCap + balanceCode.size + 129` (relative to
`balanceCode.size`). -/
theorem UniformOrdFamily.toMapOpsRealization_codeSizeBounded
    (F : UniformOrdFamily OI BRep keyOrd rOrd) {eqCap ltCap : ℕ}
    (hSz : F.CodeSizeBounded eqCap ltCap) :
    F.toMapOpsRealization.CodeSizeBounded (eqCap + ltCap + 37)
      (eqCap + ltCap + balanceCode.size + 129) := by
  refine ⟨fun _ k _ ord h => ?_, fun cap k _ ord h => ?_⟩
  · obtain ⟨hEq, hLt⟩ := hSz k ord h
    dsimp only [UniformOrdFamily.toMapOpsRealization]
    rw [Code.size_rename, mGetCode_size]
    omega
  · obtain ⟨hEq, hLt⟩ := hSz k ord h
    dsimp only [UniformOrdFamily.toMapOpsRealization]
    rw [mSetCode_size]
    omega

end MapOpsBuilder

/-! ## 4. Built-in `.nat` Comparator (`OrdRealization.nat`, `UniformOrdFamily.nat`) -/

section NatComparator

/-- Comparator registration mapping `.nat` to `MapKeyOrd.nat O` and all other types to `none`. -/
@[expose] def natKeyOrd {B : Type} (O : OpSig B) : (k : Ty B) → Option (MapKeyOrd O k)
  | .nat => some (MapKeyOrd.nat O)
  | _ => none

private def natKeyOrdRec {B : Type} {O : OpSig B}
    {motive : (k : Ty B) → (ord : MapKeyOrd O k) → natKeyOrd O k = some ord → Sort*}
    (hnat : motive .nat (MapKeyOrd.nat O) rfl) :
    ∀ (k : Ty B) (ord : MapKeyOrd O k) (h : natKeyOrd O k = some ord), motive k ord h
  | .nat, _, rfl => hnat
  | .base _, _, h | .unit, _, h | .bool, _, h | .opt _, _, h | .prod _ _, _, h
  | .sum _ _, _, h | .list _, _, h | .map _ _ _, _, h => nomatch h

private theorem natKeyOrdRec_nat {B : Type} {O : OpSig B}
    {motive : (k : Ty B) → (ord : MapKeyOrd O k) → natKeyOrd O k = some ord → Sort*}
    (hnat : motive .nat (MapKeyOrd.nat O) rfl) :
    natKeyOrdRec hnat .nat (MapKeyOrd.nat O) rfl = hnat := rfl

private theorem natCmpBranch_exec {w : ℕ} (c : Cond 5) (p : Bool) (x : Data 5)
    (hone : x.regs 4 = 1) (hc : c.Holds x ↔ p = true) :
    ∃ y, ExecWithin (B := .standard) w
      (Code.branch c (.op (.copy 2 4)) (.op (.const 2 0))) x y 3 ∧
      PrefixFrame (x.regs 3) (x.regs 3) (y.regs 3) x.mem y.mem ∧
      y.regs 3 ≤ x.regs 3 ∧
      y.regs 2 = if p then 1 else 0 := by
  cases p
  · refine ⟨x.set 2 0,
      (Exec.branch_neg (by simp [hc]) (Exec.const (fits_zero w))).within.mono (by omega),
      PrefixFrame.refl le_rfl, le_rfl, by simp [Data.set]⟩
  · refine ⟨x.set 2 (x.regs 4),
      (Exec.branch_pos (hc.mpr rfl) Exec.copy).within.mono (by omega),
      PrefixFrame.refl le_rfl, le_rfl, by simp [Data.set, hone]⟩

/-- Width-uniform `OrdRealization` for `MapKeyOrd.nat` on 5 registers (`eqTime = ltTime = 3`,
`eqSpace = ltSpace = 0`), using a two-way branch (4 assembled instructions) that copies `oneReg`
on match and loads `0` otherwise (requiring no `Fits w 1` hypothesis). -/
@[expose] def OrdRealization.nat {B : Type} {S : SortInterp B} {O : OpSig B}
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
    have hc : (Cond.eq (0 : Fin 5) 1).Holds x ↔ decide (a = b) = true := by
      simp [Cond.Holds, haRep.1, hbRep.1]
    obtain ⟨y, hy, hfr, hhp, hres⟩ := natCmpBranch_exec (.eq 0 1) (decide (a = b)) x hone hc
    exact ⟨y, hy, hfr, hhp, by
      simpa [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get] using hres⟩
  lt_exec x a b _ _ hone _ _ _ haRep hbRep _ := by
    have hc : (Cond.lt (0 : Fin 5) 1).Holds x ↔ decide (a < b) = true := by
      simp [Cond.Holds, haRep.1, hbRep.1]
    obtain ⟨y, hy, hfr, hhp, hres⟩ := natCmpBranch_exec (.lt 0 1) (decide (a < b)) x hone hc
    exact ⟨y, hy, hfr, hhp, by
      simpa [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get] using hres⟩

/-- Built-in width-uniform Word-RAM comparator family for `.nat` keys (`natKeyOrd O`) on 5
registers with `ordTimeFactor = 1` and `ordSpaceFactor = 0`, taking any `OI` and `BRep` without
hypotheses. -/
def UniformOrdFamily.nat {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    UniformOrdFamily OI BRep (natKeyOrd O) 5 where
  code := natKeyOrdRec (OrdRealization.nat OI (BRep 0)).toOrdCode
  lawful := natKeyOrdRec (LawfulMapOrd.nat OI)
  ordTimeFactor := 1
  ordSpaceFactor := 0
  realize w := natKeyOrdRec (OrdRealization.nat OI (BRep w))
  toOrdCode_eq _ := natKeyOrdRec rfl
  eqTime_le _ := natKeyOrdRec (by
    rw [natKeyOrdRec_nat]
    simp [OrdRealization.nat, MapKeyOrd.nat, Expr.cost, Expr.v0, Expr.v1])
  ltTime_le _ := natKeyOrdRec (by
    rw [natKeyOrdRec_nat]
    simp [OrdRealization.nat, MapKeyOrd.nat, Expr.cost, Expr.v0, Expr.v1])
  eqSpace_le _ := natKeyOrdRec (by simp [natKeyOrdRec_nat, OrdRealization.nat])
  ltSpace_le _ := natKeyOrdRec (by simp [natKeyOrdRec_nat, OrdRealization.nat])

/-- Time factor of `UniformOrdFamily.nat`. -/
@[simp] theorem UniformOrdFamily.nat_ordTimeFactor {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    (UniformOrdFamily.nat OI BRep).ordTimeFactor = 1 := by rfl

/-- Space factor of `UniformOrdFamily.nat`. -/
@[simp] theorem UniformOrdFamily.nat_ordSpaceFactor {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    (UniformOrdFamily.nat OI BRep).ordSpaceFactor = 0 := by rfl

/-- `UniformOrdFamily.nat` has constant compiled comparator size `4` for both `eqCode` and
`ltCode`. -/
theorem UniformOrdFamily.nat_codeSizeBounded {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    (UniformOrdFamily.nat OI BRep).CodeSizeBounded 4 4 :=
  natKeyOrdRec (by
    dsimp only [UniformOrdFamily.nat]
    rw [natKeyOrdRec_nat]
    simp [OrdRealization.nat, Cslib.Program.Code.size])

end NatComparator

end Cslib.Computability.CostedIR
