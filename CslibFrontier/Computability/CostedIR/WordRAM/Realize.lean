/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.SemEquiv
public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Width
import Mathlib.Tactic.FinCases

/-!
# Width-Uniform Realization Contracts and `Memory.Prog` Bridge for `CostedIR`

Defines the width-uniform Word-RAM realization contracts consumed by whole-expression `CostedIR`
compilation (`UniformOpsRealization`, `MapOpsRealization`), the structural AVL map-validity
invariant (`ValMapValid`) aligning compiled map representations with `MapAVL.Valid` and
`MapAVL.Rep` (`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/AVL.lean`), and the
`Memory.Prog` / `by realize` bridge (`UniformOpsRealization.ofRealizes`,
`UniformOpsRealization.ofRealizesExact`) backed by `Cslib.WordRAM.Realization.Backend` and
`Cslib.WordRAM.Realization.stripRandCode`.

## Main definitions

- `ListMapValid`, `ValMapValid`: structural `MapAVL.Valid` / `MapAVL.Rep` invariant lifted across
  represented `CostedIR` values, vacuous on `Ty.mapFree` types and preserved by `PrefixFrame`.
- `UniformOpsRealization`, `UniformOpsRealization.empty`, `UniformOpsRealization.rename`,
  `UniformOpsRealization.CodeSizeBounded`: width-uniform atomic-operation realizations sharing one
  fixed `Code .standard r` across all word widths, with explicit per-operation assembled code-size
  bounds.
- `MapOpsRealization`, `MapOpsRealization.empty`, `MapOpsRealization.rename`,
  `MapOpsRealization.CodeSizeBounded`: width-uniform Word-RAM realization contract for persistent
  map lookup (`mGet`) and update (`mSet`) modulo `SemEquiv` and preserving `ValMapValid`, with
  explicit assembled code-size bounds.

## Main results

- `ValKeysDistinct.of_mapFree`: map-free types automatically satisfy `ValKeysDistinct`.
- `ListMapValid.of_forall`, `ListMapValid.frame`, `ValMapValid.of_mapFree`, `ValMapValid.frame`,
  `ValMapValid.mEmpty`, `ValMapValid.allocWords_some`, `ValMapValid.allocWords_pair`,
  `ValMapValid.allocSum_inl`, `ValMapValid.allocSum_inr`, `ValMapValid.allocCons`: frame
  preservation, map-free triviality, empty-map validity, and constructor execution certificates
  preserving `ValMapValid` (reusing the execution certificates in
  `CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`).
- `UniformOpsRealization.ofRealizes`, `UniformOpsRealization.ofRealizesExact`: lift finite
  families of `WordRAM.Realization.Realizes .standard` / `.exact` certificates (such as routines
  synthesized by `by realize`) into `UniformOpsRealization` via `WordRAM.Realization.Backend` and
  `WordRAM.Realization.stripRandCode`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## 1. Map-Free Precondition (`ValKeysDistinct.of_mapFree`) -/

/-- Every value of a map-free type automatically satisfies `ValKeysDistinct`. -/
theorem ValKeysDistinct.of_mapFree {B : Type} {S : SortInterp B} :
    ∀ {t : Ty B}, t.mapFree = true → ∀ (x : t.denote S), ValKeysDistinct t x
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => trivial
  | .opt t, hmf, some a => by
    simp only [Ty.mapFree] at hmf
    exact ValKeysDistinct.of_mapFree hmf a
  | .prod t u, hmf, (a, b) => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ⟨ValKeysDistinct.of_mapFree hmf.1 a, ValKeysDistinct.of_mapFree hmf.2 b⟩
  | .sum t u, hmf, .inl a => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValKeysDistinct.of_mapFree hmf.1 a
  | .sum t u, hmf, .inr b => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValKeysDistinct.of_mapFree hmf.2 b
  | .list t, hmf, xs => by
    simp only [Ty.mapFree] at hmf
    exact fun x _ => ValKeysDistinct.of_mapFree hmf x
  | .map _ _ _, hmf, _ => by simp [Ty.mapFree] at hmf

/-! ## 2. Structural AVL Map-Validity Invariant (`ListMapValid`, `ValMapValid`) -/

/-- Lift an element-pointer predicate `P` along the 3-word `[head, tail, length]` cons chain of a
represented list in `mem`. -/
@[expose] def ListMapValid {α : Type} (mem : ℕ → ℕ) (P : α → ℕ → Prop) : List α → ℕ → Prop
  | [], _ => True
  | a :: xs, ptr => P a (mem ptr) ∧ ListMapValid mem P xs (mem (ptr + 1))

/-- If `P` holds everywhere, `ListMapValid` holds for every list and pointer. -/
theorem ListMapValid.of_forall {α : Type} {mem : ℕ → ℕ} {P : α → ℕ → Prop}
    (hP : ∀ a p, P a p) : ∀ (xs : List α) (ptr : ℕ), ListMapValid mem P xs ptr
  | [], _ => trivial
  | _ :: xs, _ => ⟨hP _ _, ListMapValid.of_forall hP xs _⟩

private theorem frame_cell {hp hp' ptr len w0 : ℕ} {mem mem' : ℕ → ℕ}
    {vs : Fin len → ℕ} {P Q : ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hb : ptr + len ≤ hp) (hcell : (Block.mk ptr len).Realizes mem vs)
    (i : Fin len) (hi : vs i = w0)
    (hP : P (mem (ptr + i.val))) (hPQ : P w0 → Q w0) :
    Q (mem' (ptr + i.val)) := by
  have h0 : mem (ptr + i.val) = w0 := (hcell i).trans hi
  have h1 : mem' (ptr + i.val) = w0 := (hext.realizes_block hb hcell i).trans hi
  exact h1 ▸ hPQ (h0 ▸ hP)

/-- `ListMapValid` is preserved across append-only prefix frames and monotone element predicates on
any `ListRep`-represented list. -/
theorem ListMapValid.frame {α : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {R : α → ℕ → Prop} {P P' : α → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hP : ∀ a p, R a p → P a p → P' a p) :
    ∀ {xs : List α} {ptr : ℕ},
      ListRep w hp mem R xs ptr → ListMapValid mem P xs ptr → ListMapValid mem' P' xs ptr
  | _, _, .nil, _ => trivial
  | _, _, .cons _ hbound _ _ hcell hhd htl, ⟨ha, hxs⟩ =>
    ⟨frame_cell hext hbound hcell 0 rfl ha (hP _ _ hhd),
     frame_cell hext hbound hcell 1 rfl hxs (ListMapValid.frame hext hP htl)⟩

/-- Structural `MapAVL.Valid` / `MapAVL.Rep` invariant for represented `CostedIR` values under
registered key comparators `keyOrd`. Vacuous on all `Ty.mapFree` types (`ValMapValid.of_mapFree`);
at `.map cap k v`, asserts that `ptr` represents a balanced, BST-ordered `MapAVL` within `cap`
whose in-order traversal is `l`, matching
`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/Get.lean` (`mGet_execWithin`) and
balanced persistent `mSet` realizations. -/
@[expose] def ValMapValid {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    {w : ℕ} (BRep : BaseRepr S w) (hp : ℕ) (mem : ℕ → ℕ) :
    (t : Ty B) → t.denote S → ℕ → Prop
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => True
  | .opt _, none, _ => True
  | .opt t, some a, ptr => ValMapValid OI keyOrd BRep hp mem t a (mem ptr)
  | .prod t u, (a, b), ptr =>
      ValMapValid OI keyOrd BRep hp mem t a (mem ptr) ∧
      ValMapValid OI keyOrd BRep hp mem u b (mem (ptr + 1))
  | .sum t _, .inl a, ptr => ValMapValid OI keyOrd BRep hp mem t a (mem (ptr + 1))
  | .sum _ u, .inr b, ptr => ValMapValid OI keyOrd BRep hp mem u b (mem (ptr + 1))
  | .list t, xs, ptr => ListMapValid mem (ValMapValid OI keyOrd BRep hp mem t) xs ptr
  | .map cap k v, l, ptr =>
      ∃ ko, keyOrd k = some ko ∧
        ∃ t : MapAVL (k.denote S) (v.denote S),
          MapAVL.Valid OI ko.ltE t ∧ t.numNodes ≤ cap ∧
          MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr ∧
          MapAVL.toList t = l

/-- Every value of a map-free type automatically satisfies `ValMapValid`. -/
theorem ValMapValid.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w : ℕ} {BRep : BaseRepr S w} {hp : ℕ} {mem : ℕ → ℕ} :
    ∀ {t : Ty B}, t.mapFree = true → ∀ (x : t.denote S) (ptr : ℕ),
      ValMapValid OI keyOrd BRep hp mem t x ptr
  | .base _, _, _, _ | .unit, _, (), _ | .bool, _, _, _ | .nat, _, _, _ => trivial
  | .opt _, _, none, _ => trivial
  | .opt t, hmf, some a, ptr => by
    simp only [Ty.mapFree] at hmf
    exact ValMapValid.of_mapFree hmf a (mem ptr)
  | .prod t u, hmf, (a, b), ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ⟨ValMapValid.of_mapFree hmf.1 a (mem ptr), ValMapValid.of_mapFree hmf.2 b (mem (ptr + 1))⟩
  | .sum t u, hmf, .inl a, ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValMapValid.of_mapFree hmf.1 a (mem (ptr + 1))
  | .sum t u, hmf, .inr b, ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValMapValid.of_mapFree hmf.2 b (mem (ptr + 1))
  | .list t, hmf, xs, ptr => by
    simp only [Ty.mapFree] at hmf
    exact ListMapValid.of_forall (ValMapValid.of_mapFree hmf) xs ptr
  | .map _ _ _, hmf, _, _ => by simp [Ty.mapFree] at hmf

/-- `ValMapValid` is preserved across append-only prefix frames on `ValRep`-represented values. -/
theorem ValMapValid.frame {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w hp hp' : ℕ} {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w}
    (hext : PrefixFrame hp hp hp' mem mem') :
    ∀ {t : Ty B} {x : t.denote S} {ptr : ℕ},
      ValRep BRep hp mem t x ptr →
      ValMapValid OI keyOrd BRep hp mem t x ptr →
      ValMapValid OI keyOrd BRep hp' mem' t x ptr
  | .base _, _, _, _, _ | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => trivial
  | .opt _, none, _, _, _ => trivial
  | .opt _, some _, _, ⟨_, hb, _, _, hcell, ha⟩, hval =>
    frame_cell hext hb hcell 0 rfl hval (ValMapValid.frame hext ha)
  | .prod _ _, (_, _), _, ⟨_, hb, _, _, _, hcell, ha, hbr⟩, ⟨hva, hvb⟩ =>
    ⟨frame_cell hext hb hcell 0 rfl hva (ValMapValid.frame hext ha),
     frame_cell hext hb hcell 1 rfl hvb (ValMapValid.frame hext hbr)⟩
  | .sum _ _, .inl _, _, ⟨_, hb, _, _, hcell, ha⟩, hval =>
    frame_cell hext hb hcell 1 rfl hval (ValMapValid.frame hext ha)
  | .sum _ _, .inr _, _, ⟨_, hb, _, _, hcell, hbr⟩, hval =>
    frame_cell hext hb hcell 1 rfl hval (ValMapValid.frame hext hbr)
  | .list _, _, _, hrep, hval =>
    ListMapValid.frame hext (fun _ _ h => ValMapValid.frame hext h) hrep hval
  | .map _ _ _, _, _, _, ⟨ko, hko, t, hvt, hcap, htRep, hlist⟩ =>
    ⟨ko, hko, t, hvt, hcap,
      htRep.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext), hlist⟩

/-- The empty map `[]` represented at `0` satisfies `ValMapValid` whenever `keyOrd k = some ko`. -/
theorem ValMapValid.mEmpty {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w : ℕ} {BRep : BaseRepr S w} {hp cap : ℕ} {mem : ℕ → ℕ} {k v : Ty B}
    {ko : MapKeyOrd O k} (hko : keyOrd k = some ko) :
    ValMapValid OI keyOrd BRep hp mem (.map cap k v) [] 0 :=
  ⟨ko, hko, .nil, ⟨trivial, trivial, trivial⟩, Nat.zero_le cap, .nil, rfl⟩

private theorem allocWords_read {k w r n : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) {x y : Data r}
    (he : Exec w (allocWords hp dst cursor one fields) x y n)
    (hone_ne : one ≠ cursor) (hfields_ne : ∀ i, fields i ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp)
    (hhp_cur : hp ≠ cursor) (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + k)) :
    (Block.mk (y.regs dst) k).Realizes y.mem (fun i => x.regs (fields i)) := by
  obtain ⟨y', hy', -, -, -, -, hcell, -⟩ :=
    allocWords_exec hp dst cursor one fields x hone_ne hfields_ne hdst_cur hdst_one
      hdst_hp hhp_cur hone hfit
  obtain ⟨rfl, -⟩ := he.unique hy'
  exact hcell

/-- Allocate `some a` via `allocWords` in `5` exact instructions, preserving both `ValRep` and
`ValMapValid`. -/
theorem ValMapValid.allocWords_some {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S}
    (hp dst cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (hsrc_cur : src ≠ cursor) (hdst_cur : dst ≠ cursor)
    (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![src]) x y 5 ∧
      y.regs hp = x.regs hp + 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.opt t) (some a) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.opt t) (some a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hyhp, hext, hrep, hyregs⟩ :=
    ValRep.allocWords_some hp dst cursor one src x hpos hone_ne hsrc_cur hdst_cur hdst_one
      hdst_hp hhp_cur hone hfit ha
  have h0 : y.mem (y.regs dst) = x.regs src :=
    allocWords_read hp dst cursor one ![src] hy hone_ne (fun i => by fin_cases i; exact hsrc_cur)
      hdst_cur hdst_one hdst_hp hhp_cur hone hfit 0
  exact ⟨y, hy, hyhp, hext, hrep,
    by simpa only [ValMapValid, h0] using ValMapValid.frame hext ha hva, hyregs⟩

/-- Allocate `(a, b)` via `allocWords` in `7` exact instructions, preserving both `ValRep` and
`ValMapValid`. -/
theorem ValMapValid.allocWords_pair {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {a : t.denote S} {b : u.denote S}
    (hp dst cursor one srcA srcB : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (hA_cur : srcA ≠ cursor) (hB_cur : srcB ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs srcA))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs srcB))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs srcA))
    (hvb : ValMapValid OI keyOrd BRep (x.regs hp) x.mem u b (x.regs srcB)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![srcA, srcB]) x y 7 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.prod t u) (a, b) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.prod t u) (a, b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hyhp, hext, hrep, hyregs⟩ :=
    ValRep.allocWords_pair hp dst cursor one srcA srcB x hpos hone_ne hA_cur hB_cur hdst_cur
      hdst_one hdst_hp hhp_cur hone hfit ha hb
  have hcell := allocWords_read hp dst cursor one ![srcA, srcB] hy hone_ne
    (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hone hfit
  have h0 : y.mem (y.regs dst) = x.regs srcA := hcell 0
  have h1 : y.mem (y.regs dst + 1) = x.regs srcB := hcell 1
  exact ⟨y, hy, hyhp, hext, hrep,
    ⟨h0 ▸ ValMapValid.frame hext ha hva, h1 ▸ ValMapValid.frame hext hb hvb⟩, hyregs⟩

private theorem allocSum_valid {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S} {Q : Data r → Prop}
    (isRight : Bool) (hp dst tag cursor one src : Fin r) (x : Data r)
    (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (htag_fit : Fits w (if isRight then 1 else 0))
    (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs src))
    (hexec : ∃ y, Exec w (allocSum isRight hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      Q y ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j) :
    ∃ y, Exec w (allocSum isRight hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      Q y ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem t a (y.mem (y.regs dst + 1)) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hyhp, hext, hQ, hyregs⟩ := hexec
  obtain ⟨y', hy', -, -, -, hcell, -⟩ :=
    allocSum_exec isRight hp dst tag cursor one src x hone_ne htag_cur hsrc_cur htag_one htag_hp
      htag_src hdst_cur hdst_one hdst_hp hhp_cur hone htag_fit hfit
  obtain ⟨rfl, -⟩ := hy.unique hy'
  have h1 : y.mem (y.regs dst + 1) = x.regs src := hcell 1
  exact ⟨y, hy, hyhp, hext, hQ, h1 ▸ ValMapValid.frame hext ha hva, hyregs⟩

/-- Allocate `Sum.inl a` via `allocSum false` in `8` exact instructions, preserving both `ValRep`
and `ValMapValid`. -/
theorem ValMapValid.allocSum_inl {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {a : t.denote S}
    (hp dst tag cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocSum false hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inl a) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.sum t u) (.inl a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j :=
  allocSum_valid false hp dst tag cursor one src x hone_ne htag_cur hsrc_cur htag_one htag_hp
    htag_src hdst_cur hdst_one hdst_hp hhp_cur hone (fits_zero w) hfit ha hva
    (ValRep.allocSum_inl hp dst tag cursor one src x hpos hone_ne htag_cur hsrc_cur htag_one
      htag_hp htag_src hdst_cur hdst_one hdst_hp hhp_cur hone hfit ha)

/-- Allocate `Sum.inr b` via `allocSum true` in `8` exact instructions, preserving both `ValRep`
and `ValMapValid`. -/
theorem ValMapValid.allocSum_inr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {b : u.denote S}
    (hp dst tag cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs src))
    (hvb : ValMapValid OI keyOrd BRep (x.regs hp) x.mem u b (x.regs src)) :
    ∃ y, Exec w (allocSum true hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inr b) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.sum t u) (.inr b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j :=
  allocSum_valid true hp dst tag cursor one src x hone_ne htag_cur hsrc_cur htag_one htag_hp
    htag_src hdst_cur hdst_one hdst_hp hhp_cur hone (by simpa using hfit.of_le (by omega)) hfit
    hb hvb
    (ValRep.allocSum_inr hp dst tag cursor one src x hpos hone_ne htag_cur hsrc_cur htag_one
      htag_hp htag_src hdst_cur hdst_one hdst_hp hhp_cur hone hfit hb)

/-- Execute `allocCons` within `15` instructions, preserving both `ValRep` and `ValMapValid` across
list consing by reusing `ValRep.allocCons_execWithin` and `ValMapValid.frame`. -/
theorem ValMapValid.allocCons {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S} {xs : List (t.denote S)}
    (hp dst len cursor zero one hd tl : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (hone_len : one ≠ len)
    (hhp_cur : hp ≠ cursor) (hhp_len : hp ≠ len) (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one)
    (hdst_hp : dst ≠ hp) (hhd_cur : hd ≠ cursor) (hhd_len : hd ≠ len) (htl_cur : tl ≠ cursor)
    (htl_len : tl ≠ len) (hlen_cur : len ≠ cursor)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hfitHp : Fits w (x.regs hp + 3)) (hfitLen : Fits w (xs.length + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs hd))
    (hxs : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs tl))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs hd))
    (hvxs : ValMapValid OI keyOrd BRep (x.regs hp) x.mem (.list t) xs (x.regs tl)) :
    ∃ y, ExecWithin w (allocCons hp dst len cursor zero one hd tl) x y 15 ∧
      y.regs hp = x.regs hp + 3 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (a :: xs) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.list t) (a :: xs) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ len → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hyhp, hext, hrep, h0, h1, hyregs⟩ :=
    ValRep.allocCons_execWithin hp dst len cursor zero one hd tl x hpos hone_ne hone_len hhp_cur
      hhp_len hdst_cur hdst_one hdst_hp hhd_cur hhd_len htl_cur htl_len hlen_cur hzero hone hfitHp
      hfitLen ha hxs
  exact ⟨y, hy, hyhp, hext, hrep,
    ⟨h0 ▸ ValMapValid.frame hext ha hva, h1 ▸ ValMapValid.frame hext hxs hvxs⟩, hyregs⟩

/-! ## 3. Width-Uniform Atomic Operation Realization (`UniformOpsRealization`) -/

/-- Width-uniform Word-RAM realization of an atomic operation signature `O : OpSig B`: one fixed
`code : O.Op → Code .standard r`, one `timeFactor`, and one `spaceFactor` valid across every word
width `w` on `Data.Bounded w` states. This is the uniform contract consumed by `CostedIR`
compilation to flat Word-RAM programs and multi-tape Turing machines, and populated from
`WordRAM.Realization.Realizes` via `UniformOpsRealization.ofRealizes` /
`UniformOpsRealization.ofRealizesExact`. -/
structure UniformOpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) (r : ℕ) where
  /-- Register holding the input argument word. -/
  argReg : Fin r
  /-- Register receiving the output result word. -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Input registers `[argReg, hpReg, oneReg]` are pairwise distinct. -/
  inputRegs_nodup : List.Nodup [argReg, hpReg, oneReg]
  /-- Linear instruction-count multiplier per unit of `O.cost o + 1`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier per unit of `O.cost o + 1`. -/
  spaceFactor : ℕ
  /-- Fixed width-independent Word-RAM routine for each atomic operation tag. -/
  code : O.Op → Code .standard r
  /-- Every routine is deterministic (`rand`-free). -/
  isRandFree : ∀ o, (code o).IsRandFree
  /-- Every routine is independent of the physical word width `w`. -/
  not_readsWidth : ∀ o, ¬(code o).ReadsWidth
  /-- Execution certificate valid uniformly across all widths `w` on bounded data `x`. -/
  exec : ∀ (w : ℕ) (o : O.Op) (x : Data r) (a : (O.dom o).denote S) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (O.dom o).Fits S W a →
    W + O.widthDelta o ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (O.dom o) a (x.regs argReg) →
    Fits w (x.regs hpReg + spaceFactor * (O.cost o + 1)) →
    ∃ y,
      ExecWithin w (code o) x y (timeFactor * (O.cost o + 1)) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (O.cod o) (OI.eval o a) (y.regs resReg)

/-- Trivial `UniformOpsRealization` for an empty atomic-operation signature (`IsEmpty O.Op`). -/
@[expose] def UniformOpsRealization.empty {B : Type} {S : SortInterp B}
    {O : OpSig B} (hE : IsEmpty O.Op) (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    UniformOpsRealization OI BRep 4 where
  argReg := 0
  resReg := 1
  hpReg := 2
  oneReg := 3
  inputRegs_nodup := by decide
  timeFactor := 1
  spaceFactor := 0
  code o := hE.elim o
  isRandFree o := hE.elim o
  not_readsWidth o := hE.elim o
  exec _ o := hE.elim o

/-- Embed a `UniformOpsRealization` into a larger register file along an injective map `f`. -/
@[expose] def UniformOpsRealization.rename {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} {r r' : ℕ}
    (R : UniformOpsRealization OI BRep r) (f : Fin r → Fin r') (hf : f.Injective) :
    UniformOpsRealization OI BRep r' where
  argReg := f R.argReg
  resReg := f R.resReg
  hpReg := f R.hpReg
  oneReg := f R.oneReg
  inputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using R.inputRegs_nodup.map hf
  timeFactor := R.timeFactor
  spaceFactor := R.spaceFactor
  code o := (R.code o).rename f
  isRandFree o := by exact Code.isRandFree_rename f (R.isRandFree o)
  not_readsWidth o := by exact mt (Code.readsWidth_rename f (R.code o)).mp (R.not_readsWidth o)
  exec w o x a W hbdd hpos hone haFits hW haRep hSpace := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, hy, hext, hsp, hres⟩ :=
      R.exec w o (x.comap f) a W hbdd' hpos hone haFits hW haRep hSpace
    refine ⟨y.extend f x, hy.rename hf, ?_, ?_, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl,
        Data.extend_regs_of_eq hf y x R.resReg (f R.resReg) rfl, Data.extend_mem] using hres

/-- Explicit assembled code-size cap `(R.code o).size ≤ cap o` for stating uniform program-size
bounds across parameterized families or infinite operation signatures. -/
@[expose] def UniformOpsRealization.CodeSizeBounded {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} {r : ℕ}
    (R : UniformOpsRealization OI BRep r) (cap : O.Op → ℕ) : Prop :=
  ∀ o, (R.code o).size ≤ cap o

/-- Register renaming preserves `UniformOpsRealization.CodeSizeBounded` exactly. -/
theorem UniformOpsRealization.CodeSizeBounded.rename_iff {B : Type} {S : SortInterp B}
    {O : OpSig B} {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} {r r' : ℕ}
    (R : UniformOpsRealization OI BRep r) (f : Fin r → Fin r') (hf : f.Injective)
    (cap : O.Op → ℕ) :
    (R.rename f hf).CodeSizeBounded cap ↔ R.CodeSizeBounded cap := by
  simp only [UniformOpsRealization.CodeSizeBounded, UniformOpsRealization.rename, Code.size_rename]

/-- Lift a finite family of `WordRAM.Realization.Realizes .standard` certificates (for example,
`Memory.Prog` operations certified with `by realize`) into a width-uniform
`CostedIR.UniformOpsRealization` over one shared register file, reusing
`WordRAM.Realization.Backend` for certificate choice, register layout, exchange factor, and native
execution on live prepared inputs, with one spare register for `oneReg` and `stripRandCode` for
deterministic `.rand` erasure. -/
theorem UniformOpsRealization.ofRealizes {B : Type} {S : SortInterp B} {O : OpSig B}
    [Finite O.Op] (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (prog : O.Op → ℕ → Memory.Prog ℕ)
    (safe : O.Op → ℕ → ℕ → Memory.State → Prop)
    (work : O.Op → ℕ → Memory.State → ℕ)
    (costFactor spaceFactor : ℕ)
    (hreal : ∀ o, Realizes .standard (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)) (safe o) (work o))
    (hspec : ∀ (w : ℕ) (o : O.Op) (s : Memory.State) (ptr : ℕ) (a : (O.dom o).denote S) (W : ℕ),
      Memory.WellFormed w s →
      1 ≤ s.frontier →
      (O.dom o).Fits S W a →
      W + O.widthDelta o ≤ w →
      ValRep (BRep w) s.frontier s.mem (O.dom o) a ptr →
      Fits w (s.frontier + spaceFactor * (O.cost o + 1)) →
      safe o w ptr s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog o ptr)) ∧
      memoryCost (prog o ptr) s + work o ptr s + 1 ≤ costFactor * (O.cost o + 1) ∧
      let s' := (Memory.spec w).clientState s (prog o ptr)
      let res := (Memory.spec w).clientResult s (prog o ptr)
      PrefixFrame s.frontier s.frontier s'.frontier s.mem s'.mem ∧
      s'.frontier ≤ s.frontier + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) s'.frontier s'.mem (O.cod o) (OI.eval o a) res) :
    ∃ r, Nonempty (UniformOpsRealization OI BRep r) := by
  classical
  by_cases hne : Nonempty O.Op
  swap
  · exact ⟨4, ⟨UniformOpsRealization.empty (not_nonempty_iff.mp hne) OI BRep⟩⟩
  obtain ⟨o₀⟩ := hne
  have : Fintype O.Op := Fintype.ofFinite O.Op
  let C : O.Op → Certificate .standard := fun o => Certificate.ofRealizes (hreal o)
  let rB : ℕ := Backend.registers C
  let r : ℕ := rB + 1
  have hinj : Function.Injective (Fin.castSucc : Fin rB → Fin r) := Fin.castSucc_injective rB
  let hpR : Fin r := (Backend.frontier C).castSucc
  let argR : Fin r := (Backend.src C o₀ 0).castSucc
  let resR : Fin r :=
    (Backend.tmp C o₀ (Fin.castAdd ((C o₀).realizes.scratchSize + 1) 0)).castSucc
  let oneR : Fin r := Fin.last rB
  refine ⟨r, ⟨{
    argReg := argR, resReg := resR, hpReg := hpR, oneReg := oneR
    inputRegs_nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨hinj.ne (Backend.src_ne_frontier C o₀ 0), Fin.castSucc_ne_last _⟩,
        Fin.castSucc_ne_last _⟩
    timeFactor := Backend.factor C * costFactor, spaceFactor := spaceFactor
    code := fun o => stripRandCode ((Backend.code C o).rename Fin.castSucc)
    isRandFree := fun o => isRandFree_stripRandCode _
    not_readsWidth := fun o =>
      not_readsWidth_stripRandCode <|
        mt (Code.readsWidth_rename Fin.castSucc (Backend.code C o)).mp
          ((C o).realizes.code_spec (Backend.frontier C) (Backend.src C o) (Backend.tmp C o)
            (Backend.tmp_injective C o) (Backend.src_ne_tmp C o o) (Backend.tmp_ne_frontier C o)
            (Backend.src_ne_frontier C o)).1
    exec := fun w o x a W hbdd hpos _ haFits hW haRep hSpace => by
      let xB : Data rB := x.comap Fin.castSucc
      have hxB : xB.Bounded w := ⟨fun i => hbdd.1 i.castSucc, hbdd.2⟩
      obtain ⟨hsafe, hvh, hcost, hext, hsp, hval⟩ :=
        hspec w o (memoryState (Backend.frontier C) xB) (x.regs argR) a W
          (wellFormed_memoryState hxB) hpos haFits hW haRep hSpace
      have hin : xB.regs ∘ Backend.src C o = (C o).input (x.regs argR) := by
        funext i; fin_cases i
        exact congrArg x.regs (congrArg Fin.castSucc (Backend.src_eq_of_val_eq C o o₀ rfl))
      obtain ⟨yB, n, heB, hn, hmem, hout, -, -⟩ :=
        Backend.exists_exec_live C o (x.regs argR) hxB hin hsafe hvh
      have htime : n ≤ Backend.factor C * costFactor * (O.cost o + 1) :=
        hn.trans <| (Nat.mul_le_mul_left (Backend.factor C) hcost).trans_eq (Nat.mul_assoc ..).symm
      let y : Data r := yB.extend Fin.castSucc x
      have hyHp : y.regs hpR = ((Memory.spec w).clientState
          (memoryState (Backend.frontier C) xB) (prog o (x.regs argR))).frontier := by
        rw [Data.extend_regs_of_eq hinj yB x (Backend.frontier C) hpR rfl]
        exact congrArg Memory.State.frontier hmem
      have hyMem : y.mem = ((Memory.spec w).clientState
          (memoryState (Backend.frontier C) xB) (prog o (x.regs argR))).mem :=
        congrArg Memory.State.mem hmem
      have hyRes : y.regs resR = (Memory.spec w).clientResult
          (memoryState (Backend.frontier C) xB) (prog o (x.regs argR)) := by
        have htmp : (Backend.tmp C o (Fin.castAdd ((C o).realizes.scratchSize + 1) 0)).castSucc =
            resR := congrArg Fin.castSucc (Backend.tmp_eq_of_val_eq C o o₀ rfl)
        rw [Data.extend_regs_of_eq hinj yB x _ resR htmp]
        exact hout 0
      exact ⟨y, execWithin_stripRandCode (ExecWithin.rename hinj ⟨n, htime, heB⟩),
        hyHp ▸ hyMem ▸ hext, hyHp ▸ hsp, hyHp ▸ hyMem ▸ hyRes ▸ hval⟩ }⟩⟩

/-- Lift a finite family of `Realizes .exact` certificates (as produced directly by `by realize`
on allocating `Memory.Prog` routines) into `CostedIR.UniformOpsRealization` via
`Realizes.mapSimulates Basis.Simulates.exactStandard`. -/
theorem UniformOpsRealization.ofRealizesExact {B : Type} {S : SortInterp B} {O : OpSig B}
    [Finite O.Op] (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (prog : O.Op → ℕ → Memory.Prog ℕ)
    (safe : O.Op → ℕ → ℕ → Memory.State → Prop)
    (work : O.Op → ℕ → Memory.State → ℕ)
    (costFactor spaceFactor : ℕ)
    (hreal : ∀ o, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)) (safe o) (work o))
    (hspec : ∀ (w : ℕ) (o : O.Op) (s : Memory.State) (ptr : ℕ) (a : (O.dom o).denote S) (W : ℕ),
      Memory.WellFormed w s →
      1 ≤ s.frontier →
      (O.dom o).Fits S W a →
      W + O.widthDelta o ≤ w →
      ValRep (BRep w) s.frontier s.mem (O.dom o) a ptr →
      Fits w (s.frontier + spaceFactor * (O.cost o + 1)) →
      safe o w ptr s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog o ptr)) ∧
      memoryCost (prog o ptr) s + work o ptr s + 1 ≤ costFactor * (O.cost o + 1) ∧
      let s' := (Memory.spec w).clientState s (prog o ptr)
      let res := (Memory.spec w).clientResult s (prog o ptr)
      PrefixFrame s.frontier s.frontier s'.frontier s.mem s'.mem ∧
      s'.frontier ≤ s.frontier + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) s'.frontier s'.mem (O.cod o) (OI.eval o a) res) :
    ∃ r, Nonempty (UniformOpsRealization OI BRep r) :=
  UniformOpsRealization.ofRealizes OI BRep prog safe work costFactor spaceFactor
    (fun o => (hreal o).mapSimulates .exactStandard) hspec

/-! ## 4. Width-Uniform Persistent Map Realization (`MapOpsRealization`) -/

/-- Width-uniform Word-RAM realization contract for persistent map lookup (`mGet`) and update
(`mSet`) under registered key comparators `keyOrd : (k : Ty B) → Option (MapKeyOrd O k)`
(`CslibFrontier/Computability/CostedIR/SemEquiv.lean`). Compiled lookup and update routines assume
map-free keys/values and `ValMapValid` (exposing `MapAVL.Valid` and `MapAVL.Rep` for persistent
AVL realizations such as `CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/Get.lean`),
respect `SemEquiv` and `WellFormedVal`, and execute within linear multiples of `mapGetOverhead` and
`mapSetOverhead`. -/
structure MapOpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (r : ℕ) where
  /-- Register holding the input map root pointer. -/
  mapReg : Fin r
  /-- Register holding the input key word. -/
  keyReg : Fin r
  /-- Register holding the input value word (for `mSet`). -/
  valReg : Fin r
  /-- Register receiving the output word (`Option v` for `mGet`, new map root for `mSet`). -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `0`. -/
  zeroReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Input registers `[mapReg, keyReg, valReg, hpReg, zeroReg, oneReg]` are pairwise distinct. -/
  inputRegs_nodup : List.Nodup [mapReg, keyReg, valReg, hpReg, zeroReg, oneReg]
  /-- Linear instruction multiplier on `mapGetOverhead` / `mapSetOverhead`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier on `mapGetOverhead` / `mapSetOverhead`. -/
  spaceFactor : ℕ
  /-- Compiled lookup routine for `.map cap k v` when `keyOrd k = some ord`. -/
  getCode : (cap : ℕ) → (k v : Ty B) → (ord : MapKeyOrd O k) →
    keyOrd k = some ord → Code .standard r
  /-- Compiled update routine for `.map cap k v` when `keyOrd k = some ord`. -/
  setCode : (cap : ℕ) → (k v : Ty B) → (ord : MapKeyOrd O k) →
    keyOrd k = some ord → Code .standard r
  /-- Lookup routines are deterministic (`rand`-free). -/
  get_isRandFree : ∀ cap k v ord h, (getCode cap k v ord h).IsRandFree
  /-- Update routines are deterministic (`rand`-free). -/
  set_isRandFree : ∀ cap k v ord h, (setCode cap k v ord h).IsRandFree
  /-- Lookup routines never read the physical word width `w`. -/
  get_not_readsWidth : ∀ cap k v ord h, ¬(getCode cap k v ord h).ReadsWidth
  /-- Update routines never read the physical word width `w`. -/
  set_not_readsWidth : ∀ cap k v ord h, ¬(setCode cap k v ord h).ReadsWidth
  /-- Lookup execution certificate up to `SemEquiv` on `ValMapValid` maps. -/
  get_exec : ∀ (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
      (x : Data r) (l : List (k.denote S × v.denote S)) (key : k.denote S) (W : ℕ),
    k.mapFree = true → v.mapFree = true →
    x.Bounded w → 1 ≤ x.regs hpReg → x.regs zeroReg = 0 → x.regs oneReg = 1 →
    WellFormedVal OI keyOrd (.map cap k v) l →
    (Ty.map cap k v).Fits S W l → k.Fits S W key →
    max (ord.eqE.staticWidth W) (ord.ltE.staticWidth W) ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValMapValid OI keyOrd (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem k key (x.regs keyReg) →
    Fits w (x.regs hpReg + spaceFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost) →
    ∃ y res,
      ExecWithin w (getCode cap k v ord h) x y
        (timeFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.opt v) res ∧
      SemEquiv OI keyOrd (.opt v) res (mapLookup OI ord.eqE (l.take cap) key) ∧
      (Ty.opt v).Fits S W res ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (.opt v) res (y.regs resReg)
  /-- Update execution certificate up to `SemEquiv`, preserving `ValMapValid`. -/
  set_exec : ∀ (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
      (x : Data r) (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S)
      (W : ℕ),
    k.mapFree = true → v.mapFree = true →
    x.Bounded w → 1 ≤ x.regs hpReg → x.regs zeroReg = 0 → x.regs oneReg = 1 →
    WellFormedVal OI keyOrd (.map cap k v) l →
    (Ty.map cap k v).Fits S W l → k.Fits S W key → v.Fits S W val →
    max (max (ord.eqE.staticWidth W) (ord.ltE.staticWidth W)) (RAM.bitLength cap) ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValMapValid OI keyOrd (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem k key (x.regs keyReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem v val (x.regs valReg) →
    Fits w (x.regs hpReg + spaceFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost) →
    ∃ y res,
      ExecWithin w (setCode cap k v ord h) x y
        (timeFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.map cap k v) res ∧
      SemEquiv OI keyOrd (.map cap k v) res (mSetVal OI cap ord.eqE l key val) ∧
      (Ty.map cap k v).Fits S (max W (RAM.bitLength cap)) res ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (.map cap k v) res (y.regs resReg) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs hpReg) y.mem (.map cap k v) res (y.regs resReg)

/-- Empty `MapOpsRealization` for comparator-free (`keyOrd := fun _ => none`) map-free programs. -/
@[expose] def MapOpsRealization.empty {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    MapOpsRealization OI BRep (fun _ => none) 7 where
  mapReg := 0; keyReg := 1; valReg := 2; resReg := 3; hpReg := 4; zeroReg := 5; oneReg := 6
  inputRegs_nodup := by decide
  timeFactor := 1; spaceFactor := 0
  getCode _ _ _ _ h := absurd h (by simp)
  setCode _ _ _ _ h := absurd h (by simp)
  get_isRandFree _ _ _ _ h := absurd h (by simp)
  set_isRandFree _ _ _ _ h := absurd h (by simp)
  get_not_readsWidth _ _ _ _ h := absurd h (by simp)
  set_not_readsWidth _ _ _ _ h := absurd h (by simp)
  get_exec _ _ _ _ _ h := absurd h (by simp)
  set_exec _ _ _ _ _ h := absurd h (by simp)

/-- Embed a `MapOpsRealization` into a larger register file along an injective map `f`. -/
@[expose] def MapOpsRealization.rename {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {r r' : ℕ}
    (M : MapOpsRealization OI BRep keyOrd r) (f : Fin r → Fin r') (hf : f.Injective) :
    MapOpsRealization OI BRep keyOrd r' where
  mapReg := f M.mapReg
  keyReg := f M.keyReg
  valReg := f M.valReg
  resReg := f M.resReg
  hpReg := f M.hpReg
  zeroReg := f M.zeroReg
  oneReg := f M.oneReg
  inputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using M.inputRegs_nodup.map hf
  timeFactor := M.timeFactor
  spaceFactor := M.spaceFactor
  getCode cap k v ord h := (M.getCode cap k v ord h).rename f
  setCode cap k v ord h := (M.setCode cap k v ord h).rename f
  get_isRandFree cap k v ord h := by exact Code.isRandFree_rename f (M.get_isRandFree cap k v ord h)
  set_isRandFree cap k v ord h := by exact Code.isRandFree_rename f (M.set_isRandFree cap k v ord h)
  get_not_readsWidth cap k v ord h := by
    exact mt (Code.readsWidth_rename f (M.getCode cap k v ord h)).mp
      (M.get_not_readsWidth cap k v ord h)
  set_not_readsWidth cap k v ord h := by
    exact mt (Code.readsWidth_rename f (M.setCode cap k v ord h)).mp
      (M.set_not_readsWidth cap k v ord h)
  get_exec w cap k v ord h x l key W hkm hvm hbdd hpos hzero hone hwfL hlF hkF hW
      hlR hlV hkR hSp := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, res, hy, hext, hsp, hwfR, heqR, hfitR, hrepR⟩ :=
      M.get_exec w cap k v ord h (x.comap f) l key W hkm hvm hbdd' hpos hzero hone hwfL
        hlF hkF hW hlR hlV hkR hSp
    refine ⟨y.extend f x, res, hy.rename hf, ?_, ?_, hwfR, heqR, hfitR, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hrepR
  set_exec w cap k v ord h x l key val W hkm hvm hbdd hpos hzero hone hwfL hlF hkF hvF hW
      hlR hlV hkR hvR hSp := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, res, hy, hext, hsp, hwfR, heqR, hfitR, hrepR, hvalR⟩ :=
      M.set_exec w cap k v ord h (x.comap f) l key val W hkm hvm hbdd' hpos hzero hone hwfL
        hlF hkF hvF hW hlR hlV hkR hvR hSp
    refine ⟨y.extend f x, res, hy.rename hf, ?_, ?_, hwfR, heqR, hfitR, ?_, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hrepR
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hvalR

/-- Explicit assembled code-size caps on persistent map lookup and update routines inside a
`MapOpsRealization` (constant across capacities and registered key types). -/
@[expose] def MapOpsRealization.CodeSizeBounded {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {r : ℕ}
    (M : MapOpsRealization OI BRep keyOrd r) (getCap setCap : ℕ) : Prop :=
  (∀ cap k v ord h, (M.getCode cap k v ord h).size ≤ getCap) ∧
  (∀ cap k v ord h, (M.setCode cap k v ord h).size ≤ setCap)

/-- Register renaming preserves `MapOpsRealization.CodeSizeBounded` exactly. -/
theorem MapOpsRealization.CodeSizeBounded.rename_iff {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {r r' : ℕ}
    (M : MapOpsRealization OI BRep keyOrd r) (f : Fin r → Fin r') (hf : f.Injective)
    (getCap setCap : ℕ) :
    (M.rename f hf).CodeSizeBounded getCap setCap ↔ M.CodeSizeBounded getCap setCap := by
  simp only [MapOpsRealization.CodeSizeBounded, MapOpsRealization.rename, Code.size_rename]

end Cslib.Computability.CostedIR
