/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.Repr
import Mathlib.Tactic.FinCases

/-!
# Tests of `CostedIR.WordRAM.{Arena,Repr}` through their public interfaces

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify:

1. Option and pair arena operations: `ValRep.allocWords_some`, `ValRep.load_some`,
   `ValRep.allocWords_pair`, `ValRep.load_fst`, `ValRep.load_snd` (via `Cslib.WordRAM.readAt`),
   `ValRep.fits`, and `PrefixFrame.refl`;
2. Disjoint-sum arena operations: `ValRep.allocSum_inl`, `ValRep.allocSum_inr`,
   `ValRep.load_sum_tag`, `ValRep.load_sum_inl`, `ValRep.load_sum_inr`, together with
   `allocSum_preserves`, `allocSum_not_readsWidth`, and `allocSum_isRandFree`;
3. Length-cached list arena operations: `ValRep.allocCons_execWithin`, `ValRep.listLen_execWithin`
   (`≤ 5` instructions), `ValRep.load_head`, `ValRep.load_tail`, `ValRep.frame`, `ListRep.fits`,
   `PrefixFrame.trans_frontier`, `allocCons_preserves`, `allocCons_not_readsWidth`, and
   `allocCons_isRandFree`;
4. Persistent 6-word map-tree arena operations: building a 2-node ordered `MapTreeRep` whose
   exact in-order traversal is `[(10, 100), (20, 200)]` (together with `ValRep.unique`, negative
   boundary checks rejecting reversed list order `[(20, 200), (10, 100)]`, duplicate keys
   `[(7, 10), (7, 20)]`, null pointers on nonempty maps, and capacity violations, plus
   `MapTreeRep.fits`), and reading cached height (`2`) and size (`2`) in `≤ 5` instructions each
   (`MapTreeRep.height_execWithin`, `MapTreeRep.size_execWithin`, `ValRep.mapSize_execWithin`);
5. A non-vacuous heap-boxed `BaseRepr` (satisfying `BaseRepr.unique`) and `OpsRealization` for an
   atomic successor operation allocating 1-word cells in the arena, embedded from `Fin 5` into
   `Fin 8` via `OpsRealization.rename`, and executed on concrete `w = 8` data (`41 ↦ 42`) while
   preserving caller register `7`;
6. An opaque two-valued base sort (`Bool` under `.base ()`) with a word-functional `BaseRepr`
   used as the key type of a 6-word `MapTreeRep` singleton `[(true, 42)]`, exercising
   `ValRep.unique` to reject colliding key decoding `[(false, 42)]` and rejecting duplicate opaque
   keys `[(true, 1), (true, 2)]`.
-/

open Cslib Cslib.Computability.CostedIR Cslib.WordRAM

/-! ## 1. Options and Pairs (`allocWords_some`, `load_some`, `allocWords_pair`, `load_fst`/`snd`) -/

/-- Allocate `some 42` at `hp = 1` (`5` instructions), unpack `42` (`1` instruction), check
`ValRep.fits` and `PrefixFrame.refl`, then pair `(some 42, 7)` (`7` instructions) and project both
components (`load_fst` in `1` instruction and `load_snd` via `readAt` in `2` instructions). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let hp : Fin 8 := 0; let dst : Fin 8 := 1; let cur : Fin 8 := 2; let one : Fin 8 := 3
    let src : Fin 8 := 4; let sndR : Fin 8 := 5; let out : Fin 8 := 6
    let x₀ : Data 8 := ⟨![1, 0, 0, 1, 42, 7, 0, 0], fun _ => 0⟩
    ∃ y₁ y₂ y₃,
      Exec 8 (allocWords hp dst cur one ![src]) x₀ y₁ 5 ∧
      y₁.regs hp = 2 ∧
      Fits 8 (y₁.regs dst) ∧
      Exec (B := .standard) 8 (ram[ out ← *dst ]) y₁ (y₁.set out (y₁.mem (y₁.regs dst))) 1 ∧
      y₁.mem (y₁.regs dst) = 42 ∧
      Exec 8 (allocWords hp out cur one ![dst, sndR]) y₁ y₂ 7 ∧
      y₂.regs hp = 4 ∧
      Exec (B := .standard) 8 (ram[ src ← *out ]) y₂ (y₂.set src (y₂.mem (y₂.regs out))) 1 ∧
      ValRep BRep 4 y₂.mem (.opt .nat) (some 42) (y₂.mem (y₂.regs out)) ∧
      Exec 8 (readAt cur src out one) y₂ y₃ 2 ∧
      y₃.regs src = 7 := by
  intro S₀ BRep hp dst cur one src sndR out x₀
  have h42 : ValRep BRep (x₀.regs hp) x₀.mem .nat 42 (x₀.regs src) := ⟨rfl, by decide⟩
  obtain ⟨y₁, hy₁, hy₁hp, -, hy₁rep, hy₁regs⟩ :=
    ValRep.allocWords_some (BRep := BRep) hp dst cur one src x₀
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) h42
  have hy₁hp' : y₁.regs hp = 2 := by simpa [x₀, hp] using hy₁hp
  have hy₁rep' : ValRep BRep (y₁.regs hp) y₁.mem (.opt .nat) (some 42) (y₁.regs dst) :=
    ValRep.frame (PrefixFrame.refl le_rfl) hy₁rep
  have hfit1 : Fits 8 (y₁.regs dst) := ValRep.fits (by decide) hy₁rep'
  obtain ⟨heSome, hmem1, -⟩ := ValRep.load_some out dst y₁ hy₁rep'
  have hy₁one : y₁.regs one = 1 := by
    rw [hy₁regs one (by decide) (by decide) (by decide)]; rfl
  have hy₁snd : ValRep BRep (y₁.regs hp) y₁.mem .nat 7 (y₁.regs sndR) :=
    ⟨by rw [hy₁regs sndR (by decide) (by decide) (by decide)]; rfl, by decide⟩
  obtain ⟨y₂, hy₂, hy₂hp, -, hy₂rep, hy₂regs⟩ :=
    ValRep.allocWords_pair (BRep := BRep) hp out cur one dst sndR y₁
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hy₁one (by rw [hy₁hp']; decide) hy₁rep' hy₁snd
  have hy₂hp' : y₂.regs hp = 4 := by omega
  have hy₂one : y₂.regs one = 1 := by
    rw [hy₂regs one (by decide) (by decide) (by decide), hy₁one]
  obtain ⟨heFst, hfst⟩ := ValRep.load_fst src out y₂ hy₂rep
  obtain ⟨y₃, hy₃, -, hy₃rep, -⟩ :=
    ValRep.load_snd (BRep := BRep) src out cur one y₂ hy₂one (by rw [hy₂hp']; decide) hy₂rep
  exact ⟨y₁, y₂, y₃, hy₁, hy₁hp', hfit1, heSome, hmem1, hy₂, hy₂hp', heFst, hy₂hp' ▸ hfst,
    hy₃, hy₃rep.1⟩

/-! ## 2. Disjoint Sums (`allocSum_inl`, `allocSum_inr`, `load_sum_{tag,inl,inr}`) -/

/-- Allocate `Sum.inl 11` (`8` instructions, `hp = 1 → 3`), check tag `0` and payload `11`; then
allocate `Sum.inr 29` (`8` instructions, `hp = 3 → 5`), check tag `1` and payload `29`, and verify
`allocSum_preserves`, `allocSum_not_readsWidth`, and `allocSum_isRandFree`. -/
example :
    let hp : Fin 8 := 0; let dst : Fin 8 := 1; let tag : Fin 8 := 2; let cur : Fin 8 := 3
    let one : Fin 8 := 4; let srcL : Fin 8 := 5; let srcR : Fin 8 := 6; let out : Fin 8 := 7
    let x₀ : Data 8 := ⟨![1, 0, 0, 0, 1, 11, 29, 0], fun _ => 0⟩
    (allocSum false hp dst tag cur one srcL).Preserves out ∧
      ¬(allocSum false hp dst tag cur one srcL).ReadsWidth ∧
      (allocSum true hp dst tag cur one srcR).IsRandFree ∧
      ∃ y₁ y₂ y₃ y₄,
        Exec 8 (allocSum false hp dst tag cur one srcL) x₀ y₁ 8 ∧
        y₁.mem (y₁.regs dst) = 0 ∧
        Exec 8 (readAt cur out dst one) y₁ y₂ 2 ∧ y₂.regs out = 11 ∧
        Exec 8 (allocSum true hp dst tag cur one srcR) y₁ y₃ 8 ∧
        y₃.mem (y₃.regs dst) = 1 ∧
        Exec 8 (readAt cur out dst one) y₃ y₄ 2 ∧ y₄.regs out = 29 := by
  intro hp dst tag cur one srcL srcR out x₀
  let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
  let BRep : BaseRepr S₀ 8 :=
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  have h11 : ValRep BRep (x₀.regs hp) x₀.mem .nat 11 (x₀.regs srcL) := ⟨rfl, by decide⟩
  obtain ⟨y₁, hy₁, hy₁hp, -, hy₁rep, hy₁regs⟩ :=
    ValRep.allocSum_inl (BRep := BRep) (u := .nat) hp dst tag cur one srcL x₀
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl (by decide) h11
  have hy₁hp' : y₁.regs hp = 3 := by simpa [x₀, hp] using hy₁hp
  have hy₁one : y₁.regs one = 1 := by
    rw [hy₁regs one (by decide) (by decide) (by decide) (by decide)]; rfl
  have htagL : y₁.mem (y₁.regs dst) = 0 := (ValRep.load_sum_tag out dst y₁ hy₁rep).2
  obtain ⟨y₂, hy₂, -, hy₂rep, -⟩ :=
    ValRep.load_sum_inl (BRep := BRep) out dst cur one y₁ hy₁one (by rw [hy₁hp']; decide) hy₁rep
  have h29 : ValRep BRep (y₁.regs hp) y₁.mem .nat 29 (y₁.regs srcR) :=
    ⟨by rw [hy₁regs srcR (by decide) (by decide) (by decide) (by decide)]; rfl, by decide⟩
  obtain ⟨y₃, hy₃, hy₃hp, -, hy₃rep, hy₃regs⟩ :=
    ValRep.allocSum_inr (BRep := BRep) (t := .nat) hp dst tag cur one srcR y₁
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hy₁one (by rw [hy₁hp']; decide) h29
  have hy₃hp' : y₃.regs hp = 5 := by omega
  have hy₃one : y₃.regs one = 1 := by
    rw [hy₃regs one (by decide) (by decide) (by decide) (by decide), hy₁one]
  have htagR : y₃.mem (y₃.regs dst) = 1 := (ValRep.load_sum_tag out dst y₃ hy₃rep).2
  obtain ⟨y₄, hy₄, -, hy₄rep, -⟩ :=
    ValRep.load_sum_inr (BRep := BRep) out dst cur one y₃ hy₃one (by rw [hy₃hp']; decide) hy₃rep
  exact ⟨allocSum_preserves false hp dst tag cur one srcL (by decide) (by decide) (by decide)
      (by decide),
    allocSum_not_readsWidth false hp dst tag cur one srcL,
    allocSum_isRandFree true hp dst tag cur one srcR,
    y₁, y₂, y₃, y₄, hy₁, htagL, hy₂, hy₂rep.1, hy₃, htagR, hy₄, hy₄rep.1⟩

/-! ## 3. Length-Cached Lists (`allocCons`, `listLen`, `load_head`, `load_tail`, `ValRep.frame`) -/

/-- Build `[20, 10]` in an append-only arena from `nil = 0` at `hp = 1`, chain
`PrefixFrame.trans_frontier` across `1 → 4 → 7`, read length `2` in `≤ 5` instructions (`listLen`),
read head `20` in `1` instruction (`load_head`), project tail `[10]` in `2` instructions
(`load_tail` via `readAt`), and verify `ListRep.fits`, `ValRep.frame`, `allocCons_preserves`,
`allocCons_not_readsWidth`, and `allocCons_isRandFree`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let hp : Fin 8 := 0; let dst : Fin 8 := 1; let len : Fin 8 := 2; let cur : Fin 8 := 3
    let zero : Fin 8 := 4; let one : Fin 8 := 5; let hd : Fin 8 := 6; let tl : Fin 8 := 7
    let x₀ : Data 8 := ⟨![1, 0, 0, 0, 0, 1, 10, 0], fun _ => 0⟩
    (allocCons hp dst len cur zero one hd tl).Preserves zero ∧
      ¬(allocCons hp dst len cur zero one hd tl).ReadsWidth ∧
      (allocCons hp dst len cur zero one hd tl).IsRandFree ∧
      ∃ y₁ y₂ y₃ y₄,
        ExecWithin 8 (allocCons hp dst len cur zero one hd tl) x₀ y₁ 15 ∧
        y₁.regs hp = 4 ∧
        PrefixFrame 1 1 7 x₀.mem y₂.mem ∧
        ExecWithin 8 (allocCons hp dst len cur zero one hd tl)
          (Data.set (Data.set y₁ hd 20) tl (y₁.regs dst)) y₂ 15 ∧
        y₂.regs hp = 7 ∧
        Fits 8 (y₂.regs dst) ∧
        Exec (B := .standard) 8 (ram[ hd ← *dst ]) y₂ (y₂.set hd (y₂.mem (y₂.regs dst))) 1 ∧
        y₂.mem (y₂.regs dst) = 20 ∧
        ValRep BRep 7 y₂.mem (.list .nat) [10] (y₁.regs dst) ∧
        ExecWithin 8 (listLen len dst cur zero) y₂ y₃ 5 ∧
        y₃.regs len = 2 ∧
        Exec 8 (readAt cur tl dst one) y₂ y₄ 2 ∧
        ValRep BRep 7 y₄.mem (.list .nat) [10] (y₄.regs tl) := by
  intro S₀ BRep hp dst len cur zero one hd tl x₀
  have h10 : ValRep BRep (x₀.regs hp) x₀.mem .nat 10 (x₀.regs hd) := ⟨rfl, by decide⟩
  have hnil : ValRep BRep (x₀.regs hp) x₀.mem (.list .nat) [] (x₀.regs tl) := .nil
  obtain ⟨y₁, hy₁, hy₁hp, hext1, hy₁rep, -, -, hy₁regs⟩ :=
    ValRep.allocCons_execWithin (BRep := BRep) hp dst len cur zero one hd tl x₀
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by decide) (by decide) h10 hnil
  have hx₀hp : x₀.regs hp = 1 := rfl
  have hy₁hp' : y₁.regs hp = 4 := by rw [hy₁hp, hx₀hp]
  set x₁ := Data.set (Data.set y₁ hd 20) tl (y₁.regs dst)
  have hx₁hp : x₁.regs hp = 4 := by simp [x₁, hp, hd, tl, hy₁hp']
  have hx₁z : x₁.regs zero = 0 := by
    simp [x₁, zero, hd, tl, hy₁regs zero (by decide) (by decide) (by decide) (by decide), x₀]
  have hx₁o : x₁.regs one = 1 := by
    simp [x₁, one, hd, tl, hy₁regs one (by decide) (by decide) (by decide) (by decide), x₀]
  have h20 : ValRep BRep (x₁.regs hp) x₁.mem .nat 20 (x₁.regs hd) :=
    ⟨by simp [x₁, hd, tl], by decide⟩
  have htl1 : ValRep BRep (x₁.regs hp) x₁.mem (.list .nat) [10] (x₁.regs tl) := by
    simpa [x₁, hx₁hp, hy₁hp', tl] using hy₁rep
  obtain ⟨y₂, hy₂, hy₂hp, hext2, hy₂rep, -, -, hy₂regs⟩ :=
    ValRep.allocCons_execWithin (BRep := BRep) hp dst len cur zero one hd tl x₁
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx₁z hx₁o (by rw [hx₁hp]; decide) (by decide) h20 htl1
  have hy₂hp' : y₂.regs hp = 7 := by omega
  have hy₂z : y₂.regs zero = 0 := by
    rw [hy₂regs zero (by decide) (by decide) (by decide) (by decide), hx₁z]
  have hy₂o : y₂.regs one = 1 := by
    rw [hy₂regs one (by decide) (by decide) (by decide) (by decide), hx₁o]
  have hext1' : PrefixFrame 1 1 4 x₀.mem y₁.mem := by simpa [hx₀hp, hy₁hp'] using hext1
  have hext2' : PrefixFrame 4 4 7 y₁.mem y₂.mem := by simpa [hx₁hp, hy₂hp', x₁] using hext2
  obtain ⟨heHead, hhead, -⟩ := ValRep.load_head hd dst y₂ hy₂rep
  obtain ⟨y₃, hy₃, hy₃len, -, -⟩ :=
    ValRep.listLen_execWithin (BRep := BRep) len dst cur zero y₂ (by decide) hy₂z
      (by rw [hy₂hp']; decide) hy₂rep
  obtain ⟨y₄, hy₄, -, hy₄tl, -⟩ :=
    ValRep.load_tail (BRep := BRep) tl dst cur one y₂ hy₂o (by rw [hy₂hp']; decide) hy₂rep
  exact ⟨allocCons_preserves hp dst len cur zero one hd tl (by decide) (by decide) (by decide)
      (by decide),
    allocCons_not_readsWidth hp dst len cur zero one hd tl,
    allocCons_isRandFree hp dst len cur zero one hd tl,
    y₁, y₂, y₃, y₄, hy₁, hy₁hp', hext1'.trans_frontier hext2', hy₂, hy₂hp', ListRep.fits hy₂rep,
    heHead, hhead, ValRep.frame hext2' (hy₁hp' ▸ hy₁rep), hy₃, hy₃len, hy₄, hy₂hp' ▸ hy₄tl⟩

/-! ## 4. Persistent 6-Word Map Trees (`MapTreeRep`, `ValRep.unique`, `≤ 5`-step readers) -/

/-- Build a 2-node ordered `MapTreeRep` with exact in-order traversal `[(10, 100), (20, 200)]` at
`hp = 1 → 7 → 13`, verify it satisfies `ValRep`, verify negative boundary checks rejecting the
swapped list `[(20, 200), (10, 100)]` (via `ValRep.unique`), duplicate keys `[(7, 10), (7, 20)]`
at capacity `2`, null pointers on nonempty maps, and capacity violations, verify `MapTreeRep.fits`,
and read back its cached height (`2`, `≤ 5` instructions via `mapTreeHeight`) and size (`2`, `≤ 5`
instructions via `mapTreeSize` through `ValRep.mapSize_execWithin`). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let hp : Fin 10 := 0; let dst : Fin 10 := 1; let cur : Fin 10 := 2; let zero : Fin 10 := 3
    let one : Fin 10 := 4; let kR : Fin 10 := 5; let vR : Fin 10 := 6; let lR : Fin 10 := 7
    let hR : Fin 10 := 8; let szR : Fin 10 := 9
    let x₀ : Data 10 := ⟨![1, 0, 0, 0, 1, 10, 100, 0, 1, 1], fun _ => 0⟩
    ∃ y₁ y₂ y₃ y₄,
      Exec 8 (allocWords hp dst cur one ![kR, vR, lR, lR, hR, szR]) x₀ y₁ 15 ∧
      y₁.regs hp = 7 ∧
      Exec 8 (allocWords hp dst cur one ![kR, vR, lR, zero, hR, szR])
        (Data.set (Data.set (Data.set (Data.set (Data.set y₁ kR 20) vR 200) lR (y₁.regs dst))
          hR 2) szR 2) y₂ 15 ∧
      y₂.regs hp = 13 ∧
      Fits 8 (y₂.regs dst) ∧
      ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(10, 100), (20, 200)] (y₂.regs dst) ∧
      ¬ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(20, 200), (10, 100)] (y₂.regs dst) ∧
      (∀ ptr, ¬ValRep BRep 13 y₂.mem (.map 2 .nat .nat) [(7, 10), (7, 20)] ptr) ∧
      ¬ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(20, 200)] 0 ∧
      ¬ValRep BRep 13 y₂.mem (.map 1 .nat .nat) [(10, 100), (20, 200)] (y₂.regs dst) ∧
      ExecWithin 8 (mapTreeHeight hR dst cur zero) y₂ y₃ 5 ∧ y₃.regs hR = 2 ∧
      ExecWithin 8 (mapTreeSize szR dst cur zero) y₂ y₄ 5 ∧ y₄.regs szR = 2 := by
  intro S₀ BRep hp dst cur zero one kR vR lR hR szR x₀
  have hk1 : ValRep BRep (x₀.regs hp) x₀.mem .nat 10 (x₀.regs kR) := ⟨rfl, by decide⟩
  have hv1 : ValRep BRep (x₀.regs hp) x₀.mem .nat 100 (x₀.regs vR) := ⟨rfl, by decide⟩
  obtain ⟨y₁, hy₁, hy₁hp, -, hm1, hy₁regs⟩ :=
    MapTreeRep.allocWords_node (BRep := BRep) hp dst cur one kR vR lR lR hR szR x₀
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (by decide) (by decide) rfl rfl hk1 hv1 .nil .nil
  have hy₁hp' : y₁.regs hp = 7 := by simpa [x₀, hp] using hy₁hp
  have hy₁z : y₁.regs zero = 0 := hy₁regs zero (by decide) (by decide) (by decide)
  have hy₁o : y₁.regs one = 1 := hy₁regs one (by decide) (by decide) (by decide)
  set x₁ := Data.set (Data.set (Data.set (Data.set (Data.set y₁ kR 20) vR 200) lR (y₁.regs dst))
    hR 2) szR 2
  have hx₁hp : x₁.regs hp = 7 := by simp [x₁, hp, kR, vR, lR, hR, szR, hy₁hp']
  have hx₁z : x₁.regs zero = 0 := by simp [x₁, zero, kR, vR, lR, hR, szR, hy₁z]
  have hx₁o : x₁.regs one = 1 := by simp [x₁, one, kR, vR, lR, hR, szR, hy₁o]
  have hk2 : ValRep BRep (x₁.regs hp) x₁.mem .nat 20 (x₁.regs kR) :=
    ⟨by simp [x₁, kR, vR, lR, hR, szR], by decide⟩
  have hv2 : ValRep BRep (x₁.regs hp) x₁.mem .nat 200 (x₁.regs vR) :=
    ⟨by simp [x₁, vR, lR, hR, szR], by decide⟩
  have hl2 : MapTreeRep 8 (x₁.regs hp) x₁.mem (ValRep BRep (x₁.regs hp) x₁.mem .nat)
      (ValRep BRep (x₁.regs hp) x₁.mem .nat) [(10, 100)] 1 (x₁.regs lR) := by
    simpa [x₁, hx₁hp, hy₁hp', lR, hR, szR] using hm1
  have hr2 : MapTreeRep 8 (x₁.regs hp) x₁.mem (ValRep BRep (x₁.regs hp) x₁.mem .nat)
      (ValRep BRep (x₁.regs hp) x₁.mem .nat) [] 0 (x₁.regs zero) := by
    rw [hx₁z]; exact .nil
  obtain ⟨y₂, hy₂, hy₂hp, -, hm2, hy₂regs⟩ :=
    MapTreeRep.allocWords_node (BRep := BRep) hp dst cur one kR vR lR zero hR szR x₁
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hx₁o (by rw [hx₁hp]; decide) (by decide) (by decide)
      (by simp [x₁, hR, szR]) (by simp [x₁, szR]) hk2 hv2 hl2 hr2
  have hy₂hp' : y₂.regs hp = 13 := by omega
  have hy₂z : y₂.regs zero = 0 := by rw [hy₂regs zero (by decide) (by decide) (by decide), hx₁z]
  have hval : ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(10, 100), (20, 200)] (y₂.regs dst) :=
    ⟨by decide, by decide, 2, hy₂hp' ▸ hm2⟩
  have hnegSwap : ¬ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(20, 200), (10, 100)] (y₂.regs dst) :=
    fun h => by have := ValRep.unique hval h; simp at this
  have hnegDup : ∀ ptr, ¬ValRep BRep 13 y₂.mem (.map 2 .nat .nat) [(7, 10), (7, 20)] ptr :=
    fun _ ⟨_, hnd, _⟩ => by simp at hnd
  have hnegNil : ¬ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [(20, 200)] 0 := fun h => by
    have h0 : ValRep BRep 13 y₂.mem (.map 4 .nat .nat) [] 0 := ⟨by decide, by decide, 0, .nil⟩
    have := ValRep.unique h0 h
    simp at this
  have hnegCap : ¬ValRep BRep 13 y₂.mem (.map 1 .nat .nat) [(10, 100), (20, 200)] (y₂.regs dst) :=
    fun ⟨hcap, _⟩ => by simp at hcap
  obtain ⟨y₃, hy₃, hy₃h, -, -⟩ :=
    hm2.height_execWithin hR dst cur zero y₂ (by decide) hy₂z (by rw [hy₂hp']; decide)
  obtain ⟨y₄, hy₄, hy₄s, -, -⟩ :=
    ValRep.mapSize_execWithin (BRep := BRep) szR dst cur zero y₂ (by decide) hy₂z
      (by rw [hy₂hp']; decide) (hy₂hp'.symm ▸ hval)
  exact ⟨y₁, y₂, y₃, y₄, hy₁, hy₁hp', hy₂, hy₂hp', hm2.fits, hval, hnegSwap, hnegDup, hnegNil,
    hnegCap, hy₃, hy₃h, hy₄, hy₄s⟩

/-! ## 5. Non-vacuous heap-boxed `BaseRepr`, `OpsRealization`, and `OpsRealization.rename` -/

/-- A base sort carried by `ℕ` (measured by `RAM.bitLength`), stored as a 1-word heap cell `[n]`,
together with a size-honest atomic successor operation (`cost = 1`) realized in `7 ≤ 4 * (1 + 1)`
instructions and `1 ≤ 1 * (1 + 1)` arena words, embedded from `Fin 5` into `Fin 8` via
`OpsRealization.rename`, and executed on concrete `w = 8` input (`41 ↦ 42`) while preserving caller
register `7` (`= 99`). -/
example :
    let S₀ : SortInterp Unit := { den := fun _ => ℕ, words := fun _ => RAM.bitLength }
    let O₀ : OpSig Unit :=
      { Op := Unit, dom := fun _ => .base (), cod := fun _ => .base (), cost := fun _ => 1 }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun _ (n : ℕ) => (n + 1 : ℕ) }
    let BRep (w : ℕ) : BaseRepr S₀ w :=
      { Rep := fun _ hp mem n ptr =>
          1 ≤ ptr ∧ ptr + 1 ≤ hp ∧ Fits w ptr ∧ Fits w n ∧ (Block.mk ptr 1).Realizes mem ![n]
        fits := fun ⟨_, _, hfp, _, _⟩ => hfp
        frame := fun hext ⟨hpos, hb, hfp, hfn, hcell⟩ =>
          ⟨hpos, hb.trans hext.le, hfp, hfn, hext.realizes_block hb hcell⟩
        unique := fun ⟨_, _, _, _, hc₁⟩ ⟨_, _, _, _, hc₂⟩ => by
          simpa [Block.Realizes, Block.read] using (hc₁ 0).symm.trans (hc₂ 0) }
    ∃ R : OpsRealization OI₀ (BRep 8) 5,
      let R' := R.rename (Fin.castLE (by decide : 5 ≤ 8)) (Fin.castLE_injective _)
      let x₀ : Data 8 := ⟨![1, 0, 2, 0, 1, 0, 0, 99], Function.update (fun _ => 0) 1 41⟩
      (R'.code ()).Preserves (7 : Fin 8) ∧
        ∃ y, ExecWithin 8 (R'.code ()) x₀ y 8 ∧
          y.regs (7 : Fin 8) = 99 ∧
          y.mem (y.regs R'.resReg) = 42 := by
  intro S₀ O₀ OI₀ BRep
  let arg : Fin 5 := 0; let res : Fin 5 := 1; let hp : Fin 5 := 2
  let cur : Fin 5 := 3; let one : Fin 5 := 4
  let succCode : Code .standard 5 :=
    ram[ res ← *arg; res ← res + one; ⟪allocWords hp res cur one ![res]⟫ ]
  let R : OpsRealization OI₀ (BRep 8) 5 :=
    { argReg := arg, resReg := res, hpReg := hp, oneReg := one
      timeFactor := 4, spaceFactor := 1
      code := fun _ => succCode
      isRandFree := fun _ => ⟨trivial, trivial, allocWords_isRandFree hp res cur one ![res]⟩
      not_readsWidth := fun _ => by
        simp [succCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, allocWords_not_readsWidth]
      preserves_one := fun _ =>
        ⟨by simp [Code.Preserves, Op.dest, res, one],
         by simp [Code.Preserves, Op.dest, Op.bin, res, one],
         allocWords_preserves hp res cur one ![res] (by decide) (by decide) (by decide)⟩
      exec := fun _ x a W hpos hone haFits hW haRep hSpace => by
        obtain ⟨-, -, -, -, hcell⟩ := haRep
        have h0 : x.mem (x.regs arg) = a := by
          simpa [Block.Realizes, Block.read] using hcell 0
        set x₁ := x.set res a
        have he1 : Exec (B := .standard) 8 (.op (.load res arg)) x x₁ 1 := by
          simpa only [x₁, h0] using
            Exec.load (B := .standard) (w := 8) (x := x) (d := res) (a := arg)
        have hfitA1 : Fits 8 (a + 1) := by
          have hbl := RAM.bitLength_add_le_max a 1
          have h1 : RAM.bitLength 1 = 1 := by decide
          have hposA := RAM.one_le_bitLength a
          change RAM.bitLength a ≤ W at haFits
          change W + 1 ≤ 8 at hW
          exact (RAM.bitLength_le_iff (by decide)).mp (by omega)
        set x₂ := x₁.set res (a + 1)
        have he2 : Exec 8 (.op (.bin .add res res one)) x₁ x₂ 1 := by
          have hx₁o : x₁.regs one = 1 := by simp [x₁, res, one, hone]
          have hadd : Fits 8 (BinOp.add.eval (x₁.regs res) (x₁.regs one)) := by
            simpa only [BinOp.eval, x₁, Data.set_regs, Function.update_self, hx₁o] using hfitA1
          simpa only [x₂, BinOp.eval, x₁, Data.set_regs, Function.update_self, hx₁o] using
            Exec.bin (f := .add) (d := res) hadd
        have hx₂hp : x₂.regs hp = x.regs hp := by simp [x₂, x₁, hp, res]
        have hx₂one : x₂.regs one = 1 := by simp [x₂, x₁, one, res, hone]
        have hx₂res : x₂.regs res = a + 1 := by simp [x₂]
        have hSp1 : Fits 8 (x.regs hp + 1) :=
          hSpace.of_le (by change _ ≤ x.regs hp + 1 * (1 + 1); omega)
        obtain ⟨y, hy, hydst, hyhp, -, hext, hcell', -⟩ :=
          allocWords_exec hp res cur one ![res] x₂ (by decide)
            (fun i => by fin_cases i; decide) (by decide) (by decide) (by decide) (by decide)
            hx₂one (hx₂hp ▸ hSp1)
        have hcell'' : (Block.mk (y.regs res) 1).Realizes y.mem ![a + 1] := by
          intro i; fin_cases i; simpa [hx₂res, Block.Realizes, Block.read] using hcell' 0
        refine ⟨y, ((he1.seq (he2.seq hy)).within).mono (by simp [O₀]), ?_, ?_, ?_⟩
        · simpa only [hx₂hp, x₂, x₁, Data.set_mem] using hext
        · simp only [O₀, hyhp, hx₂hp]; omega
        · exact ⟨by omega, by omega, by rw [hydst, hx₂hp]; exact hSp1.of_le (by omega),
            hfitA1, hcell''⟩ }
  let R' := R.rename (Fin.castLE (by decide : 5 ≤ 8)) (Fin.castLE_injective _)
  let x₀ : Data 8 := ⟨![1, 0, 2, 0, 1, 0, 0, 99], Function.update (fun _ => 0) 1 41⟩
  have hPres7 : (R'.code ()).Preserves (7 : Fin 8) :=
    Code.preserves_rename_of_forall_ne (R.code ()) (Fin.castLE _) 7 fun j h => by
      have := j.isLt; simp only [Fin.ext_iff, Fin.val_castLE] at h; omega
  have h41 : ValRep (BRep 8) (x₀.regs R'.hpReg) x₀.mem (.base ()) 41 (x₀.regs R'.argReg) :=
    ⟨by decide, by decide, by decide, by decide, fun i => by
      fin_cases i; simp [x₀, R', R, arg, Block.read, OpsRealization.rename]⟩
  obtain ⟨y, hy, -, -, -, -, -, -, hcellRes⟩ :=
    R'.exec () x₀ 41 6 (by decide) rfl (by change RAM.bitLength 41 ≤ 6; decide)
      (by decide) h41 (by decide)
  have hmem42 : y.mem (y.regs R'.resReg) = 42 := by
    simpa [Block.Realizes, Block.read] using hcellRes 0
  exact ⟨R, hPres7, y, hy, by rw [hy.regs_eq hPres7]; rfl, hmem42⟩

/-! ## 6. Opaque two-valued base sort as a map key (`BaseRepr.unique`, `ValRep.unique`) -/

/-- An opaque two-valued base sort (`S.den () = Bool`) with a word-functional `BaseRepr` encoding
`false ↦ 0` and `true ↦ 1`: allocating a 6-word singleton map node `[(true, 42)]` at `hp = 1 → 7`
satisfies `ValRep`, cannot decode as `[(false, 42)]` at the same pointer (by `ValRep.unique`),
and rejects duplicate opaque keys `[(true, 1), (true, 2)]` at capacity `2`. -/
example :
    let S₀ : SortInterp Unit := { den := fun _ => Bool, words := fun _ _ => 1 }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun _ _ _ b ptr => ptr = if b then 1 else 0
        fits := fun {_ _ _ b _} h => by cases b <;> subst h <;> decide
        frame := fun _ h => h
        unique := fun {_ _ _ b₁ b₂ _} h₁ h₂ => by
          cases b₁ <;> cases b₂ <;> simp_all }
    let hp : Fin 10 := 0; let dst : Fin 10 := 1; let cur : Fin 10 := 2; let zero : Fin 10 := 3
    let one : Fin 10 := 4; let kR : Fin 10 := 5; let vR : Fin 10 := 6; let hR : Fin 10 := 7
    let szR : Fin 10 := 8
    let x₀ : Data 10 := ⟨![1, 0, 0, 0, 1, 1, 42, 1, 1, 0], fun _ => 0⟩
    ∃ y,
      Exec 8 (allocWords hp dst cur one ![kR, vR, zero, zero, hR, szR]) x₀ y 15 ∧
      y.regs hp = 7 ∧
      ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(true, 42)] (y.regs dst) ∧
      ¬ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(false, 42)] (y.regs dst) ∧
      ∀ ptr, ¬ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(true, 1), (true, 2)] ptr := by
  intro S₀ BRep hp dst cur zero one kR vR hR szR x₀
  have hk : ValRep BRep (x₀.regs hp) x₀.mem (.base ()) true (x₀.regs kR) := rfl
  have hv : ValRep BRep (x₀.regs hp) x₀.mem .nat 42 (x₀.regs vR) := ⟨rfl, by decide⟩
  obtain ⟨y, hy, hyhp, -, hm, -⟩ :=
    MapTreeRep.allocWords_node (BRep := BRep) hp dst cur one kR vR zero zero hR szR x₀
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (by decide) (by decide) rfl rfl hk hv .nil .nil
  have hyhp' : y.regs hp = 7 := by simpa [x₀, hp] using hyhp
  have hval : ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(true, 42)] (y.regs dst) :=
    ⟨by decide, by decide, 1, hyhp' ▸ hm⟩
  have hnegOther : ¬ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(false, 42)] (y.regs dst) :=
    fun h => by have := ValRep.unique hval h; simp at this
  have hnegDup :
      ∀ ptr, ¬ValRep BRep 7 y.mem (.map 2 (.base ()) .nat) [(true, 1), (true, 2)] ptr :=
    fun _ ⟨_, hnd, _⟩ => by simp at hnd
  exact ⟨y, hy, hyhp', hval, hnegOther, hnegDup⟩
