/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Dyadic worst-case zero-retry bidirectional simulation

Multi-limb dyadic simulation (`multi_execRandBounded_two_pow_core`) and bidirectional worst-case
zero-retry lifting (`compileCodeRand_execRandBounded_two_pow`) supporting unrestricted draws when
`w₁ ≤ w₂` and dyadic draws when `w₂ < w₁`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_execRandBounded_two_pow`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open scoped ENNReal

private theorem multi_two_pow_prepend_cond {r d base S w₁ w₂ L F K : ℕ} {tailMem : ℕ → ℕ}
    {cond : Cond r} {body : Code .exact (multiRegs r d)} {src : Data r}
    {tgt : Data (multiRegs r d)} {m : ProbComp (Data r × ℕ)} (hw₂ : 2 ≤ w₂)
    (hpos : ∀ z ∈ m.support, 1 ≤ z.2)
    (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (hinner : ∀ yc, MultiRel r d base S w₁ w₂ src yc → MultiLoopSynced r d cond src yc →
      ∃ m', ExecRandBounded w₂ L body yc m' ∧
        (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
          MultiRel r d base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
          (∀ j < base, z'.1.mem j = yc.mem j) ∧ z'.2 + (6 * d + 5) ≤ F * z.2 ∧ q' ≤ K * q) ∧
        (Prod.fst <$> m').eval.map (decodeMultiData r d base S w₁ w₂ tailMem) =
          (Prod.fst <$> m).eval) :
    ∃ m', ExecRandBounded w₂ L (.seq (compileCondMulti r d cond) body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r d base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r d base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  obtain ⟨yc, ⟨nc, hnc, hec⟩, hryc, hmyc, hone, _, hcond⟩ :=
    compileCondMulti_execBounded (L := L) (by omega) cond hrel
  obtain ⟨m', hm', ht, hd⟩ := hinner yc hryc ⟨hone, hcond⟩
  have hseq := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact hec) (m₂ := fun _ => m')
      fun u hu => by
    supp_cases hu
    exact hm'
  refine ⟨_, hseq, fun z' q' htr => ?_, ?_⟩
  · obtain ⟨_, q₁, q₂, h1, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨z₀', q₂', q₃, h2, h3, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases h1
    cases h3
    obtain ⟨z, q, htz, hzr, hztail, hzm, hzs, hzq⟩ := ht z₀' q₂' h2
    have _ := hpos z htz.mem_support
    exact ⟨z, q, htz, hzr, hztail, fun j hj => (hzm j hj).trans (congrFun hmyc j), by omega, by
        omega⟩
  · simpa [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind] using hd

private theorem multiTwoPow_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {mb : ProbComp (Data r × ℕ)}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x)
      (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (ih : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc m' ∧
        (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace mb z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧ (∀ k < base, z'.1.mem k = yc.mem k) ∧
          z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
          q' ≤ oversampleDigits (3 * C) a * q) ∧
        (Prod.fst <$> m').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> mb).eval) :
    let step := if takePos then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace ((fun z => (z.1, z.2 + step)) <$> mb) z q ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
        (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧ (∀ k < base, z'.1.mem k = tgt.mem k) ∧
        z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
        (Prod.fst <$> ((fun z => (z.1, z.2 + step)) <$> mb)).eval := by
  let D := 3 * oversampleCap C a
  have hFcond : 6 * D + 7 ≤ randMultiFirstTryFactor C a maxBits :=
    randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, ⟨nc, hnc, hec⟩, hryc, hmyc, hone, _, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hrel
  obtain ⟨m', hm', ht, hd⟩ := ih yc hryc
  let step : ℕ := if takePos then 1 else 2
  have hbr : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.branch cond pos neg)) tgt
      (pure (yc, nc) >>= fun z₁ => ((fun z => (z.1, z.2 + step)) <$> m') >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2)) := by
    rw [compileCodeMultiWithRand_branch]
    refine ExecRandBounded.seq (m₂ := fun _ => (fun z => (z.1, z.2 + step)) <$> m')
      (ExecRandBounded.of_execBoundedExact hec) fun _ hu => ?_
    supp_cases hu
    cases takePos with
    | true =>
      dsimp only [↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_pos (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (neg := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)
        (by
          change yc.regs _ = yc.regs _
          exact (hcond.mpr hc).trans hone.symm)
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_neg (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (pos := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
        (by
          change yc.regs _ ≠ yc.regs _
          exact fun he => mt hcond.mp hc (he.trans hone))
  refine ⟨_, hbr, fun _ _ htr => ?_, by
    simpa only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def] using hd⟩
  obtain ⟨_, _, _, h1, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
  obtain ⟨_, q₂', _, h2, h3, rfl⟩ := hasTrace_bind_iff.mp hrest
  obtain ⟨w', htw', rfl⟩ := hasTrace_map_iff.mp h2
  cases h1
  cases h3
  obtain ⟨z, q, htz, h2r, h3t, h4m, h5s, h6q⟩ := ht w' q₂' htw'
  have hs : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
  exact ⟨(z.1, z.2 + step), q, hasTrace_map_iff.mpr ⟨z, htz, rfl⟩, h2r, h3t,
    fun j hj => (h4m j hj).trans (congrFun hmyc j),
    by
      have : nc + step ≤ randMultiFirstTryFactor C a maxBits * step := by
        dsimp only [D] at hnc hFcond
        nlinarith
      dsimp only
      nlinarith,
    by omega⟩

private theorem multiTwoPow_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let k : ℕ := if isU then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace (pure (x, k)) z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 + (6 * D + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) = PMF.pure x := by
  have hFcond := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨hone, hcond⟩ := hsy
  cases isU with
  | false =>
    exact ⟨pure (tgt, 2), ExecRandBounded.loop_exit (fun he => mt hcond.mp hc (he.trans hone)),
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 2), 0, .pure _, hrel, htail, fun _ _ => rfl, by nlinarith, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩
  | true =>
    exact ⟨pure (tgt, 1), ExecRandBounded.loopUntil_exit ((hcond.mpr hc).trans hone.symm),
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 1), 0, .pure _, hrel, htail, fun _ _ => rfl, by nlinarith, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩

private theorem multiTwoPow_bodyCond {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    (hw₂ : 2 ≤ w₂) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {m₁ : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (h₁ : ExecRandBounded w₁ S body x m₁) {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    {mb' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hmb' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb')
    (htb' : ∀ z' q', HasTrace mb' z' q' → ∃ z q, HasTrace m₁ z q ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
      (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
      z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (hdb' : (Prod.fst <$> mb').eval.map (decodeMultiData r
      (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁).eval) :
    let D := 3 * oversampleCap C a
    ∃ mbc, ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          (compileCondMulti r D cond)) tgt mbc ∧
      (∀ u qu, HasTrace mbc u qu → ∃ z₁ q₁, HasTrace m₁ z₁ q₁ ∧
        MultiRel r D base S w₁ w₂ z₁.1 u.1 ∧ MultiLoopSynced r D cond z₁.1 u.1 ∧
        (∀ j, S ≤ j → z₁.1.mem j = tailMem j) ∧ (∀ j < base, u.1.mem j = tgt.mem j) ∧
        u.2 ≤ F * z₁.2 + (6 * D + 5) ∧ qu ≤ K * q₁) ∧
      (Prod.fst <$> mbc).eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₁).eval := by
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨addC, haddC⟩ := traceSim_bind_pick (decodeMultiData r D base S w₁ w₂ tailMem)
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u)
    (fun s u (p : ProbComp (Data (multiRegs r D) × ℕ)) => ∃ y t, p = pure (y, t) ∧ t ≤ 6 * D + 5 ∧
      ExecBoundedExact w₂ L (compileCondMulti r D cond) u y t ∧
      MultiRel r D base S w₁ w₂ s y ∧ y.mem = u.mem ∧ MultiLoopSynced r D cond s y)
    (fun z u hzu => (decodeMulti_eq hzu.2 (tailOf z hzu.1)).symm)
    (fun z u hzu =>
      let ⟨y, ⟨t, ht, hex⟩, hry, hym, hone, _, hcd⟩ :=
        compileCondMulti_execBounded (L := L) (by omega) cond hzu.2
      ⟨pure (y, t), y, t, rfl, ht, hex, hry, hym, hone, hcd⟩)
    (fun u => pure (u, 0))
  refine ⟨mb' >>= fun z₁ => addC z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2),
    ExecRandBounded.seq hmb' (m₂ := addC) fun u hu => by
      obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support hu
      obtain ⟨z₁, _, hz₁, hru, -⟩ := htb' u qb hqb
      obtain ⟨_, _, hp, _, hex, -⟩ := haddC z₁ u.1 ⟨hz₁.mem_support, hru⟩
      rw [hp]
      exact ExecRandBounded.of_execBoundedExact hex,
    fun u qu htu => by
      obtain ⟨ub, q₁, _, hub, hrest, rfl⟩ := hasTrace_bind_iff.mp htu
      obtain ⟨_, _, _, huc, hp, rfl⟩ := hasTrace_bind_iff.mp hrest
      cases hp
      obtain ⟨z₁, r₁, hr₁, hru, hzt, hzm, hzs, hrq⟩ := htb' ub q₁ hub
      obtain ⟨y, t, hpe, ht, _, hry, hym, hsy⟩ := haddC z₁ ub.1 ⟨hr₁.mem_support, hru⟩
      rw [hpe] at huc
      cases huc
      exact ⟨z₁, r₁, hr₁, hry, hsy, hzt,
        fun j hj => (congrFun hym j).trans (hzm j hj), by omega, by omega⟩, ?_⟩
  rw [← hdb']
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ub hub => ?_
  obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hub)
  obtain ⟨z₁, _, hz₁, hru, hzt, -⟩ := htb' ub qb hqb
  obtain ⟨y, t, hpe, _, _, hry, -⟩ := haddC z₁ ub.1 ⟨hz₁.mem_support, hru⟩
  simp only [hpe, ProbComp.eval_pure, PMF.pure_bind, Function.comp_apply]
  exact congrArg PMF.pure ((decodeMulti_eq hry hzt).trans (decodeMulti_eq hru hzt).symm)

private theorem multiTwoPow_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x) (h₁ : ExecRandBounded w₁ S body x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (_ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt)
    (ihb : ∃ mb', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb' ∧
      (∀ z' q', HasTrace mb' z' q' → ∃ z q, HasTrace m₁ z q ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
        (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> mb').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₁).eval)
    (ihl : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (multiLoopCode C a isU cond body) u m₂' ∧
        (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = u.mem j) ∧
          z'.2 + (6 * (3 * oversampleCap C a) + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
          q' ≤ oversampleDigits (3 * C) a * q) ∧
        (Prod.fst <$> m₂').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let mL := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace mL z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧
        z'.2 + (6 * D + 5) ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> mL).eval := by
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  set F := randMultiFirstTryFactor C a maxBits
  set K := oversampleDigits (3 * C) a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  have hFcond : 6 * D + 7 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨mb', hmb', htb', hdb'⟩ := ihb
  obtain ⟨mbc, hmbc, hstep_sup, hbc_map⟩ :=
      multiTwoPow_bodyCond hw₂ cond body htail h₁ hmb' htb' hdb'
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u ∧
      MultiLoopSynced r D cond z.1 u)
    (fun s u p => ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u p ∧
      (∀ v q₂', HasTrace p v q₂' → ∃ z q, HasTrace (m₂ s) z q ∧
        MultiRel r D base S w₁ w₂ z.1 v.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, v.1.mem j = u.mem j) ∧ v.2 + (6 * D + 5) ≤ F * z.2 ∧ q₂' ≤ K * q) ∧
      (Prod.fst <$> p).eval.map dec = (Prod.fst <$> m₂ s).eval)
    (fun z u hzu => (decodeMulti_eq hzu.2.1 (tailOf z hzu.1)).symm)
    (fun z u hzu => ihl z hzu.1 u hzu.2.1 hzu.2.2)
    (fun u => pure (u, 0))
  have hpk (u : Data (multiRegs r D)) {z₁ : Data r × ℕ} (hz₁ : z₁ ∈ m₁.support)
      (hru : MultiRel r D base S w₁ w₂ z₁.1 u) (hsy' : MultiLoopSynced r D cond z₁.1 u) :=
    hpick z₁ u ⟨hz₁, hru, hsy'⟩
  have hcont : ∀ u ∈ mbc.support,
      ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u.1 (pick u.1) := fun u hu => by
    obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support hu
    obtain ⟨z₁, _, hz₁, hru, hsy', -⟩ := hstep_sup u qu hqu
    exact (hpk u.1 hz₁.mem_support hru hsy').1
  refine ⟨mbc >>= fun z₁ => pick z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2), by
      cases isU with
      | false =>
        simp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loop_iter (m₂ := pick)
          (by
            change tgt.regs _ = _
            exact (hsy.2.mpr hc).trans hsy.1.symm) hmbc hcont
      | true =>
        simp only [multiLoopCode, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loopUntil_iter (m₂ := pick)
          (by
            change tgt.regs _ ≠ _
            exact fun he => mt hsy.2.mp hc (he.trans hsy.1)) hmbc hcont,
    fun z' q' htr => ?_, ?_⟩
  · obtain ⟨u, q₁, _, hu, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨v, q₂', _, hv, hp, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases hp
    obtain ⟨z₁, r₁, hr₁, hru, hsy', _, hzm, hzs, hrq⟩ := hstep_sup u q₁ hu
    obtain ⟨z₂, r₂, hr₂, hrv, hzt₂, hzm₂, hzs₂, hrq₂⟩ :=
      (hpk u.1 hr₁.mem_support hru hsy').2.1 v q₂' hv
    exact ⟨(z₂.1, z₁.2 + z₂.2 + 2), r₁ + r₂, hasTrace_bind_iff.mpr
      ⟨z₁, r₁, r₂, hr₁, hasTrace_bind_iff.mpr ⟨z₂, r₂, 0, hr₂, .pure _, rfl⟩, rfl⟩,
      hrv, hzt₂, fun j hj => (hzm₂ j hj).trans (hzm j hj),
      by
        have hFcond : 6 * D + 7 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
        dsimp only [D] at *
        nlinarith,
      by nlinarith⟩
  · simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun u => (Prod.fst <$> m₂ (dec u.1)).eval)
      fun u hu => by
        obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hu)
        obtain ⟨z₁, _, hz₁, hru, hsy', hzt, -⟩ := hstep_sup u qu hqu
        have h := (hpk u.1 hz₁.mem_support hru hsy').2.2
        rw [show z₁.1 = dec u.1 from (decodeMulti_eq hru hzt).symm] at h
        simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dec, D] using h]
    simpa [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      congrArg (fun ν => ν.bind fun s => (Prod.fst <$> m₂ s).eval) hbc_map

private theorem multiTwoPow_seq {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) (h₁ : ExecRandBounded w₁ S c₁ x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    {m₁' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hm₁' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁) tgt m₁')
    (ht₁ : ∀ z' q', HasTrace m₁' z' q' → ∃ z q, HasTrace m₁ z q ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
      (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = tgt.mem j) ∧
      z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q)
    (hd₁ : (Prod.fst <$> m₁').eval.map (decodeMultiData r
      (3 * oversampleCap C a) base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁).eval)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u m₂' ∧
        (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z.1 z'.1 ∧
          (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧ (∀ j < base, z'.1.mem j = u.mem j) ∧
          z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q) ∧
        (Prod.fst <$> m₂').eval.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem)
          =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) (.seq c₁ c₂)) tgt
          m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = tgt.mem j) ∧ z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u)
    (fun s u p => ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u p ∧
      (∀ z' q', HasTrace p z' q' → ∃ z q, HasTrace (m₂ s) z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        (∀ j < base, z'.1.mem j = u.mem j) ∧ z'.2 + 0 ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> p).eval.map dec = (Prod.fst <$> m₂ s).eval)
    (fun z u hzu => (decodeMulti_eq hzu.2 (tailOf z hzu.1)).symm)
    (fun z u hzu => ih₂ z hzu.1 u hzu.2)
    (fun u => pure (u, 0))
  obtain ⟨hc₂, hts, hds⟩ := traceSim_seq (extra := 0) (F := F) (K := K)
    (Rel := fun s u => MultiRel r D base S w₁ w₂ s u ∧ (∀ j, S ≤ j → s.mem j = tailMem j) ∧
      ∀ j < base, u.mem j = tgt.mem j) (dec := dec) (fun _ _ hr => decodeMulti_eq hr.1 hr.2.1)
    (fun z' q' htr => let ⟨z, q, h1, h2, h3, h4, h5, h6⟩ := ht₁ z' q' htr
      ⟨z, q, h1, ⟨h2, h3, h4⟩, by omega, h6⟩) hd₁
    (fun u ⟨z₁, hz₁, hru⟩ => (hpick z₁ u ⟨hz₁, hru.1⟩).1)
    (fun u z₁ hz₁ hru z' q' htr =>
      let ⟨z, q, h1, h2, h3, h4, h5, h6⟩ := (hpick z₁ u ⟨hz₁, hru.1⟩).2.1 z' q' htr
      ⟨z, q, h1, ⟨h2, h3, fun j hj => (h4 j hj).trans (hru.2.2 j hj)⟩, by omega, h6⟩)
    (fun u z₁ hz₁ hru => (hpick z₁ u ⟨hz₁, hru.1⟩).2.2) (by omega)
  exact ⟨_, by
      rw [compileCodeMultiWithRand_seq]
      exact ExecRandBounded.seq hm₁' hc₂,
    fun z' q' htr => let ⟨z, q, h1, h2, h3, h4⟩ := hts z' q' htr
      ⟨z, q, by simpa using h1, h2.1, h2.2.1, h2.2.2, by simpa using h3, h4⟩, by simpa using hds⟩

private theorem multiTwoPow_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t)
      (ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1))) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1)
    ∃ m', ExecRandBounded w₂ L
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) (.rand d s)) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧
        (∀ k < base, z'.1.mem k = tgt.mem k) ∧
        z'.2 + 0 ≤ randMultiFirstTryFactor C a maxBits * z.2 ∧
        q' ≤ oversampleDigits (3 * C) a * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  have hFrand : multiRandFirstTrySteps C a ≤ randMultiFirstTryFactor C a maxBits := le_max_right _ _
  obtain ⟨t, ht⟩ : ∃ t, x.regs s + 1 = 2 ^ t :=
    (OracleComp.QueriesSatisfy.liftBind_iff.mp (queriesSatisfy_bind_inv hpow).1).1
  obtain ⟨m', hm', hqm', hsup', hlaw'⟩ :=
    multiRandCode_execRandBounded_two_pow (L := base + packedWords S w₁ w₂) hw₂ hC d s hrel ht
  refine ⟨m', by simpa only [compileCodeMultiWithRand_rand] using hm', fun z' q' htr => ?_, ?_⟩
  · obtain ⟨hst, hmm, k, hrelk⟩ := hsup' z' htr.mem_support
    exact ⟨(x.set d k.val, 1), 1,
      hasTrace_bind_iff.mpr ⟨k, 1, 0, .step k (.pure k), .pure _, rfl⟩,
      hrelk, htail, fun j _ => congrFun hmm j, by omega,
      (isQueryBounded_iff_hasTrace.mp hqm' z' q' htr).trans (by omega)⟩
  · rw [Cslib.Probability.PMF.map_congr_on_support _ _ (decodeMultiData r D base S w₁ w₂ x.mem)
      fun u hu => by
        supp_cases hu with ⟨z', hz', rfl⟩
        obtain ⟨-, -, k, hrelk⟩ := hsup' z' (ProbComp.support_eval _ ▸ hz')
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hlaw']
    simp [ProbComp.eval_map, PMF.map]

private theorem multi_execRandBounded_two_pow_core {isExact : Bool}
    {C a r base S w₁ w₂ maxBits : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {tailMem : ℕ → ℕ}
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits) {src : Data r}
    {m : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → src.mem k = tailMem k)
    (h : ExecRandBounded w₁ S c src m)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let F := randMultiFirstTryFactor C a maxBits
    let K := oversampleDigits (3 * C) a
    let post (m₀ : ProbComp (Data r × ℕ)) (baseMem : ℕ → ℕ) (slack : ℕ)
        (m' : ProbComp (Data (multiRegs r D) × ℕ)) : Prop :=
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m₀ z q ∧
        MultiRel r D base S w₁ w₂ z.1 z'.1 ∧ (∀ k, S ≤ k → z.1.mem k = tailMem k) ∧
        (∀ k < base, z'.1.mem k = baseMem k) ∧ z'.2 + slack ≤ F * z.2 ∧ q' ≤ K * q) ∧
      (Prod.fst <$> m').eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₀).eval
    (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
      ∃ m', ExecRandBounded w₂ L (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt
        m' ∧
        post m tgt.mem 0 m') ∧
    (∀ isUntil cond body, c = (if isUntil then .loopUntil cond body else .loop cond body) →
      ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
        ∃ m', ExecRandBounded w₂ L (multiLoopCode C a isUntil cond body) tgt m' ∧
          post m tgt.mem (6 * D + 5) m') := by
  classical
  intro cap D L F K post
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  have mkLoop {x : Data r} {m₀ : ProbComp (Data r × ℕ)} (b : Bool) (cond : Cond r)
      (body : Code (wordBasis isExact) r) (hstep : ∀ z ∈ m₀.support, 1 ≤ z.2)
      (hi : ∀ tgt, MultiRel r D base S w₁ w₂ x tgt → MultiLoopSynced r D cond x tgt →
        ∃ m', ExecRandBounded w₂ L (multiLoopCode C a b cond body) tgt m' ∧
          post m₀ tgt.mem (6 * D + 5) m') :
      (∀ tgt, MultiRel r D base S w₁ w₂ x tgt →
        ∃ m', ExecRandBounded w₂ L (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (if b then .loopUntil cond body else .loop cond body)) tgt m' ∧ post m₀ tgt.mem 0 m') ∧
      (∀ isUntil cond' body',
        (if b then Code.loopUntil cond body else Code.loop cond body) =
          (if isUntil then Code.loopUntil cond' body' else Code.loop cond' body') →
        ∀ tgt, MultiRel r D base S w₁ w₂ x tgt → MultiLoopSynced r D cond' x tgt →
          ∃ m', ExecRandBounded w₂ L (multiLoopCode C a isUntil cond' body') tgt m' ∧
            post m₀ tgt.mem (6 * D + 5) m') :=
    ⟨fun tgt hrel => by
      cases b
      · exact compileCodeMultiWithRand_loop .. ▸ multi_two_pow_prepend_cond hw₂ hstep hrel hi
      · exact compileCodeMultiWithRand_loopUntil .. ▸ multi_two_pow_prepend_cond hw₂ hstep hrel hi,
     fun u _ _ heq => by
      cases b <;> cases u <;> cases heq
      all_goals exact hi⟩
  induction h with
  | @skip x =>
    refine ⟨fun tgt hrel => ⟨pure (tgt, 0),
      by simpa only [compileCodeMultiWithRand_skip] using ExecRandBounded.skip,
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 0), 0, .pure _, hrel, htail, fun _ _ => rfl, by omega, by omega⟩,
      by simp [decodeMulti_eq hrel htail]⟩, fun u _ _ hc => by cases u <;> cases hc⟩
  | @op o x y hb ho =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, ⟨ny, hny, hey⟩, hry, hmy⟩ :=
      compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hrel hb ho
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      (execRandBounded_mem_tail (.op hb ho) (y, 1) rfl k hk).trans (htail k hk)
    exact ⟨pure (yt, ny), by simpa only [compileCodeMultiWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun _ _ htr => by
        cases htr
        exact ⟨(y, 1), 0, .pure _, hry, hst, hmy, by nlinarith, by omega⟩,
      by simp [D, cap, decodeMulti_eq hry hst]⟩
  | @rand d s x _ =>
    exact ⟨fun tgt hrel => multiTwoPow_rand hw₂ hC d s htail hrel hpow,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    obtain ⟨m₁', hm₁', ht₁, hd₁⟩ := (ih₁ (le_trans (le_max_left _ _) hbits) htail hp₁).1 tgt hrel
    exact multiTwoPow_seq htail h₁ tgt hm₁' ht₁ hd₁ fun z₁ hz₁ =>
      (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits)
        (fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
        (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).1
  | @branch_pos cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hrel => multiTwoPow_branch hw₂ true cond pos neg hc tgt hrel fun yc hryc =>
      (ih (le_trans (le_max_left _ _) hbits) htail
        ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hrel => multiTwoPow_branch hw₂ false cond pos neg hc tgt hrel fun yc hryc =>
      (ih (le_trans (le_max_right _ _) hbits) htail
        ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body _ hc =>
    exact mkLoop false cond body (fun z hz => by simp_all)
      (multiTwoPow_loopExit false cond body htail hc)
  | @loopUntil_exit cond body _ hc =>
    exact mkLoop true cond body (fun z hz => by simp_all)
      (multiTwoPow_loopExit true cond body htail hc)
  | @loop_iter cond body _ _ _ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    exact mkLoop false cond body (fun z hz => by
        supp_cases hz with ⟨_, _, _, _, rfl⟩
        omega)
      fun tgt hrel hsy => multiTwoPow_loopIter hw₂ false cond body htail hc h₁ tgt hrel hsy
        ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
          (ih₂ z₁ hz₁ hbits (fun j hj =>
            (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
            (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 false cond body rfl u hru hsy'
  | @loopUntil_iter cond body _ _ _ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    exact mkLoop true cond body (fun z hz => by
        supp_cases hz with ⟨_, _, _, _, rfl⟩
        omega)
      fun tgt hrel hsy => multiTwoPow_loopIter hw₂ true cond body htail hc h₁ tgt hrel hsy
        ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
          (ih₂ z₁ hz₁ hbits (fun j hj =>
            (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
            (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 true cond body rfl u hru hsy'


/-- Zero-retry worst-case bidirectional simulation for full `ExecRandBounded` derivations (including
`Code.loopUntil`). On the growing fast path (`w₁ ≤ w₂`), holds for arbitrary (including non-dyadic)
draws with worst-case time `singleStepFactor * T + randBidirOverhead r C a` and at most `R` target
`rand` calls; on the shrinking path (`w₂ < w₁`), requires every executed source `rand` to have
dyadic range `b + 1 = 2 ^ t`. Valid for every oversampling exponent `a : ℕ` (including `a = 0`). -/
theorem compileCodeRand_execRandBounded_two_pow {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m)
    (hpow : w₂ < w₁ → OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R) :
    let D := 3 * oversampleCap C a
    let T_tgt := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    let R_tgt := if w₁ ≤ w₂ then R else oversampleDigits (3 * C) a * R
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (compileCodeRand isExact C a c) tgt m' ∧
      m'.IsQueryBounded R_tgt ∧
      (∀ z ∈ m'.support, z.2 ≤ T_tgt ∧ z.1.Bounded w₂ ∧
        (∀ addr < base, z.1.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.1.comap (Fin.castAdd r)))
          (z.1.comap (Fin.castAdd r))) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, -⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨m', hm', isQueryBounded_iff_hasTrace.mpr fun z' q' hq' => ?_, fun z' hz' => ?_, hd⟩
    · obtain ⟨z, q, hzt, -, -, -, -, -, hzq⟩ := htr z' q' hq'
      exact hzq.trans (isQueryBounded_iff_hasTrace.mp hR z q hzt)
    · obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
      obtain ⟨z, _, hzt, hzb, hzr, hztail, hzm, hzs, -⟩ := htr z' q' hq'
      have := hT z hzt.mem_support
      have hdk := decodeMulti_eq hzr hztail
      refine ⟨by nlinarith, hzb, hzm, hdk.symm ▸ hzr⟩
  · simp only [hle, ↓reduceIte]
    set L := base + packedWords S w₁ w₂
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
    obtain ⟨mm, hmm, htm, hdm⟩ :=
      (multi_execRandBounded_two_pow_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h
        (hpow (Nat.lt_of_not_ge hle))).1 _ hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hfull := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact h1) (m₂ := fun _ => _)
        fun _ hw => by
      supp_cases hw
      have hlt : t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) := by
        rw [hwSlot, hw₁eq]
        dsimp only [D] at *
        omega
      exact (hmm.rename hinj).branch_pos (cond := .lt wSlot (Fin.castAdd r (multiWidthReg r D)))
        (neg := Code.seq (unpackAllRegsCode r D)
          (Code.seq ((compileCodeSingleWithRand isExact (singleRandCode r) c).rename
            (bidirSingleMap r (oversampleCap C a)))
            (packAllRegsCode r D))) hlt
    rw [compileCodeRand_def, compileCodeWithRand_def]
    refine ⟨_, hfull, isQueryBounded_iff_hasTrace.mpr fun z' q' htr => ?_, fun z' hz' => ?_, ?_⟩
    · obtain ⟨_, _, _, h1t, hr1, rfl⟩ := hasTrace_bind_iff.mp htr
      obtain ⟨_, _, _, hm1, hp, rfl⟩ := hasTrace_bind_iff.mp hr1
      obtain ⟨_, hm2, rfl⟩ := hasTrace_map_iff.mp hm1
      obtain ⟨z₀', hz₀', rfl⟩ := hasTrace_map_iff.mp hm2
      cases h1t
      cases hp
      obtain ⟨z, q, htz, -, -, -, -, hzq⟩ := htm z₀' _ hz₀'
      simpa using hzq.trans (Nat.mul_le_mul_left _ (isQueryBounded_iff_hasTrace.mp hR z q htz))
    · supp_cases hz' with ⟨_, ⟨_, ⟨z₀', hz₀', rfl⟩, rfl⟩, rfl⟩
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz₀'
      obtain ⟨z, _, htz, hzr, hzt, hzm, hzs, -⟩ := htm z₀' q' hq'
      have hzt' := hT z htz.mem_support
      have hmul := le_trans hzs (Nat.mul_le_mul_left _ hzt')
      refine ⟨Nat.add_le_add_right hmul 2 |>.trans_eq' (by
        dsimp only
        omega),
        Data.Bounded.extend hinj hzr.tgt_bounded ht₁b, hzm, ?_⟩
      rw [Data.comap_extend hinj, decodeMulti_eq hzr hzt]
      exact hzr
    · rw [← hdm]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_map, PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      exact Cslib.Probability.PMF.map_congr_on_support mm.eval
        (fun z₀' => decodeMultiData r D base S w₁ w₂ src.mem
          ((z₀'.1.extend (Fin.castAdd r) t₁).comap (Fin.castAdd r)))
        (fun z₀' => decodeMultiData r D base S w₁ w₂ src.mem z₀'.1) fun z₀' _ =>
        congrArg (decodeMultiData r D base S w₁ w₂ src.mem) (Data.comap_extend hinj z₀'.1 t₁)


end Cslib.WordRAM.WordSize
