/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.OKVS.Seeded
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Programmed-Query OKVS-Based OPPRF Table Layer in the Ideal-OPRF Hybrid Model

This module formalizes the static, programmed-query OKVS-encoded table layer of an oblivious
programmable pseudorandom function (OPPRF) built from a seeded fallible linear OKVS
(`Cslib.Crypto.OKVS.SeededLinearOKVS`) in the ideal-OPRF hybrid model, motivated by the OKVS/OPRF
literature ([GarimellaPinkasRosulekTrieuYanai2021], [RindalSchoppmann2021]). This is an original
formalization; no correspondence to a numbered statement of the cited papers is claimed.

Given a seeded linear OKVS `O : SeededLinearOKVS K R Seed n m`, injective programmed keys
`keys : Fin n → K`, multi-column payloads `vals : Fin n → Fin C → R`, a fixed static subset of
programmed receiver queries `Q : Finset (Fin n)`, and fixed ideal-OPRF evaluations
`padQ : Q → Fin C → R` on `Q`:

1. The ideal-OPRF-hybrid table experiment draws `seed ← O.seedDist`, a uniform coset mask
   `r : Fin C → Fin m → R`, and independent uniform unqueried OPRF pads
   `u : Fin C → {i : Fin n // i ∉ Q} → R`, then encodes the masked targets
   `vals i c + padQ ⟨i, hi⟩ c` (on `Q`) and `vals i c + u c ⟨i, hi⟩` (off `Q`) into a `C`-column
   table via `O.cosetEncodeMat` (`idealOPRFTableDist`), returning `(seed, table)` (aborting with
   `none` on encoder failure rather than retrying seeds). This models a consistent ideal OPRF only
   when `Function.Injective keys`.
2. On any queried key `k` with OPRF pad `pad : Fin C → R`, the receiver recovers
   `decode (T c) k - pad c` (`opprfEval`).

## Relation to `Cslib.Crypto.ProgrammablePRF` and scope

`Cslib.Crypto.ProgrammablePRF` formalizes key-punctured/programmable PRFs for a single evaluator.
This module formalizes the two-party ideal-OPRF-hybrid table layer where a sender programs `n`
key-payload pairs into a seeded OKVS table and a semi-honest receiver evaluates on a static subset
`Q` of programmed keys.

* **Ideal-OPRF hybrid model (deliberate model boundaries):**
  - OPRF evaluations on `Qᶜ` are modeled as independent uniform ring elements rather than
    instantiated from VOLE or a random oracle (valid as a consistent OPRF only under
    `Function.Injective keys`).
  - Queries are static and restricted to programmed keys (`Q : Finset (Fin n)`), conditioned on
    fixed `padQ`, emitting only `(seed, table)` (not the joint `(pad_Y, seed, table)` view of a
    mixed query set `Y`).
  - On encoder failure, the experiment aborts with `(seed, none)` rather than resampling seeds;
    `CslibFrontier/Crypto/Primitives/OKVS/Seeded.lean` likewise provides abstract seeded linear
    OKVS instances without a compact-seed/random-support peeling failure bound.
* **Information-theoretic static programmed-query sender privacy
  (`idealOPRFTableDist_programmed_sender_privacy_closeTo_sim`):** For fixed injective `keys`,
  static programmed-query subset `Q`, and fixed `padQ`, `idealOPRFTableDist` is `O.failBound`-close
  in total variation to the `noncomputable` information-theoretic simulator law
  `idealOPRFReceiverSim` (no efficiency claim), which takes `keys |_ Q` and `(vals + padQ) |_ Q`
  indexed by `ι := ↥Q` (hence receives `|Q|` and `keys '' Q`, hiding only `Q`'s sender-side index
  positions inside `Fin n` and the unqueried pairs `(keys i, vals i)` for `i ∉ Q`, not membership
  in `Set.range keys` for mixed query sets).
* **Out of scope (deliberate boundaries of this table layer):** Full mixed-query OPPRF sender
  privacy simulating `(pad_Y, seed, table)` from `(Y, out_Y)` without learning `Y ∩ Set.range keys`,
  evaluations and output uniformity on unprogrammed keys (`k ∉ Set.range keys`), adaptive queries,
  simulator efficiency, the sender's view / receiver privacy in an interactive OPRF instantiation,
  and multi-column equivalence with `Cslib.Crypto.OKVS.encodeDist` (single-vector equivalence is in
  `CslibFrontier/Crypto/Primitives/OKVS/Seeded.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist`, `Cslib.Crypto.Protocols.OPPRF.opprfEval`:
  exposed multi-column ideal-OPRF-hybrid programmed-query OKVS-OPPRF table distribution (over
  `(seed, table)` given fixed `Q` and `padQ`) and receiver evaluation.
* `Cslib.Crypto.Protocols.OPPRF.idealOPRFReceiverSim`: exposed `noncomputable`
  information-theoretic simulated `(seed, table)` law (`PMF`, no efficiency claim) taking an
  arbitrary finite index type `ι`, queried programmed keys `keysQ : ι → K`, and masked queried
  targets `targetQ : ι → Fin C → R`.

## Main results

* `Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_eval_correct_le`: in the ideal-OPRF hybrid
  model, every queried programmed key `i ∈ Q` decodes to its exact payload `vals i`, except with
  probability at most `O.failBound`.
* `Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_programmed_sender_privacy_closeTo_sim`:
  information-theoretic static programmed-query sender privacy conditional on fixed `padQ` in the
  ideal-OPRF hybrid model — `idealOPRFTableDist` is `O.failBound`-close in total variation to the
  `noncomputable` simulator `idealOPRFReceiverSim` on `(keys |_ Q, (vals + padQ) |_ Q)`, hiding
  `Q`'s index positions in `Fin n` and all unqueried `(keys i, vals i)` (not `|Q|`, `keys '' Q`,
  or membership in `Set.range keys` for mixed query sets).
* `Cslib.Crypto.Protocols.OPPRF.idealOPRFTableDist_unqueried_closeTo_uniform`: multi-column
  unqueried obliviousness (`Q = ∅`) in the ideal-OPRF hybrid model — `idealOPRFTableDist` is
  `O.failBound`-close in total variation to `(seed, some T)` with independent uniform
  `T : Fin C → Fin m → R`.

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*]
  [RindalSchoppmann2021].
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib.Crypto.OKVS Cslib.Probability Matrix
open scoped ENNReal

section MultiColumn

variable {K R Seed : Type*} [Ring R] [Fintype R] {n m C : ℕ}

/-- Multi-column ideal-OPRF-hybrid OKVS-OPPRF distribution over `(seed, table)`. -/
@[expose] noncomputable def idealOPRFTableDist (O : SeededLinearOKVS K R Seed n m)
    (keys : Fin n → K) (vals : Fin n → Fin C → R) (Q : Finset (Fin n))
    (padQ : Q → Fin C → R) : PMF (Seed × Option (Fin C → Fin m → R)) :=
  O.seedDist.bind fun seed =>
    (PMF.uniformOfFintype (Fin C → Fin m → R)).bind fun r =>
      (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map fun u =>
        (seed, O.cosetEncodeMat seed keys
          (fun c i =>
            if hi : i ∈ Q then vals i c + padQ ⟨i, hi⟩ c else vals i c + u c ⟨i, hi⟩) r)

/-- Receiver evaluation of an OKVS-OPPRF table on key `k` using its OPRF pad `pad`. -/
@[expose] def opprfEval (O : SeededLinearOKVS K R Seed n m) (seed : Seed)
    (table : Option (Fin C → Fin m → R)) (pad : Fin C → R) (k : K) : Option (Fin C → R) :=
  table.map fun T c => (O.okvsOfSeed seed).decode (T c) k - pad c

open Classical in
/-- `noncomputable` information-theoretic simulated `(seed, table)` law (`PMF`, no efficiency
claim) for static programmed-query sender privacy conditional on fixed `padQ` in the ideal-OPRF
hybrid model: takes an arbitrary finite index type `ι`, the queried programmed keys `keysQ : ι → K`,
and the masked queried targets `targetQ : ι → Fin C → R` (so it receives `|ι|` and the queried keys,
while remaining independent of the sender-side index positions of `Q` inside `Fin n` and of all
unqueried `(keys i, vals i)`). Draws `seed ← O.seedDist` and classically samples uniformly from
the affine coset matching `targetQ` on `keysQ` when nonempty (`none` otherwise). -/
@[expose] noncomputable def idealOPRFReceiverSim {ι : Type*} [Fintype ι]
    (O : SeededLinearOKVS K R Seed n m) (keysQ : ι → K) (targetQ : ι → Fin C → R) :
    PMF (Seed × Option (Fin C → Fin m → R)) :=
  O.seedDist.bind fun seed =>
    let Coset := {T : Fin C → Fin m → R //
      ∀ (i : ι) (c : Fin C), (O.okvsOfSeed seed).decode (T c) (keysQ i) = targetQ i c}
    if hne : Nonempty Coset then
      (@PMF.uniformOfFintype Coset _ hne).map fun T => (seed, some T.val)
    else
      PMF.pure (seed, none)

/-- **Multi-column ideal-OPRF-hybrid OPPRF correctness:** on injective keys in the ideal-OPRF
hybrid model, every queried key `i : Q` evaluates to its programmed payload `vals i.val` except
with probability at most `O.failBound`. -/
theorem idealOPRFTableDist_eval_correct_le (O : SeededLinearOKVS K R Seed n m) (keys : Fin n → K)
    (vals : Fin n → Fin C → R) (Q : Finset (Fin n)) (padQ : Q → Fin C → R)
    (hinj : Function.Injective keys) :
    (idealOPRFTableDist O keys vals Q padQ).toOuterMeasure
        {p | ∃ i : Q, opprfEval O p.1 p.2 (padQ i) (keys i.val) ≠ some (vals i.val)} ≤
      O.failBound := by
  unfold idealOPRFTableDist
  rw [← add_zero O.failBound]
  refine O.toOuterMeasure_seedDist_bind_le_failBound keys hinj _ _ 0 fun s hok => ?_
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro p hp ⟨⟨i, hiQ⟩, hne⟩
  supp_cases hp with ⟨r, u, rfl⟩
  let vs : Fin C → Fin n → R := fun c j =>
    if hj : j ∈ Q then vals j c + padQ ⟨j, hj⟩ c else vals j c + u c ⟨j, hj⟩
  obtain ⟨T, hT⟩ :=
    Option.isSome_iff_exists.mp ((O.isSome_cosetEncodeMat_iff s keys vs r).mpr hok)
  apply hne
  dsimp only [opprfEval]
  rw [show O.cosetEncodeMat s keys vs r = some T from hT, Option.map_some]
  refine congrArg some (funext fun c => ?_)
  have hdec := O.decode_cosetEncodeMat hT c i
  simp only [vs, hiQ, ↓reduceDIte] at hdec
  rw [hdec, add_sub_cancel_right]

/-- **Information-theoretic static programmed-query sender privacy conditional on fixed `padQ` in
the ideal-OPRF hybrid model:** for fixed injective `keys`, static programmed-query subset `Q`, and
fixed `padQ`, `idealOPRFTableDist` (emitting `(seed, table)`) is `O.failBound`-close in total
variation (`CloseTo`) to the `noncomputable` simulator law `idealOPRFReceiverSim` (no efficiency
claim) evaluated on `keys |_ Q` and `(vals + padQ) |_ Q` (hiding `Q`'s index positions in `Fin n`
and all unqueried `(keys i, vals i)`, not `|Q|`, `keys '' Q`, or membership in `Set.range keys`
for mixed query sets). -/
theorem idealOPRFTableDist_programmed_sender_privacy_closeTo_sim
    (O : SeededLinearOKVS K R Seed n m)
    (keys : Fin n → K) (vals : Fin n → Fin C → R) (Q : Finset (Fin n))
    (padQ : Q → Fin C → R) (hinj : Function.Injective keys) :
    CloseTo
      (idealOPRFTableDist O keys vals Q padQ)
      (idealOPRFReceiverSim O (fun i : Q => keys i.val) (fun i c => vals i.val c + padQ i c))
      O.failBound := by
  classical
  unfold idealOPRFTableDist idealOPRFReceiverSim
  rw [← add_zero O.failBound]
  refine O.closeTo_seedDist_bind_le_failBound keys hinj _ _ 0 fun seed hok => ?_
  let targetFull : Fin C → Fin n → R := fun c i =>
    if hi : i ∈ Q then vals i c + padQ ⟨i, hi⟩ c else 0
  have hshift :
      ((PMF.uniformOfFintype (Fin C → Fin m → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map fun u =>
          (seed, O.cosetEncodeMat seed keys
            (fun c i => if hi : i ∈ Q then vals i c + padQ ⟨i, hi⟩ c
              else vals i c + u c ⟨i, hi⟩) r)) =
      ((PMF.uniformOfFintype (Fin C → Fin m → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin C → {i : Fin n // i ∉ Q} → R)).map fun u =>
          O.cosetEncodeMat seed keys
            (fun c i => if hi : i ∈ Q then targetFull c i else u c ⟨i, hi⟩) r).map
        (seed, ·) := by
    rw [PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype (Fin C → Fin m → R)).bind) (funext fun r => ?_)
    rw [PMF.map_comp]
    let e : (Fin C → {i : Fin n // i ∉ Q} → R) ≃ (Fin C → {i : Fin n // i ∉ Q} → R) :=
      Equiv.piCongrRight fun c => Equiv.piCongrRight fun i => Equiv.addLeft (vals i.val c)
    relabel_uniform e with u
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    congr 1
    funext c i
    by_cases hi : i ∈ Q <;> simp [hi, targetFull, e]
  let eCoset :
      {T : Fin C → Fin m → R //
        ∀ c, ∀ i ∈ Q, (O.okvsOfSeed seed).decode (T c) (keys i) = targetFull c i} ≃
      {T : Fin C → Fin m → R //
        ∀ (i : Q) (c : Fin C),
          (O.okvsOfSeed seed).decode (T c) (keys i.val) = vals i.val c + padQ i c} :=
    Equiv.subtypeEquivRight fun _ =>
      ⟨fun h i c => by simpa [targetFull, i.property] using h c i.val i.property,
       fun h c i hi => by simpa [targetFull, hi] using h ⟨i, hi⟩ c⟩
  have hne₁ := O.cosetEncodeMat_subset_nonempty (vals := targetFull) Q hok
  have hne₂ : Nonempty {T : Fin C → Fin m → R //
      ∀ (i : Q) (c : Fin C),
        (O.okvsOfSeed seed).decode (T c) (keys i.val) = vals i.val c + padQ i c} :=
    ⟨eCoset (Classical.arbitrary _)⟩
  rw [hshift, O.cosetEncodeMat_uniform_on_subset seed keys targetFull Q hok, PMF.map_comp]
  simp only [hne₂, ↓reduceDIte, Function.comp_def]
  have heq :
      ((@PMF.uniformOfFintype _ _ hne₁).map fun T => (seed, some T.val)) =
      ((@PMF.uniformOfFintype _ _ hne₂).map fun T => (seed, some T.val)) := by
    relabel_uniform eCoset
  rw [heq]
  exact CloseTo.refl _

/-- **Multi-column unqueried obliviousness (`Q = ∅`) in the ideal-OPRF hybrid model:** when the
receiver queries no programmed keys, `idealOPRFTableDist` is `O.failBound`-close in total variation
to `(seed, some T)` with independent uniform `T : Fin C → Fin m → R`. -/
theorem idealOPRFTableDist_unqueried_closeTo_uniform (O : SeededLinearOKVS K R Seed n m)
    (keys : Fin n → K) (vals : Fin n → Fin C → R) (padQ : (∅ : Finset (Fin n)) → Fin C → R)
    (hinj : Function.Injective keys) :
    CloseTo
      (idealOPRFTableDist O keys vals ∅ padQ)
      (O.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun T => (seed, some T))
      O.failBound := by
  classical
  have hsim : idealOPRFReceiverSim O (fun i : (∅ : Finset (Fin n)) => keys i.val)
      (fun i c => vals i.val c + padQ i c) =
      O.seedDist.bind fun seed =>
        (PMF.uniformOfFintype (Fin C → Fin m → R)).map fun T => (seed, some T) := by
    unfold idealOPRFReceiverSim
    refine congrArg O.seedDist.bind (funext fun seed => ?_)
    let eAll : {T : Fin C → Fin m → R // ∀ (i : (∅ : Finset (Fin n))) (c : Fin C),
        (O.okvsOfSeed seed).decode (T c) (keys i.val) = vals i.val c + padQ i c} ≃
        (Fin C → Fin m → R) :=
      Equiv.subtypeUnivEquiv fun _ i _ => (Finset.notMem_empty i.val i.property).elim
    have hne : Nonempty {T : Fin C → Fin m → R // ∀ (i : (∅ : Finset (Fin n))) (c : Fin C),
        (O.okvsOfSeed seed).decode (T c) (keys i.val) = vals i.val c + padQ i c} :=
      ⟨eAll.symm 0⟩
    simp only [hne, ↓reduceDIte]
    relabel_uniform eAll
  rw [← hsim]
  exact idealOPRFTableDist_programmed_sender_privacy_closeTo_sim O keys vals ∅ padQ hinj

end MultiColumn

section Witness

/-- Concrete non-vacuous witness over `ZMod 5` with non-square `(n = 2, m = 3, C = 3)` and genuine
sparse supports of size 2 out of 3, checking both the zero-failure Vandermonde instance
(`failBound = 0`) and the genuinely seeded, fallible sparse-matrix instance
(`SeededLinearOKVS.ofSparse`, `failBound = 2 / 5 < 1`, explicit failing seed `0` returning `none`
and explicit succeeding seed returning `some`). -/
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (hashSet : ZMod 5 → Finset (Fin 3))
      (hmatch : ∀ keys : Fin 2 → ZMod 5, Function.Injective keys →
        HasLeftPerfectMatching (hashSet ∘ keys)),
      let OS := SeededLinearOKVS.ofSparse (F := ZMod 5) hashSet hmatch
      let OV := SeededLinearOKVS.ofVandermonde (ZMod 5) (n := 2) (m := 3) (by decide)
      let keys : Fin 2 → ZMod 5 := ![0, 1]
      let vals : Fin 2 → Fin 3 → ZMod 5 := fun i c => (i.val + c.val : ZMod 5)
      let Q : Finset (Fin 2) := {0}
      let padQ : Q → Fin 3 → ZMod 5 := fun i c => (2 * c.val + i.val.val : ZMod 5)
      (∀ k, (hashSet k).card = 2) ∧
        OS.failBound < 1 ∧
        OS.detEncode (fun _ _ => 0) keys 0 = none ∧
        (OS.detEncode (fun k j => if k.val = j.val then 1 else 0) keys 0).isSome ∧
        (idealOPRFTableDist OS keys vals Q padQ).toOuterMeasure
            {p | ∃ i : Q, opprfEval OS p.1 p.2 (padQ i) (keys i.val) ≠ some (vals i.val)} ≤
          (2 : ℝ≥0∞) / 5 ∧
        CloseTo (idealOPRFTableDist OS keys vals Q padQ)
          (idealOPRFReceiverSim OS (fun i : Q => keys i.val) (fun i c => vals i.val c + padQ i c))
          ((2 : ℝ≥0∞) / 5) ∧
        CloseTo (idealOPRFTableDist OV keys vals Q padQ)
          (idealOPRFReceiverSim OV (fun i : Q => keys i.val) (fun i c => vals i.val c + padQ i c))
          0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let hashSet : ZMod 5 → Finset (Fin 3) := fun k =>
    {⟨k.val % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩,
     ⟨(k.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩}
  have hcard : ∀ k : ZMod 5, (hashSet k).card = 2 := fun k =>
    Finset.card_pair fun h => by
      have hval : k.val % 3 = (k.val + 1) % 3 := congrArg Fin.val h
      omega
  have hmatch : ∀ keys : Fin 2 → ZMod 5, Function.Injective keys →
      HasLeftPerfectMatching (hashSet ∘ keys) := fun keys _ => by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hcard]; decide : 0 < (hashSet (keys 0)).card)
    have h1 := Finset.card_sdiff_add_card_inter (hashSet (keys 1)) {j₀}
    have h2 : (hashSet (keys 1) ∩ {j₀}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by rw [hcard] at h1; omega :
      0 < (hashSet (keys 1) \ {j₀}).card)
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj₁
    refine ⟨![j₀, j₁], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all,
      fun i => by fin_cases i <;> simp [hj₀, hj₁.1]⟩
  refine ⟨hashSet, hmatch, ?_⟩
  intro OS OV keys vals Q padQ
  have hinj : Function.Injective keys := by decide
  have hlt : OS.failBound < 1 := by
    change ((2 : ℝ≥0∞) / Fintype.card (ZMod 5)) < 1
    rw [ZMod.card, ENNReal.div_lt_iff (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have hnone : OS.detEncode (fun _ _ => 0) keys 0 = none := by
    classical
    simp only [OS, SeededLinearOKVS.ofSparse, SeededLinearOKVS.ofFailBound]
    have hns : ¬Function.Surjective
        (sparseOKVS hashSet (fun _ _ => (0 : ZMod 5)) |>.rowMatrix keys).mulVec := by
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
      have h0 := congrFun hv 0
      simp [sparseOKVS, LinearOKVS.rowMatrix, Matrix.mulVec, dotProduct] at h0
    simp only [hns, ↓reduceIte]
  have hsome : (OS.detEncode (fun k j => if k.val = j.val then 1 else 0) keys 0).isSome := by
    classical
    simp only [OS, SeededLinearOKVS.ofSparse, SeededLinearOKVS.ofFailBound]
    have hs : Function.Surjective
        (sparseOKVS hashSet (fun k j => if k.val = j.val then (1 : ZMod 5) else 0)
          |>.rowMatrix keys).mulVec := fun b =>
      ⟨fun j => if h : j.val < 2 then b ⟨j.val, h⟩ else 0, funext fun i => by
        fin_cases i <;>
          simp [sparseOKVS, hashSet, keys, LinearOKVS.rowMatrix, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, ZMod.val_zero, ZMod.val_one]⟩
    simp only [hs, ↓reduceIte, Option.isSome_some]
  refine ⟨hcard, hlt, hnone, hsome, ?_, ?_,
    idealOPRFTableDist_programmed_sender_privacy_closeTo_sim OV keys vals Q padQ hinj⟩
  · have hcorr := idealOPRFTableDist_eval_correct_le OS keys vals Q padQ hinj
    simpa [OS, SeededLinearOKVS.ofSparse, SeededLinearOKVS.ofFailBound, ZMod.card] using hcorr
  · have hpriv := idealOPRFTableDist_programmed_sender_privacy_closeTo_sim OS keys vals Q padQ hinj
    simpa [OS, SeededLinearOKVS.ofSparse, SeededLinearOKVS.ofFailBound, ZMod.card] using hpriv

end Witness

end Cslib.Crypto.Protocols.OPPRF
