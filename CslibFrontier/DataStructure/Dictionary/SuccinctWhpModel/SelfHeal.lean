/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.Valid
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Ring

/-!
# Pure Deamortized WHP Succinct Dynamic Dictionary: Mode Transitions and Self-Healing

This module defines the in-place `.fast ↔ .fallback` mode transitions (`fastToCsr`, `csrToFast`,
`trySelfHeal`) and top-level step/run transitions (`whpStepPure`, `whpRunPure`), and establishes
their exact prefix-sum layouts and invariant-preservation specifications.

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.buildFbStart`, `fastToCsr`, `csrToFast`,
  `trySelfHeal`, `whpStepPure`, `whpRunPure`: mode-conversion and top-level transition functions.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.buildFbStart_spec`, `backPrefix_spec`,
  `csrToFast_bounds_of_good`, `ValidFastState.fastToCsr_spec`, `trySelfHeal_spec`,
  `csrStepOp_spec`: exact mode-conversion and fallback-step correctness.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

/-! ## Section 3: In-place `fastToCsr`, `csrToFast`, `trySelfHeal`, and `whpStepPure` -/

/-- Prefix sums `0, bktCount 0, bktCount 0 + bktCount 1, …` up to `M`. -/
@[expose] def buildFbStart (M : ℕ) (bktCount : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => buildFbStart M bktCount k + (if k < M then bktCount k else 0)

/-- Whether physical slot `p` of `fs` holds a live item: a front slot `b * cf + loc` with
`loc < bktCount b`, or a pool slot whose owner `(b, k)` points back to it. -/
@[expose] def fastToCsrAct (n_max : ℕ) (fs : FastState) (p : ℕ) : Bool :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  if p < M * cf then
    if 0 < cf then decide (p / cf < M ∧ p % cf < fs.bktCount (p / cf)) else false
  else
    let poolIdx := p - M * cf
    if poolIdx < poolSizeWhp n_max ∧ 0 < cb then
      let enc := fs.poolOwner poolIdx
      decide (enc / cb < M ∧ cf + enc % cb < fs.bktCount (enc / cb) ∧
        fs.backPtr (enc / cb) (enc % cb) = poolIdx)
    else false

/-- CSR index `fbStart b + loc` that `fastToCsr` assigns to the item at physical slot `p` of
coordinate `(b, loc)`. -/
@[expose] def fastToCsrDest (n_max : ℕ) (fs : FastState) (p : ℕ) : ℕ :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  let fb := buildFbStart M fs.bktCount
  if p < M * cf then
    if 0 < cf then fb (p / cf) + p % cf else 0
  else
    let enc := fs.poolOwner (p - M * cf)
    if 0 < cb then fb (enc / cb) + cf + enc % cb else 0

/-- Convert `FastState` in place via `permuteByTarget` into an equivalent `CsrState`. -/
@[expose] def fastToCsr (n_max : ℕ) (fs : FastState) : CsrState :=
  let pv := permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs)
    fs.quotArr fs.valArr
  ⟨buildFbStart (numBucketsWhp n_max) fs.bktCount, pv.1, pv.2⟩

/-- Prefix sums of backyard excesses `∑_{b' < k} ((fbStart (b' + 1) - fbStart b') - capFront)`. -/
@[expose] def buildBackPrefix (M cf : ℕ) (fbStart : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    buildBackPrefix M cf fbStart k + (if k < M then (fbStart (k + 1) - fbStart k) - cf else 0)

/-- Build a fresh `BTreeSlice` for bucket `b` inserting coordinates `0 .. rem - 1` under `salt`. -/
@[expose] def buildBucketSlice (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (quotArr : ℕ → ℕ) (backPtr : ℕ → ℕ → ℕ) (b salt : ℕ) : ℕ → BTreeSlice
  | 0 => zeroBTreeSlice
  | loc + 1 =>
    let prev := buildBucketSlice c U n_max θ quotArr backPtr b salt loc
    let cf := capFrontWhp n_max
    let p := if loc < cf then b * cf + loc else numBucketsWhp n_max * cf + backPtr b (loc - cf)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b (quotArr p)
    let fp :=
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) prev fp loc

/-- Convert `CsrState` in place via `permuteByTarget` into a clean `FastState` using verified
collision-free `salts`. -/
@[expose] def csrToFast (c U n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState)
    (salts : ℕ → ℕ) : FastState :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  let N := csr.fbStart M
  let bktCnt : ℕ → ℕ := fun b => if b < M then csr.fbStart (b + 1) - csr.fbStart b else 0
  let bp := buildBackPrefix M cf csr.fbStart
  let totalBack := bp M
  let backPtr : ℕ → ℕ → ℕ := fun b k =>
    if b < M ∧ k < bktCnt b - cf then bp b + k else 0
  let act₀ : ℕ → Bool := fun i => decide (i < N)
  let dest : ℕ → ℕ := fun i =>
    let b := csrBucketOfIdx csr.fbStart i M
    let loc := i - csr.fbStart b
    if loc < cf then b * cf + loc
    else M * cf + backPtr b (loc - cf)
  let pv := permuteByTarget n_max dest act₀ csr.qArr csr.vArr
  let q' := pv.1
  let v' := pv.2
  let findOwner : ℕ → ℕ := fun poolIdx =>
    let b := csrBucketOfIdx bp poolIdx M
    let k := poolIdx - bp b
    if poolIdx < totalBack then b * cb + k else 0
  let freeTop := poolSizeWhp n_max - totalBack
  { quotArr := q'
    valArr := v'
    locState := fun b loc => if b < M ∧ loc < bktCnt b then 1 else 0
    bktCount := bktCnt
    bktSalt := fun b => if b < M then salts b else 0
    liveRole := fun _ => 0
    liveInsCount := bktCnt
    overmarsRole := fun _ => 1
    overmarsActive := fun _ => 0
    overmarsCursor := fun _ => 0
    overmarsInsCount := fun _ => 0
    rebDoneFlag := fun _ => 0
    rebQueued := fun _ => 0
    backPtr := backPtr
    poolFreeTop := freeTop
    poolFreeStack := fun j => if j < freeTop then totalBack + j else 0
    poolOwner := findOwner
    slices := fun sIdx =>
      let b := sIdx / 3
      let role := sIdx % 3
      if b < M ∧ role = 0 then
        buildBucketSlice c U n_max θ q' backPtr b (salts b) (bktCnt b)
      else zeroBTreeSlice
    buf := fun _ => emptyBufTrie
    curEp := 0
    epochClock := 0
    rebStage := 5
    stageCursor := 0
    dirtyCount := 0
    dirtyBuckets := fun _ => 0
    dirtyIdx := 0
    rebCandSalt := 0
    rebScanCursor := 0
    rebInsCount := 0
    rebCollision := 0 }

/-- Execute one operation on `CsrState` (`query`, `delete`, `insert`). -/
@[expose] def csrStepOp (c U n_max : ℕ) (θ₁ : BktSeed c U n_max) (csr : CsrState)
    (op : Dynamic.Op U) : CsrState × Option ℕ :=
  let h1 := bktHash c U n_max θ₁
  let M := numBucketsWhp n_max
  match op with
  | .query u =>
    (csr, csrQuery csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val))
  | .delete u =>
    (csrDelete M csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val), none)
  | .insert u v =>
    (csrInsert M csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val) v, none)

/-- Check `GoodSeedOnState` on `csr`; if `true`, immediately self-heal into `.fast`, else remain in
`.fallback`. -/
@[expose] def trySelfHeal (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) : WhpDictState :=
  let (ok, salts) := checkGoodSeedOnState c U n_max θ csr
  if ok then .fast (csrToFast c U n_max θ csr salts)
  else .fallback csr

/-- Single-operation deterministic transition of the WHP succinct dynamic dictionary for fixed seed
`θ`. -/
@[expose] def whpStepPure (c U n_max : ℕ) (θ : SeedWhp c U n_max) (st : WhpDictState)
    (op : Dynamic.Op U) : WhpDictState × Option ℕ :=
  match st with
  | .small sm =>
    match op with
    | .query u => (.small sm, smallQuery n_max sm u.val)
    | .delete u => (.small (smallDelete n_max sm u.val), none)
    | .insert u v => (.small (smallInsert n_max sm u.val v), none)
  | .fast fs =>
    match fastStepPure c U n_max θ fs op with
    | some (fs', res) => (.fast fs', res)
    | none =>
      let csr0 := fastToCsr n_max fs
      let (csr1, res) := csrStepOp c U n_max θ.bkt csr0 op
      (trySelfHeal c U n_max θ csr1, res)
  | .fallback csr0 =>
    let (csr1, res) := csrStepOp c U n_max θ.bkt csr0 op
    (trySelfHeal c U n_max θ csr1, res)

/-- Execute a sequence of operations sequentially from pure state `st`. -/
@[expose] def whpRunFrom (c U n_max : ℕ) (θ : SeedWhp c U n_max) :
    WhpDictState → List (Dynamic.Op U) → WhpDictState
  | st, [] => st
  | st, op :: ops => whpRunFrom c U n_max θ (whpStepPure c U n_max θ st op).1 ops

/-- Pure state reached from `whpInitPure c n_max` after running `ops : List (Dynamic.Op U)`. -/
@[expose] def whpRunPure (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (ops : List (Dynamic.Op U)) : WhpDictState :=
  whpRunFrom c U n_max θ (whpInitPure c n_max) ops

theorem whpRunFrom_append (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (st : WhpDictState) (l₁ l₂ : List (Dynamic.Op U)) :
    whpRunFrom c U n_max θ st (l₁ ++ l₂) =
      whpRunFrom c U n_max θ (whpRunFrom c U n_max θ st l₁) l₂ := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons o rest ih => exact ih (whpStepPure c U n_max θ st o).1

/-! ## Section 5: Mode transitions (`fastToCsr_spec`, `csrToFast_spec`, `trySelfHeal_spec`) -/

/-- Recurrence, summation, and monotonicity properties of the bucket-start prefix sums
`buildFbStart`. -/
theorem buildFbStart_spec (M : ℕ) (cnt : ℕ → ℕ) :
    let fb := buildFbStart M cnt
    fb 0 = 0 ∧ (∀ b < M, fb (b + 1) = fb b + cnt b) ∧ (∀ k ≤ M, fb k = ∑ b ∈ range k, cnt b) ∧
    (∀ x y, x ≤ y → y ≤ M → fb x ≤ fb y) := by
  have hadj : ∀ b < M, buildFbStart M cnt (b + 1) = buildFbStart M cnt b + cnt b :=
    fun b hb => by simp [buildFbStart, hb]
  refine ⟨rfl, hadj, fun k hk => ?_, fbStart_mono_of_adj fun b hb => by
    rw [hadj b hb]; exact Nat.le_add_right _ _⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk), hadj k hk]

/-- Recurrence, summation, and monotonicity properties of `buildBackPrefix`: it is `buildFbStart`
of the per-bucket backyard excesses. -/
theorem backPrefix_spec (M cf : ℕ) (fbStart : ℕ → ℕ) :
    let bp := buildBackPrefix M cf fbStart
    bp 0 = 0 ∧
    (∀ b < M, bp (b + 1) = bp b + ((fbStart (b + 1) - fbStart b) - cf)) ∧
    (∀ k ≤ M, bp k = ∑ b ∈ range k, ((fbStart (b + 1) - fbStart b) - cf)) ∧
    (∀ x y, x ≤ y → y ≤ M → bp x ≤ bp y) := by
  have heq : ∀ k, buildBackPrefix M cf fbStart k =
      buildFbStart M (fun b => (fbStart (b + 1) - fbStart b) - cf) k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [buildBackPrefix, buildFbStart, ih]
  simp only [heq]
  exact buildFbStart_spec M _

/-- Mixed-radix bound: a digit `l < c` after `b < M` full blocks stays below `M * c`. -/
private theorem mul_add_lt_mul_of_lt {b l c M : ℕ} (hb : b < M) (hl : l < c) :
    b * c + l < M * c :=
  mul_comm c b ▸ Nat.mul_add_lt_mul_of_lt_of_lt hb hl

/-- Mixed-radix decoding: `(b * c + l) / c = b` and `(b * c + l) % c = l` for a digit `l < c`. -/
private theorem mul_add_divmod {b l c : ℕ} (hl : l < c) :
    (b * c + l) / c = b ∧ (b * c + l) % c = l :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by ring, hl⟩

private theorem fb_offset_inj {M : ℕ} {fb cnt : ℕ → ℕ}
    (hadj : ∀ b < M, fb (b + 1) = fb b + cnt b)
    {b₁ l₁ b₂ l₂ : ℕ} (hb₁ : b₁ < M) (hl₁ : l₁ < cnt b₁)
    (hb₂ : b₂ < M) (hl₂ : l₂ < cnt b₂)
    (heq : fb b₁ + l₁ = fb b₂ + l₂) :
    b₁ = b₂ ∧ l₁ = l₂ := by
  have hmono : ∀ x y, x ≤ y → y ≤ M → fb x ≤ fb y :=
    fbStart_mono_of_adj fun b hb => by rw [hadj b hb]; exact Nat.le_add_right _ _
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have h1 : fb (b₁ + 1) ≤ fb b₂ := hmono (b₁ + 1) b₂ (by omega) (by omega)
    rw [hadj b₁ hb₁] at h1
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 : fb (b₂ + 1) ≤ fb b₁ := hmono (b₂ + 1) b₁ (by omega) (by omega)
    rw [hadj b₂ hb₂] at h1
    omega

/-- `physSlot` is injective on live coordinates as soon as `backPtr` is injective on live
backyard coordinates: front slots `b * cf + loc` are mixed-radix digits below `M * cf`, and
backyard slots sit above them. -/
private theorem FastState.physSlot_inj {n_max : ℕ} {fs : FastState}
    (hbp : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
      ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
        fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂)
    {b₁ l₁ b₂ l₂ : ℕ} (hb₁ : b₁ < numBucketsWhp n_max) (hl₁ : l₁ < fs.bktCount b₁)
    (hb₂ : b₂ < numBucketsWhp n_max) (hl₂ : l₂ < fs.bktCount b₂)
    (heq : fs.physSlot n_max b₁ l₁ = fs.physSlot n_max b₂ l₂) : b₁ = b₂ ∧ l₁ = l₂ := by
  dsimp only [FastState.physSlot] at heq
  by_cases h1 : l₁ < capFrontWhp n_max <;> by_cases h2 : l₂ < capFrontWhp n_max <;>
    simp only [h1, h2, ↓reduceIte] at heq
  · exact Nat.mul_add_inj_right h1 h2 heq
  · have hlt := mul_add_lt_mul_of_lt hb₁ h1
    omega
  · have hlt := mul_add_lt_mul_of_lt hb₂ h2
    omega
  · obtain ⟨rfl, _⟩ := hbp b₁ hb₁ (l₁ - capFrontWhp n_max) (by omega) b₂ hb₂
      (l₂ - capFrontWhp n_max) (by omega) (by omega)
    exact ⟨rfl, by omega⟩

/-- Physical slot `< n_max` and injectivity for any `ValidFastState`. -/
theorem ValidFastState.physSlot_lt_and_inj {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) :
    (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.physSlot n_max b loc < n_max) ∧
    (∀ b₁ < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b₁,
     ∀ b₂ < numBucketsWhp n_max, ∀ l₂ < fs.bktCount b₂,
      fs.physSlot n_max b₁ l₁ = fs.physSlot n_max b₂ l₂ → b₁ = b₂ ∧ l₁ = l₂) := by
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  have hM_cf : M * cf ≤ n_max :=
    (Nat.mul_le_mul_left M (Nat.sub_le _ _)).trans (Nat.mul_div_le n_max M)
  refine ⟨fun b hb loc hloc => ?_, fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ =>
    FastState.physSlot_inj hv.backPtr_inj hb₁ hl₁ hb₂ hl₂⟩
  change (if loc < cf then b * cf + loc else M * cf + fs.backPtr b (loc - cf)) < n_max
  by_cases hlt : loc < cf
  · rw [ite_eq_left hlt]
    exact (mul_add_lt_mul_of_lt hb hlt).trans_le hM_cf
  · rw [ite_eq_right hlt]
    have hbp := (hv.backPtr_valid b hb (loc - cf) (by omega)).1
    unfold poolSizeWhp at hbp
    dsimp only [M, cf] at hM_cf hbp ⊢
    omega

/-- Dictionary-map equivalence between a CSR bucket range `[fb b, fb (b + 1))` and a `FastState`
bucket `[0, fs.bktCount b)` carrying matching `(quotient, value)` pairs. -/
private theorem csr_fast_dict_map_iff {c U n_max : ℕ} {θ₁ : BktSeed c U n_max}
    {dict : State U} {fb qArr vArr : ℕ → ℕ} {fs : FastState}
    (hcnt : ∀ b < numBucketsWhp n_max, fs.bktCount b = fb (b + 1) - fb b)
    (hadj : ∀ b < numBucketsWhp n_max, fb b ≤ fb (b + 1))
    (hqv : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.quotArr (fs.physSlot n_max b loc) = qArr (fb b + loc) ∧
      fs.valArr (fs.physSlot n_max b loc) = vArr (fb b + loc)) (u : Fin U) :
    (let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
     let q := keyQuotient (bWhp n_max) u.val
     (dict u = none ↔ ∀ i, fb b ≤ i → i < fb (b + 1) → qArr i ≠ q) ∧
     (∀ v, dict u = some v ↔
       ∃ i, fb b ≤ i ∧ i < fb (b + 1) ∧ qArr i = q ∧ vArr i = v)) ↔
    (let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
     let q := keyQuotient (bWhp n_max) u.val
     (dict u = none ↔ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) ≠ q) ∧
     (∀ v, dict u = some v ↔
       ∃ loc < fs.bktCount b,
         fs.quotArr (fs.physSlot n_max b loc) = q ∧
         fs.valArr (fs.physSlot n_max b loc) = v)) := by
  dsimp only
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) _ u.val
  have hbc := hcnt b hb
  have hba := hadj b hb
  have hnone : (∀ i, fb b ≤ i → i < fb (b + 1) → qArr i ≠ keyQuotient (bWhp n_max) u.val) ↔
      (∀ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) ≠ keyQuotient (bWhp n_max) u.val) :=
    ⟨fun h loc hl => (hqv b hb loc hl).1.symm ▸ h (fb b + loc) (by omega) (by omega),
     fun h i hlo hhi => by
       have := h (i - fb b) (by omega)
       rwa [(hqv b hb (i - fb b) (by omega)).1, Nat.add_sub_of_le hlo] at this⟩
  have hsome (v : ℕ) : (∃ i, fb b ≤ i ∧ i < fb (b + 1) ∧
        qArr i = keyQuotient (bWhp n_max) u.val ∧ vArr i = v) ↔
      (∃ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) = keyQuotient (bWhp n_max) u.val ∧
        fs.valArr (fs.physSlot n_max b loc) = v) :=
    ⟨fun ⟨i, hlo, hhi, hqe, hve⟩ => ⟨i - fb b, by omega,
      by rw [(hqv b hb _ (by omega)).1, Nat.add_sub_of_le hlo, hqe],
      by rw [(hqv b hb _ (by omega)).2, Nat.add_sub_of_le hlo, hve]⟩,
     fun ⟨loc, hl, hqe, hve⟩ => ⟨fb b + loc, by omega, by omega,
      (hqv b hb loc hl).1.symm.trans hqe, (hqv b hb loc hl).2.symm.trans hve⟩⟩
  simp only [hnone, hsome]

/-- `fastToCsr` converts any `ValidFastState` into a `ValidCsrState` preserving global `(q, v)`
bounds. -/
theorem ValidFastState.fastToCsr_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) :
    let csr := fastToCsr n_max fs
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) := by
  obtain ⟨hfb0, hfb_adj, hfb_sum, -⟩ := buildFbStart_spec (numBucketsWhp n_max) fs.bktCount
  set fb := buildFbStart (numBucketsWhp n_max) fs.bktCount with hfb_def
  obtain ⟨hp_lt, hp_inj⟩ := hv.physSlot_lt_and_inj
  have hsum_le : fb (numBucketsWhp n_max) ≤ n_max := by
    rw [hfb_sum _ le_rfl]
    let S := (range (numBucketsWhp n_max)).sigma fun b => range (fs.bktCount b)
    have hcard_S : #S = ∑ b ∈ range (numBucketsWhp n_max), fs.bktCount b := by
      simp [S, Finset.card_sigma]
    let fSlot : (b : ℕ) × ℕ → ℕ := fun x => fs.physSlot n_max x.1 x.2
    have hinj_S : Set.InjOn fSlot S := by
      rintro ⟨bx, lx⟩ hx ⟨by_, ly⟩ hy heq
      rw [mem_coe, mem_sigma, mem_range, mem_range] at hx hy
      obtain ⟨rfl, rfl⟩ := hp_inj bx hx.1 lx hx.2 by_ hy.1 ly hy.2 heq
      rfl
    have hsub : S.image fSlot ⊆ range n_max :=
      image_subset_iff.mpr fun x hx =>
        let ⟨hb, hl⟩ := mem_sigma.mp hx
        mem_range.mpr (hp_lt x.1 (mem_range.mp hb) x.2 (mem_range.mp hl))
    calc ∑ b ∈ range (numBucketsWhp n_max), fs.bktCount b = #S := hcard_S.symm
      _ = #(S.image fSlot) := (card_image_of_injOn hinj_S).symm
      _ ≤ #(range n_max) := card_le_card hsub
      _ = n_max := card_range n_max
  -- The physical slot of a live coordinate `(b, loc)` is active and targets `fb b + loc`.
  have hact_fwd : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fastToCsrAct n_max fs (fs.physSlot n_max b loc) = true ∧
      fastToCsrDest n_max fs (fs.physSlot n_max b loc) = fb b + loc := by
    intro b hb loc hloc
    dsimp only [FastState.physSlot, fastToCsrAct, fastToCsrDest]
    rw [← hfb_def]
    by_cases hlt : loc < capFrontWhp n_max
    · have hcf_pos : 0 < capFrontWhp n_max := by omega
      obtain ⟨hdiv, hmod⟩ := mul_add_divmod (b := b) hlt
      simp [hlt, mul_add_lt_mul_of_lt hb hlt, hcf_pos, hdiv, hmod, hb, hloc]
    · have hk : loc - capFrontWhp n_max < fs.bktCount b - capFrontWhp n_max := by omega
      obtain ⟨hbp_lt, hown⟩ := hv.backPtr_valid b hb _ hk
      have hk_cb : loc - capFrontWhp n_max < capBackWhp n_max := by
        have := hv.bktCount_le b hb
        unfold totalLocalCoordsWhp at this
        omega
      obtain ⟨hdiv, hmod⟩ := mul_add_divmod (b := b) hk_cb
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left, hbp_lt, hown, hdiv, hmod, hb, true_and,
        and_true, Nat.not_lt.mpr (Nat.le_add_right _ _), show 0 < capBackWhp n_max by omega,
        decide_eq_true_eq]
      omega
  -- Conversely, every active slot is the physical slot of a live coordinate.
  have hact_bwd : ∀ p, fastToCsrAct n_max fs p = true →
      ∃ b < numBucketsWhp n_max, ∃ loc < fs.bktCount b, p = fs.physSlot n_max b loc := by
    intro p hact
    dsimp only [fastToCsrAct] at hact
    split_ifs at hact with hp_ft hcf_pos hcond
    · rw [decide_eq_true_eq] at hact
      refine ⟨_, hact.1, _, hact.2, ?_⟩
      rw [FastState.physSlot, ite_eq_left (Nat.mod_lt p hcf_pos), mul_comm]
      exact (Nat.div_add_mod p _).symm
    · rw [decide_eq_true_eq] at hact
      refine ⟨_, hact.1, _, hact.2.1, ?_⟩
      rw [FastState.physSlot, ite_eq_right (by omega), Nat.add_sub_cancel_left, hact.2.2]
      omega
  have hdest_inj : ∀ s₁ < n_max, ∀ s₂ < n_max, fastToCsrAct n_max fs s₁ = true →
      fastToCsrAct n_max fs s₂ = true →
      fastToCsrDest n_max fs s₁ = fastToCsrDest n_max fs s₂ → s₁ = s₂ := by
    intro s₁ _ s₂ _ ha₁ ha₂ hd_eq
    obtain ⟨b₁, hb₁, l₁, hl₁, rfl⟩ := hact_bwd s₁ ha₁
    obtain ⟨b₂, hb₂, l₂, hl₂, rfl⟩ := hact_bwd s₂ ha₂
    rw [(hact_fwd b₁ hb₁ l₁ hl₁).2, (hact_fwd b₂ hb₂ l₂ hl₂).2] at hd_eq
    obtain ⟨rfl, rfl⟩ := fb_offset_inj hfb_adj hb₁ hl₁ hb₂ hl₂ hd_eq
    rfl
  obtain ⟨hplaced, hqv'⟩ := permuteByTarget_spec hdest_inj hv.qv_global
  dsimp only [fastToCsr]
  rw [← hfb_def]
  set q' := (permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs) fs.quotArr
    fs.valArr).1
  set v' := (permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs) fs.quotArr
    fs.valArr).2
  have hqv_eq : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      q' (fb b + loc) = fs.quotArr (fs.physSlot n_max b loc) ∧
      v' (fb b + loc) = fs.valArr (fs.physSlot n_max b loc) := fun b hb loc hloc => by
    obtain ⟨ha, hd⟩ := hact_fwd b hb loc hloc
    exact hd ▸ hplaced (fs.physSlot n_max b loc) (hp_lt b hb loc hloc) ha
  dsimp only [ValidCsrState]
  refine ⟨⟨hfb0, fun b hb => by rw [hfb_adj b hb]; exact Nat.le_add_right _ _, hsum_le,
    ?_, ?_, ?_⟩, hqv'⟩
  · intro b hb i hlo hhi
    rw [hfb_adj b hb] at hhi
    obtain ⟨hq_e, hv_e⟩ := hqv_eq b hb (i - fb b) (by omega)
    obtain ⟨hu, hfb_u, hkq_u, hv_lt⟩ := hv.active_item b hb (i - fb b) (by omega)
    dsimp only [FastState.keyValAt] at hu hfb_u hkq_u
    rw [← Nat.add_sub_of_le hlo, hq_e, hv_e]
    exact ⟨hu, hfb_u, hkq_u, (hv.qv_global _).1, hv_lt⟩
  · intro b hb i j hloi hhii hloj hhij hq_eq
    rw [hfb_adj b hb] at hhii hhij
    rw [← Nat.add_sub_of_le hloi, ← Nat.add_sub_of_le hloj,
      (hqv_eq b hb _ (by omega)).1, (hqv_eq b hb _ (by omega)).1] at hq_eq
    have := hv.quot_inj b hb _ (by omega) _ (by omega) hq_eq
    omega
  · intro u
    exact (csr_fast_dict_map_iff (fun b hb => by rw [hfb_adj b hb, Nat.add_sub_cancel_left])
      (fun b hb => by rw [hfb_adj b hb]; exact Nat.le_add_right _ _)
      (fun b hb loc hl => ⟨(hqv_eq b hb loc hl).1.symm, (hqv_eq b hb loc hl).2.symm⟩) u).mpr
      (hv.dict_map u)

private theorem buildBucketSlice_spec {c U n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) (quotArr : ℕ → ℕ) (backPtr : ℕ → ℕ → ℕ) (b salt X : ℕ)
    (hX : X ≤ 3 * (slabScale n_max) ^ 12) :
    let fpFn : ℕ → ℕ := fun loc =>
      let cf := capFrontWhp n_max
      let p := if loc < cf then b * cf + loc else numBucketsWhp n_max * cf + backPtr b (loc - cf)
      let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b (quotArr p)
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    (∀ l₁ < X, ∀ l₂ < X, fpFn l₁ = fpFn l₂ → l₁ = l₂) →
    ∀ k ≤ X,
      ∃ m,
        ValidWhpSlice n_max k (buildBucketSlice c U n_max θ quotArr backPtr b salt k) m ∧
        SliceMapRel fpFn (fun _ => True) k m := by
  intro fpFn hinj k hk
  induction k with
  | zero =>
    exact ⟨fun _ => none, validWhpSlice_zero _ 0 _,
      SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨m, hvm, hrel⟩ := ih (Nat.le_of_succ_le hk)
    have hk_ins : k ≤ 8 * (slabScale n_max) ^ 12 := by omega
    have hfp_lt : fpFn k < 2 ^ fpBitsWhp n_max := fpOfSaltOpt_lt c U n_max salt _ θ.fp
    have hk_val : k < 2 ^ valLaneBitsWhp n_max := by
      rw [two_pow_valLaneBitsWhp]; omega
    have hins := hvm.insert_spec hth hk_ins hfp_lt hk_val
    refine ⟨Function.update m (fpFn k) (some k), hins.2, ⟨fun fp => ?_, fun fp loc => ?_⟩⟩
    · by_cases hfp : fp = fpFn k
      · simp only [hfp, Function.update_self, reduceCtorEq, false_iff, not_forall, not_not]
        exact ⟨k, Nat.lt_succ_self k, trivial, rfl⟩
      · rw [Function.update_of_ne hfp, hrel.1 fp]
        exact ⟨fun hall loc hlt _ => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
            (fun h => hall loc h trivial) fun e => e ▸ Ne.symm hfp,
          fun hall loc hlt _ => hall loc (Nat.lt_succ_of_lt hlt) trivial⟩
    · by_cases hfp : fp = fpFn k
      · simp only [hfp, Function.update_self, Option.some.injEq]
        exact ⟨fun h => ⟨h ▸ Nat.lt_succ_self k, trivial, congrArg fpFn h.symm⟩,
          fun ⟨hlt, _, heq⟩ => (hinj loc (hlt.trans_le hk) k (Nat.lt_of_succ_le hk) heq).symm⟩
      · rw [Function.update_of_ne hfp, hrel.2 fp loc]
        exact ⟨fun ⟨hlt, _, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, trivial, heq⟩,
          fun ⟨hlt, _, heq⟩ => ⟨(Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right
            fun e => hfp (heq.symm.trans (congrArg fpFn e)), trivial, heq⟩⟩

/-- Under `GoodSeedOnState`, every bucket's backyard overflow fits within `capBackWhp n_max`, total
bucket load fits within `totalLocalCoordsWhp n_max`, and total backyard occupancy fits within
`poolSizeWhp n_max`. -/
theorem csrToFast_bounds_of_good {c U V n_max : ℕ}
    (hth : whpThreshold c ≤ n_max)
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hgood : GoodSeedOnState c U n_max θ dict) :
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let bp := buildBackPrefix M cf csr.fbStart
    (∀ b < M,
      (csr.fbStart (b + 1) - csr.fbStart b) - cf < cb ∧
      csr.fbStart (b + 1) - csr.fbStart b ≤ totalLocalCoordsWhp n_max) ∧
    bp M ≤ poolSizeWhp n_max := by
  obtain ⟨hcard_b, hcard_dom⟩ := hcsr.bucket_and_dom_card
  obtain ⟨_, _, hfbM_le, _, _, _⟩ := hcsr
  obtain ⟨_, _, hbp_sum, _⟩ := backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max)
    csr.fbStart
  let X_fin : Fin (numBucketsWhp n_max) → ℕ :=
    fun b => csr.fbStart (b.val + 1) - csr.fbStart b.val
  have hsum_X : ∑ b : Fin (numBucketsWhp n_max), X_fin b = csr.fbStart (numBucketsWhp n_max) := by
    rw [← hcard_dom, card_eq_sum_card_fiberwise (t := univ)
      (f := fun u => (⟨_, feistelBucket_lt (bWhp n_max) (bktHash c U n_max θ.bkt) u.val⟩ :
        Fin (numBucketsWhp n_max))) fun _ _ => mem_univ _]
    exact Fintype.sum_congr _ _ fun b => by simp [X_fin, ← hcard_b b, Fin.ext_iff]
  obtain ⟨hback_lt_cb, _, hpool_le⟩ := sum_sub_capFront_le_poolSize hth X_fin
    (hsum_X.trans_le hfbM_le)
    (fun b => by simpa only [hcard_b b, hcard_dom, ← hsum_X] using (hgood.2.1 b).1)
    (fun b => by simpa only [hcard_b b, hcard_dom, ← hsum_X] using (hgood.2.1 b).2)
  refine ⟨fun b hb => ?_, ?_⟩
  · have hcb := hback_lt_cb ⟨b, hb⟩
    dsimp only [X_fin] at hcb
    exact ⟨hcb, by unfold totalLocalCoordsWhp; omega⟩
  · rwa [hbp_sum _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun b => (csr.fbStart (b + 1) -
      csr.fbStart b) - capFrontWhp n_max)]

/-! ### Field equations of `csrToFast` -/

section CsrToFastFields

variable {c U n_max : ℕ} {θ : SeedWhp c U n_max} {csr : CsrState} {salts : ℕ → ℕ} {b : ℕ}

private theorem csrToFast_locState {loc : ℕ} (hb : b < numBucketsWhp n_max)
    (hloc : loc < (csrToFast c U n_max θ csr salts).bktCount b) :
    (csrToFast c U n_max θ csr salts).locState b loc = 1 :=
  ite_eq_left ⟨hb, hloc⟩

private theorem csrToFast_bktSalt (hb : b < numBucketsWhp n_max) :
    (csrToFast c U n_max θ csr salts).bktSalt b = salts b :=
  ite_eq_left hb

private theorem csrToFast_backPtr {k : ℕ} (hb : b < numBucketsWhp n_max)
    (hk : k < (csrToFast c U n_max θ csr salts).bktCount b - capFrontWhp n_max) :
    (csrToFast c U n_max θ csr salts).backPtr b k =
      buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart b + k :=
  ite_eq_left ⟨hb, hk⟩

private theorem csrToFast_poolFreeStack {j : ℕ}
    (hj : j < (csrToFast c U n_max θ csr salts).poolFreeTop) :
    (csrToFast c U n_max θ csr salts).poolFreeStack j =
      buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
        (numBucketsWhp n_max) + j :=
  ite_eq_left hj

private theorem csrToFast_liveSlice (hb : b < numBucketsWhp n_max) :
    let fs := csrToFast c U n_max θ csr salts
    fs.slices (fs.liveSliceIdx b) =
      buildBucketSlice c U n_max θ fs.quotArr fs.backPtr b (salts b) (fs.bktCount b) := by
  simp [csrToFast, FastState.liveSliceIdx, hb]

private theorem csrToFast_poolOwner {poolIdx : ℕ}
    (hlt : poolIdx < buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
      (numBucketsWhp n_max)) :
    let bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
    let b' := csrBucketOfIdx bp poolIdx (numBucketsWhp n_max)
    (csrToFast c U n_max θ csr salts).poolOwner poolIdx =
      b' * capBackWhp n_max + (poolIdx - bp b') :=
  ite_eq_left hlt

end CsrToFastFields

/-- `trySelfHeal` preserves `ValidWhpState` and, whenever `GoodSeedOnState c U n_max θ dict` holds,
produces a clean `.fast` state (`Buf[0] = emptyBufTrie`, `Buf[1] = emptyBufTrie`, `epochClock = 0`,
`rebStage = 5`). -/
theorem trySelfHeal_spec {c U V n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) :
    let st' := trySelfHeal c U n_max θ csr
    ValidWhpState c U V n_max θ st' dict ∧
    (GoodSeedOnState c U n_max θ dict →
      ∃ fs', st' = .fast fs' ∧
        fs'.buf 0 = emptyBufTrie ∧
        fs'.buf 1 = emptyBufTrie ∧
        fs'.curEp = 0 ∧
        fs'.epochClock = 0 ∧
        fs'.rebStage = 5) := by
  have hchk := checkGoodSeedOnState_spec hcsr
  dsimp only [trySelfHeal]
  rcases hres : checkGoodSeedOnState c U n_max θ csr with ⟨ok, salts⟩
  rw [hres] at hchk
  cases ok
  · exact ⟨⟨hth, hcsr, hqv⟩, fun hgood => absurd (hchk.1.mpr hgood) (by decide)⟩
  refine ⟨?_, fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hsalts := hchk.2 rfl
  obtain ⟨hbnd, htotalBack_le⟩ := csrToFast_bounds_of_good hth hcsr (hchk.1.mp rfl)
  obtain ⟨hfb0, hadj, hfbM_le, hvalid_i, hinj_q, hmap⟩ := hcsr
  obtain ⟨hbp0, hbp_adj, hbp_sum, hbp_mono⟩ :=
    backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
  set bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart with hbp_def
  set fs := csrToFast c U n_max θ csr salts
  have hcnt : ∀ b < numBucketsWhp n_max, fs.bktCount b = csr.fbStart (b + 1) - csr.fbStart b :=
    fun _ hb => ite_eq_left hb
  have hbp_lt : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
      bp b + k < bp (b + 1) ∧ bp (b + 1) ≤ bp (numBucketsWhp n_max) :=
    fun b hb k hk => ⟨by rw [hbp_adj b hb, ← hcnt b hb]; omega, hbp_mono _ _ hb le_rfl⟩
  have hbp_inj : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
      ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
      fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂ := by
    intro b₁ hb₁ k₁ hk₁ b₂ hb₂ k₂ hk₂ heq
    rw [csrToFast_backPtr hb₁ hk₁, csrToFast_backPtr hb₂ hk₂] at heq
    exact fb_offset_inj hbp_adj hb₁ (hcnt _ hb₁ ▸ hk₁) hb₂ (hcnt _ hb₂ ▸ hk₂) heq
  let bktCnt : ℕ → ℕ := fun b =>
    if b < numBucketsWhp n_max then csr.fbStart (b + 1) - csr.fbStart b else 0
  let backPtr : ℕ → ℕ → ℕ := fun b k =>
    if b < numBucketsWhp n_max ∧ k < bktCnt b - capFrontWhp n_max then bp b + k else 0
  let B (i : ℕ) := csrBucketOfIdx csr.fbStart i (numBucketsWhp n_max)
  let dest (i : ℕ) :=
    let loc := i - csr.fbStart (B i)
    if loc < capFrontWhp n_max then B i * capFrontWhp n_max + loc
    else numBucketsWhp n_max * capFrontWhp n_max + backPtr (B i) (loc - capFrontWhp n_max)
  have hdest_eq (i : ℕ) : dest i = fs.physSlot n_max (B i) (i - csr.fbStart (B i)) := rfl
  have hdest_inj : ∀ i₁ < n_max, ∀ i₂ < n_max,
      decide (i₁ < csr.fbStart (numBucketsWhp n_max)) = true →
      decide (i₂ < csr.fbStart (numBucketsWhp n_max)) = true →
      dest i₁ = dest i₂ → i₁ = i₂ := by
    intro i₁ _ i₂ _ ha₁ ha₂ hd_eq
    obtain ⟨hb₁, hlo₁, hhi₁⟩ := csrBucketOfIdx_spec hfb0 hadj _ le_rfl i₁ (of_decide_eq_true ha₁)
    obtain ⟨hb₂, hlo₂, hhi₂⟩ := csrBucketOfIdx_spec hfb0 hadj _ le_rfl i₂ (of_decide_eq_true ha₂)
    obtain ⟨hB, hl⟩ := FastState.physSlot_inj hbp_inj hb₁
      (by dsimp only [B]; rw [hcnt _ hb₁]; omega) hb₂
      (by dsimp only [B]; rw [hcnt _ hb₂]; omega) hd_eq
    dsimp only [B] at hl hB
    rw [hB] at hl hlo₁
    omega
  obtain ⟨hplaced, hqv'⟩ := permuteByTarget_spec hdest_inj hqv
  have hqv_at : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.quotArr (fs.physSlot n_max b loc) = csr.qArr (csr.fbStart b + loc) ∧
      fs.valArr (fs.physSlot n_max b loc) = csr.vArr (csr.fbStart b + loc) := by
    intro b hb loc hloc
    rw [hcnt b hb] at hloc
    have hi_hi : csr.fbStart b + loc < csr.fbStart (b + 1) := by omega
    have hi_N := hi_hi.trans_le (fbStart_mono_of_adj hadj _ (numBucketsWhp n_max) hb le_rfl)
    have hd : dest (csr.fbStart b + loc) = fs.physSlot n_max b loc := by
      rw [hdest_eq]
      simp only [B, csrBucketOfIdx_eq_of_in_range hfb0 hadj hb (by omega) hi_hi,
        Nat.add_sub_cancel_left]
    exact hd ▸ hplaced _ (hi_N.trans_le hfbM_le) (decide_eq_true hi_N)
  have hX3 : ∀ b < numBucketsWhp n_max, fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 := fun b hb =>
    (hcnt b hb ▸ (hbnd b hb).2).trans totalLocalCoordsWhp_le_three_mul
  have hfp_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
      fs.fpAt c U n_max θ (salts b) b l₁ = fs.fpAt c U n_max θ (salts b) b l₂ → l₁ = l₂ := by
    intro b hb
    obtain ⟨hs_b, hinj_b⟩ := hsalts ⟨b, hb⟩
    have hkey : ∀ l < fs.bktCount b, ∃ u ∈ (Dictionary.dom dict).filter
        (fun u => feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b),
        fs.fpAt c U n_max θ (salts b) b l = fpHash c U n_max θ.fp ⟨salts b, hs_b⟩ u ∧
        keyQuotient (bWhp n_max) u.val = csr.qArr (csr.fbStart b + l) := fun l hl => by
      have hp := hvalid_i b hb (csr.fbStart b + l) (by omega) (by rw [hcnt b hb] at hl; omega)
      let u : Fin U := ⟨feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b
        (csr.qArr (csr.fbStart b + l)), hp.1⟩
      have hkv : fs.keyValAt c U n_max θ.bkt b l = u.val := by
        rw [FastState.keyValAt, (hqv_at b hb l hl).1]
      refine ⟨u, mem_filter.mpr ⟨Dictionary.mem_dom_iff.mpr ⟨_, ((hmap u).2 _).mpr
        ⟨csr.fbStart b + l, by rw [hp.2.1]; omega,
         by rw [hp.2.1]; rw [hcnt b hb] at hl; omega, hp.2.2.1.symm, rfl⟩⟩, hp.2.1⟩,
        by simp only [FastState.fpAt, hs_b, hkv, u.isLt, ↓reduceDIte], hp.2.2.1⟩
    intro l₁ hl₁ l₂ hl₂ hfp_eq
    obtain ⟨u₁, hm₁, hf₁, hq₁⟩ := hkey l₁ hl₁
    obtain ⟨u₂, hm₂, hf₂, hq₂⟩ := hkey l₂ hl₂
    obtain rfl := hinj_b hm₁ hm₂ (hf₁.symm.trans (hfp_eq.trans hf₂))
    rw [hcnt b hb] at hl₁ hl₂
    have := hinj_q b hb _ _ (by omega) (by omega) (by omega) (by omega) (hq₁.symm.trans hq₂)
    omega
  have hinL : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true :=
    fun b hb loc hloc => by rw [csrToFast_locState hb hloc]; rfl
  refine
    { hth := hth
      curEp_or := Or.inl rfl
      epochClock_lt := Nat.pow_pos (slabScale_pos n_max)
      rebStage_le := le_rfl
      rebCollision_zero := rfl
      qv_global := hqv'
      bktCount_le := fun b hb => hcnt b hb ▸ (hbnd b hb).2
      bktCount_ge_zero := fun b hb => ite_eq_right (Nat.not_lt.mpr hb)
      locState_active := fun b hb loc hloc => by
        rw [csrToFast_locState hb hloc]
        exact ⟨le_rfl, by decide⟩
      locState_inactive := fun b loc hnot => ite_eq_right hnot
      active_item := fun b hb loc hloc => by
        obtain ⟨hq_e, hv_e⟩ := hqv_at b hb loc hloc
        have hp := hvalid_i b hb (csr.fbStart b + loc) (by omega) (by rw [hcnt b hb] at hloc; omega)
        dsimp only [FastState.keyValAt]
        rw [hq_e, hv_e]
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      quot_inj := fun b hb l₁ hl₁ l₂ hl₂ hqe => by
        rw [(hqv_at b hb l₁ hl₁).1, (hqv_at b hb l₂ hl₂).1] at hqe
        rw [hcnt b hb] at hl₁ hl₂
        have := hinj_q b hb _ _ (by omega) (by omega) (by omega) (by omega) hqe
        omega
      dict_map := fun u => (csr_fast_dict_map_iff hcnt hadj hqv_at u).mp (hmap u)
      poolFreeTop_le := Nat.sub_le _ _
      backPtr_valid := fun b hb k hk => by
        obtain ⟨hhi, hle⟩ := hbp_lt b hb k hk
        have hb_idx := csrBucketOfIdx_eq_of_in_range hbp0
          (fun x hx => hbp_mono _ _ (Nat.le_succ x) hx) hb (Nat.le_add_right _ _) hhi
        rw [csrToFast_backPtr hb hk, ← hbp_def, csrToFast_poolOwner (hhi.trans_le hle)]
        rw [hb_idx, Nat.add_sub_cancel_left]
        exact ⟨by omega, rfl⟩
      freeStack_lt := fun j hj => by
        rw [csrToFast_poolFreeStack hj, ← hbp_def]
        exact Nat.add_lt_of_lt_sub' hj
      backPtr_inj := hbp_inj
      freeStack_inj := fun j₁ hj₁ j₂ hj₂ heq => by
        rw [csrToFast_poolFreeStack hj₁, csrToFast_poolFreeStack hj₂] at heq
        exact Nat.add_left_cancel heq
      back_free_disj := fun b hb k hk j hj => by
        rw [csrToFast_backPtr hb hk, csrToFast_poolFreeStack hj, ← hbp_def]
        have := hbp_lt b hb k hk
        omega
      pool_conservation := by
        rw [Finset.sum_congr rfl fun b hb => by rw [hcnt b (mem_range.mp hb)],
          ← hbp_sum (numBucketsWhp n_max) le_rfl]
        exact Nat.sub_add_cancel htotalBack_le
      roles_valid := fun _ _ => ⟨Nat.zero_lt_succ 2, Nat.one_lt_succ_succ 1, Nat.zero_ne_one⟩
      bktSalt_lt := fun b hb => csrToFast_bktSalt hb ▸ (hsalts ⟨b, hb⟩).1
      live_fp_inj := fun b hb l₁ hl₁ l₂ hl₂ _ _ hfp_eq =>
        hfp_inj b hb l₁ hl₁ l₂ hl₂ (by rwa [csrToFast_bktSalt hb] at hfp_eq)
      live_valid := fun b hb => by
        obtain ⟨m, hvm, hrel⟩ := buildBucketSlice_spec hth θ fs.quotArr fs.backPtr b (salts b)
          (fs.bktCount b) (hX3 b hb) (hfp_inj b hb) (fs.bktCount b) le_rfl
        rw [csrToFast_liveSlice hb, csrToFast_bktSalt hb]
        exact ⟨m, hvm, ⟨fun fp => (hrel.1 fp).trans ⟨fun hall loc hloc _ => hall loc hloc trivial,
            fun hall loc hloc _ => hall loc hloc (hinL b hb loc hloc)⟩,
          fun fp loc => (hrel.2 fp loc).trans
            ⟨fun ⟨hloc, _, heq⟩ => ⟨hloc, hinL b hb loc hloc, heq⟩,
             fun ⟨hloc, _, heq⟩ => ⟨hloc, trivial, heq⟩⟩⟩⟩
      overmars_valid := fun b hb => Or.inl ⟨rfl,
        (hX3 b hb).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide)
          (Nat.pow_pos (slabScale_pos n_max)))⟩
      rKey_buf_inj := fun b₁ hb₁ l₁ hl₁ _ _ _ _ h2 _ => by
        rw [csrToFast_locState hb₁ hl₁] at h2
        exact absurd h2 (by decide)
      bufCur_valid := ⟨Nat.zero_le _, Nat.le_add_right 1 _,
        fun _ => none, validBufTrie_empty _ _,
        BufMapRel.empty_of_not _ _ _ _ _ fun b hb loc hloc => by
          rw [csrToFast_locState hb hloc]
          exact show 1 ≠ 2 + 0 by decide⟩
      bufOld_valid := ⟨fun b hb loc hloc => by
          rw [csrToFast_locState hb hloc]
          exact show 1 ≠ 2 + 1 by decide,
        validBufTrie_empty _ _, rfl, rfl⟩
      stage_valid := trivial }

/-- Convert dependent `op.Result` into homogeneous `Option ℕ` (`some`/`none` for `.query`, `none`
for updates). -/
@[expose] def opResultOpt {U : ℕ} : (op : Dynamic.Op U) → op.Result → Option ℕ
  | .query _, r => r
  | .delete _, _ => none
  | .insert _ _, _ => none

/-- `csrStepOp` preserves `ValidCsrState` and global `(q, v)` bounds while refining
`Dynamic.step`. -/
theorem csrStepOp_spec {c U V n_max : ℕ} (hnU : n_max ≤ U) (θ₁ : BktSeed c U n_max)
    {csr : CsrState} {dict : State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ₁) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    {op : Dynamic.Op U} (hvalid : Dynamic.valid V n_max dict op) :
    let (csr', res) := csrStepOp c U n_max θ₁ csr op
    ValidCsrState U V n_max (bktHash c U n_max θ₁) csr' (Dynamic.step dict op).1 ∧
    res = opResultOpt op (Dynamic.step dict op).2 ∧
    (∀ p, csr'.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr'.vArr p < max V 1) := by
  cases op with
  | query u =>
    exact ⟨hcsr, csrQuery_spec hcsr u, hqv⟩
  | delete u =>
    refine ⟨csrDelete_spec hcsr u, rfl, fun p => ?_⟩
    dsimp only [csrStepOp, csrDelete]
    split_ifs with hfnz
    · dsimp only
      rw [(csrShiftDown_apply _ _ _ _ p).1, (csrShiftDown_apply _ _ _ _ p).2]
      split_ifs <;> exact hqv _
    · exact hqv p
  | insert u v =>
    refine ⟨csrInsert_spec hnU hcsr hvalid, rfl, fun p => ?_⟩
    dsimp only [csrStepOp, csrInsert]
    set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
    split_ifs with hfnz
    · dsimp only
      by_cases hp : p = csrScanRange csr.qArr (csr.fbStart b) (keyQuotient (bWhp n_max) u.val)
          (csr.fbStart (b + 1) - csr.fbStart b) - 1
      · subst hp; simp [(hqv _).1, hvalid.2.trans_le (le_max_left V 1)]
      · simp [hp, (hqv p).1, (hqv p).2]
    · dsimp only
      set hi := csr.fbStart (feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val + 1)
      by_cases hp : p = hi
      · subst hp
        simp only [Function.update_self]
        refine ⟨?_, hvalid.2.trans_le (le_max_left V 1)⟩
        unfold keyQuotient
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, quotBitsWhp_add_bWhp hnU]
        exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
      · simp only [Function.update_of_ne hp]
        have hmono := fbStart_mono_of_adj hcsr.2.1
        have hhi_le : hi ≤ csr.fbStart (numBucketsWhp n_max) :=
          hmono _ _ (Nat.succ_le_of_lt (feistelBucket_lt _ _ _)) le_rfl
        have hcnt_le : csr.fbStart (numBucketsWhp n_max) - hi ≤
            csr.fbStart (numBucketsWhp n_max) := Nat.sub_le _ _
        rw [(csrShiftUp_apply _ _ hcnt_le _ _ p).1, (csrShiftUp_apply _ _ hcnt_le _ _ p).2]
        split_ifs <;> exact hqv _


end Cslib.DataStructure.Dictionary.SuccinctWhp
