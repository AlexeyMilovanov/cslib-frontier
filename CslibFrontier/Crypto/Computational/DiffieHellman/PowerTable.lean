/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded Generator Power Tables and Capped Group-Addition Folds

Shared word-level `PrimeOrderGroupFamily` primitives for encoded generator power tables
`[g, x • g, …, x ^ m • g]` (`powerTable` and its polynomial-time computable counterpart
`powerTableWord`) and element-length-capped group-addition folds (`cappedAddFold`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.powerTable`: symbolic encoded generator power table
  `[g, x • g, …, x ^ m • g]` of length `m + 1`.
* `Cslib.Crypto.PrimeOrderGroupFamily.powerTableWord`: computable word-level generator power table
  built with modular exponentiation (`powMod`) and `F.smul`.
* `Cslib.Crypto.PrimeOrderGroupFamily.cappedAddFold`: fold `F.add` over a list of encoded summands
  starting from an initial accumulator word, clamping intermediate words above `cap` to `[]`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.powerTableWord_eq_powerTable`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_powerTableWord`: entrywise equivalence
  of `powerTableWord` with `powerTable` and uniform polynomial-time certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.cappedAddFold_eq_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.length_cappedAddFold_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_cappedAddFold`: algebraic correctness,
  output length clamp, and uniform polynomial-time certificate for `cappedAddFold`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

/-! ### Encoded generator power tables -/

/-- Encoded generator power table `[g, x • g, …, x ^ m • g]` of length `m + 1` in `F`. -/
@[expose] noncomputable def powerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) : List (List Bool) :=
  (List.range (m + 1)).map fun i => F.encode d (x ^ i • F.generator d)

/-- `F.powerTable d m x` has length `m + 1`. -/
@[simp] theorem length_powerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) : (F.powerTable d m x).length = m + 1 := by
  simp [powerTable]

/-- Indexing into `F.powerTable d m x` at `i < m + 1` yields
`F.encode d (x ^ i • F.generator d)`. -/
theorem getElem_powerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) {i : ℕ} (hi : i < (F.powerTable d m x).length) :
    (F.powerTable d m x)[i] = F.encode d (x ^ i • F.generator d) := by
  simp [powerTable]

/-- `getD` into `F.powerTable d m x` at `i ≤ m` yields `F.encode d (x ^ i • F.generator d)`. -/
theorem getD_powerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) {i : ℕ} (hi : i ≤ m) :
    (F.powerTable d m x).getD i [] = F.encode d (x ^ i • F.generator d) := by
  rw [List.getD_eq_getElem?_getD]
  simp [powerTable, Nat.lt_succ_of_le hi]

/-- Computable word-level generator power table `[g, α • g, …, α ^ m • g]` of length `m + 1` in
`F`, computed via `powMod` and `F.smul`. -/
def powerTableWord (F : PrimeOrderGroupFamily) (d : F.Desc) (m α : ℕ) : List (List Bool) :=
  (List.range (m + 1)).map fun k =>
    F.smul (d, powMod (F.order d) α k, F.encode d (F.generator d))

/-- `F.powerTableWord d m α` agrees entrywise with `F.powerTable d m (α : ZMod (F.order d))`. -/
theorem powerTableWord_eq_powerTable (F : PrimeOrderGroupFamily) (d : F.Desc) (m α : ℕ) :
    F.powerTableWord d m α = F.powerTable d m (α : ZMod (F.order d)) := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  unfold powerTableWord powerTable
  refine List.map_congr_left fun k _ => ?_
  rw [F.smul_encode, powMod_of_ne_zero hpos.ne', ZMod.natCast_mod, Nat.cast_pow]

/-- `F.powerTableWord d m α` has length `m + 1`. -/
@[simp] theorem length_powerTableWord (F : PrimeOrderGroupFamily) (d : F.Desc) (m α : ℕ) :
    (F.powerTableWord d m α).length = m + 1 := by
  rw [powerTableWord_eq_powerTable, length_powerTable]

/-- Indexing into `F.powerTableWord d m α` at `i < m + 1` yields
`F.encode d ((α : ZMod (F.order d)) ^ i • F.generator d)`. -/
theorem getElem_powerTableWord (F : PrimeOrderGroupFamily) (d : F.Desc) (m α : ℕ) {i : ℕ}
    (hi : i < (F.powerTableWord d m α).length) :
    (F.powerTableWord d m α)[i] = F.encode d ((α : ZMod (F.order d)) ^ i • F.generator d) := by
  simp only [powerTableWord_eq_powerTable] at hi ⊢
  exact F.getElem_powerTable d m (α : ZMod (F.order d)) hi

/-- `getD` into `F.powerTableWord d m α` at `k ≤ m` yields
`F.encode d ((α : ZMod (F.order d)) ^ k • F.generator d)`. -/
theorem getD_powerTableWord (F : PrimeOrderGroupFamily) (d : F.Desc) (m α : ℕ) {k : ℕ}
    (hk : k ≤ m) :
    (F.powerTableWord d m α).getD k [] =
      F.encode d ((α : ZMod (F.order d)) ^ k • F.generator d) := by
  rw [powerTableWord_eq_powerTable]
  exact F.getD_powerTable d m (α : ZMod (F.order d)) hk

/-- `F.powerTableWord` is computable in polynomial time on computed `(d, m, α)` with `m` in unary
and `α` in binary. -/
@[fun_prop]
theorem computableInPolyTime_powerTableWord (F : PrimeOrderGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {m α : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hα : ComputableInPolyTime α encIn encNat) :
    ComputableInPolyTime (fun a => F.powerTableWord (d a) (m a) (α a))
      encIn (encList encBits) := by
  have hr : ComputableInPolyTime (fun a => List.range (m a + 1)) encIn (encList encUnary) := by
    realize_ppt
  have hf : ComputableInPolyTime
      (fun q : γ × ℕ =>
        F.smul (d q.1, powMod (F.order (d q.1)) (α q.1) q.2,
          F.encode (d q.1) (F.generator (d q.1))))
      (encProd encIn encUnary) encBits := by
    have hexp : ComputableInPolyTime
        (fun q : γ × ℕ => powMod (F.order (d q.1)) (α q.1) q.2)
        (encProd encIn encUnary) encNat :=
      computableInPolyTime_powMod (by realize_ppt) (by realize_ppt)
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
    realize_ppt
  exact ComputableInPolyTime.mapWithInput hr hf

/-! ### Capped group-addition fold -/

/-- Fold group addition in `F` over encoded summands `summands` starting from `initWord`,
clamping any intermediate result longer than `cap` to `[]`. -/
@[expose] def cappedAddFold (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (initWord : List Bool) (summands : List (List Bool)) : List Bool :=
  summands.foldl
    (fun acc w =>
      let next := F.add (d, acc, w)
      if next.length ≤ cap then next else [])
    initWord

/-- Folding `F.cappedAddFold` over `[]` returns `initWord` unchanged (even when
`initWord.length > cap`). -/
@[simp] theorem cappedAddFold_nil (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (initWord : List Bool) :
    F.cappedAddFold cap d initWord [] = initWord := rfl

/-- One-step unfolding of `F.cappedAddFold` on a nonempty summand list. -/
theorem cappedAddFold_cons (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (initWord w : List Bool) (ws : List (List Bool)) :
    F.cappedAddFold cap d initWord (w :: ws) =
      F.cappedAddFold cap d
        (let next := F.add (d, initWord, w)
         if next.length ≤ cap then next else []) ws := rfl

/-- Folding `F.cappedAddFold` over encoded group elements under a valid encoding length cap
computes `F.encode d (init + xs.sum)`. -/
theorem cappedAddFold_eq_encode (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (init : F.Carrier d) (xs : List (F.Carrier d)) :
    F.cappedAddFold cap d (F.encode d init) (xs.map (F.encode d)) =
      F.encode d (init + xs.sum) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, cappedAddFold_cons, F.add_encode]
    simp only [hcap, ↓reduceIte, List.sum_cons]
    simpa only [add_assoc] using ih (init + x)

private lemma length_cappedAddStep_le (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (bound : ℕ) (hcap : cap ≤ bound) (acc w : List Bool) :
    (let next := F.add (d, acc, w)
     if next.length ≤ cap then next else []).length ≤ bound := by
  dsimp only
  split_ifs with h
  · exact h.trans hcap
  · simp

/-- Output word length of `F.cappedAddFold cap d initWord summands` is clamped to at most
`max initWord.length cap`. -/
theorem length_cappedAddFold_le (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (initWord : List Bool) (summands : List (List Bool)) :
    (F.cappedAddFold cap d initWord summands).length ≤ max initWord.length cap := by
  unfold cappedAddFold
  exact summands.foldlRecOn (motive := fun acc => acc.length ≤ max initWord.length cap)
    _ (le_max_left _ _) fun acc _ w _ =>
      length_cappedAddStep_le F cap d (max initWord.length cap) (le_max_right _ _) acc w

/-- Clamped `F.cappedAddFold` is computable in polynomial time on arbitrary encoded inputs. -/
@[fun_prop]
theorem computableInPolyTime_cappedAddFold (F : PrimeOrderGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {cap : γ → ℕ} {d : γ → F.Desc}
    {initWord : γ → List Bool} {summands : γ → List (List Bool)}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hinit : ComputableInPolyTime initWord encIn encBits)
    (hsummands : ComputableInPolyTime summands encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => F.cappedAddFold (cap a) (d a) (initWord a) (summands a))
      encIn encBits :=
  ComputableInPolyTime.foldlWith_inv
    (encA := encBits) (encL := encList encBits)
    (encP := encProd F.encDesc encUnary) (encB := encBits)
    (par := fun a => (d a, cap a)) (list := summands) (init := initWord)
    (step := fun (par : F.Desc × ℕ) acc w =>
      let next := F.add (par.1, acc, w)
      if next.length ≤ par.2 then next else [])
    (by realize_ppt) hsummands hinit (by realize_ppt)
    (fun a acc => acc.length ≤ max (initWord a).length (cap a))
    (fun _ => le_max_left _ _)
    (fun a acc w _ _ =>
      length_cappedAddStep_le F (cap a) (d a) (max (initWord a).length (cap a))
        (le_max_right _ _) acc w)
    (size := fun a => max (initWord a).length (cap a)) (by growth_poly)
    (fun _ acc h => h)

end Cslib.Crypto.PrimeOrderGroupFamily
