/-
Copyright (c) 2026 Nissan Hajaj, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Circuit.KarchmerWigdersonComposition
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows

/-!
# Iterated block composition, multiplicative Khrapchenko bounds, and the KRW separation bridge

This module develops iterated block composition of Boolean functions, formulas, and
Karchmer–Wigderson protocols, proves unconditional multiplicative Khrapchenko lower bounds under
block composition, derives Shannon's counting lower bound for De Morgan formula depth, constructs
an explicit polynomial-time iterated truth-table evaluator `krwLang ∈ P encBits` on canonical
multi-tape Turing machines, and formalizes the Karchmer–Raz–Wigderson conditional separation
`WeakKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1` [KarchmerRazWigderson1995].

The **KRW conjecture** (`KRWConjecture`) and its multiplicative-slack variant (`WeakKRWConjecture`)
are stated strictly for **surjective** (non-constant) Boolean functions `f` and `g`, since
composing a constant outer function with a hard inner function collapses the composed depth to `0`.
Both conjectures remain open and are stated only as hypotheses; only the unconditional composition
bounds, Shannon depth bound, polynomial-time uniformity, and conditional separation implication are
proved here.

## Main definitions

* `Cslib.BooleanFunction.iterBlockCompose`: `k`-fold iterated block composition `f^{⋄ k}` on
  `m ^ k` bits.
* `Cslib.Circuits.Formula.iterBlockCompose`: matching syntactic `k`-fold iterated block composition
  of formulas over any signature.
* `Cslib.Circuits.Boolean.tableFn`, `Cslib.Circuits.Boolean.tableOfFn`: explicit truth-table
  evaluation and encoding via most-significant-first binary indexing (`BitString.binaryValue`).
* `Cslib.Circuits.Boolean.krwBlockSize`, `Cslib.Circuits.Boolean.krwDepthParam`: explicit input
  schedule `m(n) = ⌊log₂(n / 2)⌋` and `k(n) = ⌊m(n) / (⌈log₂ m(n)⌉ + 1)⌋` satisfying
  `2 ^ m(n) + m(n) ^ k(n) ≤ n` for all `n ≥ 2`.
* `Cslib.Circuits.Boolean.krwSlice`, `Cslib.Circuits.Boolean.krwLang`: the explicit Boolean family
  and language evaluating `k(n)`-fold iterated composition of an `m(n)`-bit truth table.
* `Cslib.Circuits.Boolean.KRWConjecture`, `Cslib.Circuits.Boolean.WeakKRWConjecture`: additive and
  multiplicative-slack formulations of the Karchmer–Raz–Wigderson formula-depth composition
  conjecture for non-constant (`Function.Surjective`) Boolean functions.

## Main results

* `Cslib.BooleanFunction.monotone_iterBlockCompose`,
  `Cslib.BooleanFunction.surjective_blockCompose`,
  `Cslib.BooleanFunction.surjective_iterBlockCompose`: monotonicity and non-constancy preservation.
* `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_le`,
  `Cslib.Circuits.Boolean.formulaSize_iterBlockCompose_le`,
  `Cslib.Circuits.Boolean.exists_kwProtocol_iterBlockCompose`: unconditional iterated depth,
  leaf-size, and KW-protocol upper bounds.
* `Cslib.Circuits.Formula.sq_card_hammingEdges_blockCompose`,
  `Cslib.Circuits.Boolean.sq_card_hammingEdges_blockCompose`: unconditional exact multiplicative
  Khrapchenko composition for balanced inner separating sets (`#A₂ = #B₂`).
* `Cslib.Circuits.Formula.mul_le_leafSize_blockCompose`,
  `Cslib.Circuits.Formula.mul_le_leafSize_blockCompose_of_monotone`: unconditional degree-based
  multiplicative Khrapchenko composition (general and monotone).
* `Cslib.Circuits.Boolean.pow_mul_le_formulaSize_iterBlockCompose_threshold`,
  `Cslib.Circuits.Boolean.pow_sq_le_formulaSize_iterBlockCompose_majority`,
  `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_parity_two_pow`: unconditional iterated
  threshold, odd-majority (e.g. `4 ^ k` leaves and `2 * k` depth for `majority 3` on `3 ^ k`
  bits), and exact two-power parity bounds.
* `Cslib.Circuits.Boolean.exists_hard_function_formulaDepth`: unconditional Shannon counting bound
  `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉` for all sufficiently large `m`.
* `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_le_krwSlice`: unconditional restriction
  reduction `formulaDepth (iterBlockCompose f (krwDepthParam n)) ≤ formulaDepth (krwSlice n)`.
* `Cslib.Circuits.Boolean.krwLang_mem_P`: machine-checked multi-tape Turing machine polynomial-time
  membership `(krwLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Boolean.krwLang_notMem_NC_one_of_weakKRW`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_NC_one_of_weakKRW`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_NC_one_of_KRW`: conditional separation `P ⊄ NC¹`
  (non-uniform `NC 1`) from `WeakKRWConjecture` and `KRWConjecture` [KarchmerRazWigderson1995].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib

open Finset Function BitString
open scoped Cslib.Circuits

/-! ### Section 1: Iterated block composition -/

namespace BooleanFunction

/-- The `k`-fold iterated block composition `f^{⋄ k}` of `f : BooleanFunction m` on `m ^ k` bits.
At `k = 0` (`m ^ 0 = 1`), it is the single-bit projection `fun x => x 0`. At `k + 1`
(`m ^ (k + 1) = m ^ k * m` definitionally), it is `(iterBlockCompose f k) ⋄ f`. -/
@[expose] def iterBlockCompose {m : ℕ} (f : BooleanFunction m) :
    (k : ℕ) → BooleanFunction (m ^ k)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => blockCompose (iterBlockCompose f k) f

/-- Base equation for `iterBlockCompose` at `k = 0`. -/
@[simp] theorem iterBlockCompose_zero {m : ℕ} (f : BooleanFunction m) (x : BitString (m ^ 0)) :
    iterBlockCompose f 0 x = x ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Step equation for `iterBlockCompose` at `k + 1`. -/
@[simp] theorem iterBlockCompose_succ {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    iterBlockCompose f (k + 1) = blockCompose (iterBlockCompose f k) f :=
  rfl

/-- Iterated block composition preserves monotonicity. -/
theorem monotone_iterBlockCompose {m : ℕ} {f : BooleanFunction m} (hf : Monotone f) :
    ∀ k : ℕ, Monotone (iterBlockCompose f k)
  | 0 => fun _ _ hxy => hxy ⟨0, Nat.zero_lt_one⟩
  | k + 1 => monotone_blockCompose (monotone_iterBlockCompose hf k) hf

/-- Block composition of two surjective (non-constant) Boolean functions is surjective. -/
theorem surjective_blockCompose {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    (hf : Surjective f) (hg : Surjective g) : Surjective (f ⋄ g) := by
  obtain ⟨u, hu⟩ := hg true
  obtain ⟨v, hv⟩ := hg false
  intro b
  obtain ⟨a, ha⟩ := hf b
  refine ⟨blocksEquiv.symm fun i => if a i then u else v, ?_⟩
  rw [blockCompose_apply, ← ha]
  congr 1
  funext i
  rw [congrFun (block_blocksEquiv_symm _) i]
  cases a i <;> simp only [Bool.false_eq_true, ↓reduceIte, hu, hv]

/-- Iterated block composition of a surjective (non-constant) Boolean function is surjective for
every `k : ℕ`. -/
theorem surjective_iterBlockCompose {m : ℕ} {f : BooleanFunction m} (hf : Surjective f) :
    ∀ k : ℕ, Surjective (iterBlockCompose f k)
  | 0 => fun b => ⟨fun _ => b, rfl⟩
  | k + 1 => surjective_blockCompose (surjective_iterBlockCompose hf k) hf

/-- Block composition of `parity m` and `parity k` is `parity (m * k)`. -/
theorem blockCompose_parity (m k : ℕ) : parity m ⋄ parity k = parity (m * k) := by
  funext x
  rw [blockCompose_apply]
  change parityOn univ (fun i : Fin m => parityOn univ (block x i)) = parityOn univ x
  simp only [parityOn_eq_sum, block_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin k => x (finProdFinEquiv p)) x fun _ => rfl

/-- Iterated block composition of `parity m` is `parity (m ^ k)`. -/
theorem iterBlockCompose_parity_eq (m : ℕ) :
    ∀ k : ℕ, iterBlockCompose (parity m) k = parity (m ^ k)
  | 0 => funext fun x => by
      let x' : BitString 1 := x
      change x' ⟨0, Nat.zero_lt_one⟩ = parityOn univ x'
      rw [parityOn_eq_sum]
      exact (Fin.sum_univ_one x').symm
  | k + 1 => by
      change iterBlockCompose (parity m) k ⋄ parity m = parity (m ^ k * m)
      rw [iterBlockCompose_parity_eq m k, blockCompose_parity]

/-- Every surjective Boolean function admits a sensitive coordinate: an input `a` and index
`j₀` where setting bit `j₀` to `true` vs `false` produces distinct outputs. -/
theorem exists_sensitive_coord_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) :
    ∃ (a : BitString m) (j₀ : Fin m), f (update a j₀ true) ≠ f (update a j₀ false) := by
  obtain ⟨x, hx⟩ := hf true
  obtain ⟨y, hy⟩ := hf false
  let interp : ℕ → BitString m := fun r i => if i.val < r then y i else x i
  have h0 : f (interp 0) = true := by
    have : interp 0 = x := funext fun i => by simp only [interp, Nat.not_lt_zero, ↓reduceIte]
    rwa [this]
  have hm : f (interp m) = false := by
    have : interp m = y := funext fun i => by simp only [interp, i.isLt, ↓reduceIte]
    rwa [this]
  have hex : ∃ r < m, f (interp r) ≠ f (interp (r + 1)) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ r ≤ m, f (interp r) = true := by
      intro r hr
      induction r with
      | zero => exact h0
      | succ r ih => rw [← hall r (by omega), ih (by omega)]
    rw [hconst m le_rfl] at hm
    exact Bool.noConfusion hm
  obtain ⟨r, hrm, hne⟩ := hex
  let j₀ : Fin m := ⟨r, hrm⟩
  refine ⟨interp r, j₀, ?_⟩
  have heq : ∀ i ≠ j₀, interp (r + 1) i = interp r i := fun i hi => by
    have hval : i.val ≠ r := fun h => hi (Fin.ext h)
    dsimp only [interp]
    by_cases hlt : i.val < r
    · have hlt' : i.val < r + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ i.val < r + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
  have hupd_r : update (interp r) j₀ (interp r j₀) = interp r := update_eq_self j₀ (interp r)
  have hupd_s : update (interp r) j₀ (interp (r + 1) j₀) = interp (r + 1) := by
    funext i
    rcases eq_or_ne i j₀ with rfl | hi
    · rw [update_self]
    · rw [update_of_ne hi, heq i hi]
  cases h1 : interp r j₀ <;> cases h2 : interp (r + 1) j₀
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact absurd rfl hne
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact hne.symm
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact hne
  · rw [← hupd_r, ← hupd_s, h1, h2] at hne; exact absurd rfl hne

end BooleanFunction

namespace Circuits

open BooleanFunction

namespace Formula

universe v

variable {σ : Signature.{v}} {m : ℕ}

/-- Syntactic `k`-fold iterated block composition of a formula `F : Formula σ m`. -/
def iterBlockCompose (F : Formula σ m) : (k : ℕ) → Formula σ (m ^ k)
  | 0 => input ⟨0, Nat.zero_lt_one⟩
  | k + 1 => (iterBlockCompose F k).blockCompose F

/-- Base equation for `Formula.iterBlockCompose`. -/
@[simp] theorem iterBlockCompose_zero (F : Formula σ m) :
    F.iterBlockCompose 0 = input ⟨0, Nat.zero_lt_one⟩ := by
  conv_lhs => unfold iterBlockCompose
  rfl

/-- Step equation for `Formula.iterBlockCompose`. -/
@[simp] theorem iterBlockCompose_succ (F : Formula σ m) (k : ℕ) :
    F.iterBlockCompose (k + 1) = (F.iterBlockCompose k).blockCompose F := by
  conv_lhs => unfold iterBlockCompose

/-- Iterated block composition of a formula computing `f` computes
`BooleanFunction.iterBlockCompose f k`. -/
theorem Computes.iterBlockCompose {I : Interpretation σ Bool} {F : Formula σ m}
    {f : BooleanFunction m} (hF : F.Computes I f) :
    ∀ k : ℕ, (F.iterBlockCompose k).Computes I (BooleanFunction.iterBlockCompose f k)
  | 0 => fun _ => rfl
  | k + 1 => (hF.iterBlockCompose k).blockCompose hF

/-- The leaf size of `F.iterBlockCompose k` is `F.leafSize ^ k`. -/
@[simp] theorem leafSize_iterBlockCompose (F : Formula σ m) :
    ∀ k : ℕ, (F.iterBlockCompose k).leafSize = F.leafSize ^ k
  | 0 => by
      change (input (⟨0, Nat.zero_lt_one⟩ : Fin 1)).leafSize = 1
      simp only [leafSize_input]
  | k + 1 => by
      change ((F.iterBlockCompose k).blockCompose F).leafSize = F.leafSize ^ (k + 1)
      rw [leafSize_blockCompose, leafSize_iterBlockCompose F k, pow_succ]

/-- The weighted depth of `F.iterBlockCompose k` is at most `k * F.depthWith cost`. -/
theorem depthWith_iterBlockCompose_le (cost : σ.Op → ℕ) (F : Formula σ m) :
    ∀ k : ℕ, (F.iterBlockCompose k).depthWith cost ≤ k * F.depthWith cost
  | 0 => by
      rw [Nat.zero_mul]
      change (input (⟨0, Nat.zero_lt_one⟩ : Fin 1)).depthWith cost ≤ 0
      simp only [depthWith_input, le_rfl]
  | k + 1 => by
      change ((F.iterBlockCompose k).blockCompose F).depthWith cost ≤ (k + 1) * F.depthWith cost
      rw [Nat.succ_mul]
      exact (depthWith_blockCompose_le cost _ F).trans
        (Nat.add_le_add_right (depthWith_iterBlockCompose_le cost F k) _)

end Formula

namespace Boolean

/-- Unconditional De Morgan formula-depth upper bound for `k`-fold iterated block composition. -/
theorem formulaDepth_iterBlockCompose_le {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    formulaDepth (iterBlockCompose f k) ≤ k * formulaDepth f := by
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth f
  exact (formulaDepth_le (hF.iterBlockCompose k)).trans
    ((Formula.depthWith_iterBlockCompose_le binaryCost F k).trans (by rw [hdF]))

/-- Unconditional De Morgan formula leaf-size upper bound for `k`-fold iterated block
composition. -/
theorem formulaSize_iterBlockCompose_le {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    formulaSize (iterBlockCompose f k) ≤ formulaSize f ^ k := by
  obtain ⟨F, hF, hsF⟩ := exists_computes_leafSize_eq f
  exact (formulaSize_le (hF.iterBlockCompose k)).trans
    (by rw [Formula.leafSize_iterBlockCompose, hsF])

/-- Unconditional Karchmer–Wigderson protocol composition for `k`-fold iterated block
composition. -/
theorem exists_kwProtocol_iterBlockCompose {m : ℕ} {f : BooleanFunction m}
    {p : Communication.KWProtocol (Fin m)}
    (hp : p.Solves Communication.DiffersAt {x | f x = true} {y | f y = false}) :
    ∀ k : ℕ, ∃ r : Communication.KWProtocol (Fin (m ^ k)),
      r.Solves Communication.DiffersAt
        {x | iterBlockCompose f k x = true} {y | iterBlockCompose f k y = false} ∧
      r.depth ≤ k * p.depth
  | 0 =>
      ⟨.output ⟨0, Nat.zero_lt_one⟩,
        fun x hx y hy => by
          change x ⟨0, Nat.zero_lt_one⟩ = true at hx
          change y ⟨0, Nat.zero_lt_one⟩ = false at hy
          simp only [Communication.Protocol.run_output, Communication.differsAt_iff, hx, hy,
            ne_eq, Bool.true_eq_false, not_false_eq_true],
        by simp only [Communication.Protocol.depth_output, Nat.zero_mul, le_rfl]⟩
  | k + 1 => by
      obtain ⟨r, hr, hdr⟩ := exists_kwProtocol_iterBlockCompose hp k
      obtain ⟨r', hr', hdr'⟩ := exists_kwProtocol_comp hr hp
      refine ⟨r', hr', hdr'.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right hdr _

/-- Exact De Morgan formula depth of iterated two-power parity:
`formulaDepth (iterBlockCompose (parity (2 ^ r)) k) = 2 * r * k`. -/
theorem formulaDepth_iterBlockCompose_parity_two_pow (r k : ℕ) :
    formulaDepth (iterBlockCompose (parity (2 ^ r)) k) = 2 * r * k := by
  rw [iterBlockCompose_parity_eq, ← pow_mul, formulaDepth_parity_two_pow]
  ring

end Boolean

/-! ### Section 2: Unconditional multiplicative Khrapchenko block-composition bounds -/

section KhrapchenkoComposition

variable {m k : ℕ}

/-- Lifted separating set in `BitString (m * k)`: inputs whose blocks lie in `A₂ ∪ B₂` and whose
block-membership indicator in `A₂` belongs to `S₁`. -/
private def liftSepSet (S₁ : Finset (BitString m)) (A₂ B₂ : Finset (BitString k)) :
    Finset (BitString (m * k)) :=
  univ.filter fun x =>
    (∀ i : Fin m, block x i ∈ A₂ ∨ block x i ∈ B₂) ∧
    (fun i : Fin m => decide (block x i ∈ A₂)) ∈ S₁

private theorem mem_liftSepSet {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} :
    x ∈ liftSepSet S₁ A₂ B₂ ↔
      (∀ i : Fin m, block x i ∈ A₂ ∨ block x i ∈ B₂) ∧
      (fun i : Fin m => decide (block x i ∈ A₂)) ∈ S₁ := by
  simp only [liftSepSet, mem_filter, mem_univ, true_and]

private theorem mem_or_mem_of_mem_ite {A₂ B₂ : Finset (BitString k)} {b : Bool} {u : BitString k}
    (hu : u ∈ if b then A₂ else B₂) : u ∈ A₂ ∨ u ∈ B₂ := by
  cases b with
  | true => exact Or.inl (by simpa only [↓reduceIte] using hu)
  | false => exact Or.inr (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu)

private theorem decide_mem_eq_of_disjoint {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    {b : Bool} {u : BitString k} (hu : u ∈ if b then A₂ else B₂) :
    decide (u ∈ A₂) = b := by
  cases b with
  | true =>
      simp only [↓reduceIte] at hu
      simp only [hu, decide_true]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hu
      have hnot : u ∉ A₂ := Finset.disjoint_right.1 hdisj hu
      simp only [hnot, decide_false]

private theorem eval_blockCompose_of_mem_liftSepSet {f : BooleanFunction m} {g : BooleanFunction k}
    {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {c : Bool}
    (hS₁ : ∀ a ∈ S₁, f a = c) (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    {x : BitString (m * k)} (hx : x ∈ liftSepSet S₁ A₂ B₂) :
    (f ⋄ g) x = c := by
  obtain ⟨hmem, hind⟩ := mem_liftSepSet.1 hx
  rw [blockCompose_apply]
  have heq : (fun i : Fin m => g (block x i)) = fun i : Fin m => decide (block x i ∈ A₂) := by
    funext i
    by_cases hi : block x i ∈ A₂
    · simp only [hi, decide_true, hA₂ _ hi]
    · have hbi : block x i ∈ B₂ := (hmem i).resolve_left hi
      simp only [hi, decide_false, hB₂ _ hbi]
  rw [heq]
  exact hS₁ _ hind

private theorem liftSepSet_nonempty {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hdisj : Disjoint A₂ B₂) (hS₁ : S₁.Nonempty) (hA₂ : A₂.Nonempty) (hB₂ : B₂.Nonempty) :
    (liftSepSet S₁ A₂ B₂).Nonempty := by
  obtain ⟨a, ha⟩ := hS₁
  obtain ⟨u, hu⟩ := hA₂
  obtain ⟨v, hv⟩ := hB₂
  refine ⟨blocksEquiv.symm fun i => if a i then u else v, mem_liftSepSet.2 ⟨?_, ?_⟩⟩
  · intro i
    rw [congrFun (block_blocksEquiv_symm _) i]
    cases a i
    · exact Or.inr hv
    · exact Or.inl hu
  · convert ha using 1
    funext i
    rw [congrFun (block_blocksEquiv_symm _) i]
    exact decide_mem_eq_of_disjoint hdisj
      (by cases a i <;> simp only [Bool.false_eq_true, ↓reduceIte, hu, hv])

private theorem hammingDist_blocksEquiv_symm_eq_one {z w : Fin m → Fin k → Bool} {i₀ : Fin m}
    (hdiff : hammingDist (z i₀) (w i₀) = 1) (hother : ∀ j : Fin m, j ≠ i₀ → z j = w j) :
    hammingDist (blocksEquiv.symm z) (blocksEquiv.symm w) = 1 := by
  obtain ⟨l, hl, hlother⟩ := hammingDist_eq_one_iff.1 hdiff
  refine hammingDist_eq_one_iff.2 ⟨finProdFinEquiv (i₀, l), ?_, ?_⟩
  · simpa only [blocksEquiv_symm_apply, Equiv.symm_apply_apply] using hl
  · intro p hp
    simp only [blocksEquiv_symm_apply]
    set q := finProdFinEquiv.symm p
    by_cases hq : q.1 = i₀
    · have hq2 : q.2 ≠ l := by
        intro heq
        apply hp
        have : q = (i₀, l) := Prod.ext hq heq
        rw [← this, Equiv.apply_symm_apply]
      rw [hq]
      exact hlother q.2 hq2
    · exact congrFun (hother q.1 hq) q.2

/-- Map from the fibered product choosing a block in `A₂` or `B₂` per bit of `a ∈ S₁` into
`liftSepSet S₁ A₂ B₂`. -/
private def liftSepSetToFun {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hdisj : Disjoint A₂ B₂) :
    (Σ a : { a : BitString m // a ∈ S₁ },
      ∀ i : Fin m, { u : BitString k // u ∈ if a.val i then A₂ else B₂ }) →
    { x : BitString (m * k) // x ∈ liftSepSet S₁ A₂ B₂ } := fun ⟨a, z⟩ =>
  ⟨blocksEquiv.symm fun i => (z i).val, mem_liftSepSet.2 ⟨
    fun i => by
      rw [congrFun (block_blocksEquiv_symm _) i]
      exact mem_or_mem_of_mem_ite (z i).property,
    by
      have hind :
          (fun i : Fin m => decide (block (blocksEquiv.symm fun j => (z j).val) i ∈ A₂)) =
          a.val := funext fun i => by
        rw [congrFun (block_blocksEquiv_symm _) i]
        exact decide_mem_eq_of_disjoint hdisj (z i).property
      rw [hind]
      exact a.property⟩⟩

private theorem liftSepSetToFun_bijective {S₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) :
    Bijective (liftSepSetToFun (S₁ := S₁) hdisj) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, z⟩ ⟨a', z'⟩ h
    have hx : blocksEquiv.symm (fun i => (z i).val) = blocksEquiv.symm (fun i => (z' i).val) :=
      congrArg Subtype.val h
    have hzb : ∀ i : Fin m, (z i).val = (z' i).val := fun i => by
      have := congrFun (congrArg block hx) i
      simpa only [block_blocksEquiv_symm] using this
    have ha : a = a' := Subtype.ext (funext fun i => by
      rw [← decide_mem_eq_of_disjoint hdisj (z i).property, hzb i,
        decide_mem_eq_of_disjoint hdisj (z' i).property])
    subst ha
    congr 1
    funext i
    exact Subtype.ext (hzb i)
  · rintro ⟨x, hx⟩
    refine ⟨⟨⟨fun i => decide (block x i ∈ A₂), (mem_liftSepSet.1 hx).2⟩,
      fun i => ⟨block x i, by
        by_cases hi : block x i ∈ A₂
        · simp only [hi, decide_true, ↓reduceIte]
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte,
            ((mem_liftSepSet.1 hx).1 i).resolve_left hi]⟩⟩,
      Subtype.ext (blocksEquiv_symm_block x)⟩

private theorem card_liftSepSet_of_card_eq {S₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) (hcard : #A₂ = #B₂) :
    #(liftSepSet S₁ A₂ B₂) = #S₁ * #A₂ ^ m := by
  have h1 : Fintype.card (Σ a : { a : BitString m // a ∈ S₁ },
      ∀ i : Fin m, { u : BitString k // u ∈ if a.val i then A₂ else B₂ }) =
      #(liftSepSet S₁ A₂ B₂) := by
    rw [Fintype.card_of_bijective (liftSepSetToFun_bijective hdisj), Fintype.card_coe]
  rw [← h1, Fintype.card_sigma]
  have hfib : ∀ a : { a : BitString m // a ∈ S₁ },
      Fintype.card (∀ i : Fin m, { u : BitString k // u ∈ if a.val i then A₂ else B₂ }) =
        #A₂ ^ m := fun a => by
    rw [Fintype.card_pi]
    calc ∏ i : Fin m, Fintype.card { u : BitString k // u ∈ if a.val i then A₂ else B₂ }
        = ∏ _i : Fin m, #A₂ := Finset.prod_congr rfl fun i _ => by
            rw [Fintype.card_coe]
            cases a.val i <;> simp only [Bool.false_eq_true, ↓reduceIte, hcard]
      _ = #A₂ ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

/-- The unique coordinate where a Hamming-1 pair `(a, b)` differs. -/
private noncomputable def hammingPivot {a b : BitString m} (h : hammingDist a b = 1) : Fin m :=
  Classical.choose (hammingDist_eq_one_iff.1 h)

private theorem hammingPivot_spec {a b : BitString m} (h : hammingDist a b = 1) :
    a (hammingPivot h) ≠ b (hammingPivot h) ∧
      ∀ j : Fin m, j ≠ hammingPivot h → a j = b j :=
  Classical.choose_spec (hammingDist_eq_one_iff.1 h)

/-- Domain parameterizing lifted Hamming-1 edges from `hammingEdges A₁ B₁` and
`hammingEdges A₂ B₂`. -/
private abbrev LiftEdgeDom (A₁ B₁ : Finset (BitString m)) (A₂ B₂ : Finset (BitString k)) :=
  Σ e₁ : { e : BitString m × BitString m // e ∈ hammingEdges A₁ B₁ },
    { e : BitString k × BitString k // e ∈ hammingEdges A₂ B₂ } ×
      (∀ j : { j : Fin m // j ≠ hammingPivot (mem_hammingEdges.1 e₁.property).2.2 },
        { u : BitString k // u ∈ if e₁.val.fst j.val then A₂ else B₂ })

/-- Build a lifted pair of inputs in `BitString (m * k)` from an outer edge, an inner edge at its
pivot block, and matching blocks off the pivot. -/
private noncomputable def liftEdgePair {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (d : LiftEdgeDom A₁ B₁ A₂ B₂) :
    BitString (m * k) × BitString (m * k) :=
  let ⟨e₁, e₂, rest⟩ := d
  let piv := hammingPivot (mem_hammingEdges.1 e₁.property).2.2
  (blocksEquiv.symm fun j =>
      if hj : j = piv then
        if e₁.val.fst piv then e₂.val.fst else e₂.val.snd
      else (rest ⟨j, hj⟩).val,
   blocksEquiv.symm fun j =>
      if hj : j = piv then
        if e₁.val.fst piv then e₂.val.snd else e₂.val.fst
      else (rest ⟨j, hj⟩).val)

private theorem decide_block_liftEdgePair_fst {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    (d : LiftEdgeDom A₁ B₁ A₂ B₂) (j : Fin m) :
    decide (block (liftEdgePair d).fst j ∈ A₂) = d.fst.val.fst j := by
  rcases d with ⟨f₁, f₂, r⟩
  obtain ⟨hu, hv, _⟩ := mem_hammingEdges.1 f₂.property
  simp only [liftEdgePair, block_blocksEquiv_symm]
  by_cases hj : j = hammingPivot (mem_hammingEdges.1 f₁.property).2.2
  · simp only [hj, ↓reduceDIte]
    exact decide_mem_eq_of_disjoint hdisj
      (by cases f₁.val.fst (hammingPivot (mem_hammingEdges.1 f₁.property).2.2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hu, hv])
  · simp only [hj, ↓reduceDIte]
    exact decide_mem_eq_of_disjoint hdisj (r ⟨j, hj⟩).property

private theorem decide_mem_eq_of_ne_bool {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    {a b : Bool} (hneq : a ≠ b) {u : BitString k} (hu : u ∈ if a then B₂ else A₂) :
    decide (u ∈ A₂) = b := by
  cases a <;> cases b <;>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] at hneq hu ⊢
  · exact decide_eq_true hu
  · exact decide_eq_false (Finset.disjoint_right.1 hdisj hu)

private theorem decide_block_liftEdgePair_snd {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    (d : LiftEdgeDom A₁ B₁ A₂ B₂) (j : Fin m) :
    decide (block (liftEdgePair d).snd j ∈ A₂) = d.fst.val.snd j := by
  rcases d with ⟨f₁, f₂, r⟩
  obtain ⟨hu, hv, _⟩ := mem_hammingEdges.1 f₂.property
  obtain ⟨hneq, hrest⟩ := hammingPivot_spec (mem_hammingEdges.1 f₁.property).2.2
  simp only [liftEdgePair, block_blocksEquiv_symm]
  by_cases hj : j = hammingPivot (mem_hammingEdges.1 f₁.property).2.2
  · simp only [hj, ↓reduceDIte]
    exact decide_mem_eq_of_ne_bool hdisj hneq
      (by cases f₁.val.fst (hammingPivot (mem_hammingEdges.1 f₁.property).2.2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hu, hv])
  · simp only [hj, ↓reduceDIte]
    rw [← hrest j hj]
    exact decide_mem_eq_of_disjoint hdisj (r ⟨j, hj⟩).property

private theorem liftEdgePair_block_mem {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (d : LiftEdgeDom A₁ B₁ A₂ B₂) (swap : Bool) (j : Fin m) :
    block (if swap then (liftEdgePair d).snd else (liftEdgePair d).fst) j ∈ A₂ ∨
      block (if swap then (liftEdgePair d).snd else (liftEdgePair d).fst) j ∈ B₂ := by
  rcases d with ⟨e₁, e₂, rest⟩
  obtain ⟨hu₂, hv₂, _⟩ := mem_hammingEdges.1 e₂.property
  by_cases hj : j = hammingPivot (mem_hammingEdges.1 e₁.property).2.2
  · cases swap <;> cases ha : e₁.val.fst (hammingPivot (mem_hammingEdges.1 e₁.property).2.2) <;>
      simp only [liftEdgePair, block_blocksEquiv_symm, hj, ha, ↓reduceDIte, Bool.false_eq_true,
        ↓reduceIte]
    · exact Or.inr hv₂
    · exact Or.inl hu₂
    · exact Or.inl hu₂
    · exact Or.inr hv₂
  · cases swap <;>
      simp only [liftEdgePair, block_blocksEquiv_symm, hj, ↓reduceDIte, Bool.false_eq_true,
        ↓reduceIte] <;>
      exact mem_or_mem_of_mem_ite (rest ⟨j, hj⟩).property

private theorem liftEdgePair_mem {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hdisj : Disjoint A₂ B₂) (d : LiftEdgeDom A₁ B₁ A₂ B₂) :
    liftEdgePair d ∈ hammingEdges (liftSepSet A₁ A₂ B₂) (liftSepSet B₁ A₂ B₂) := by
  rcases d with ⟨e₁, e₂, rest⟩
  obtain ⟨ha₁, hb₁, _⟩ := mem_hammingEdges.1 e₁.property
  obtain ⟨_, _, huv⟩ := mem_hammingEdges.1 e₂.property
  refine mem_hammingEdges.2 ⟨mem_liftSepSet.2 ⟨?_, ?_⟩, mem_liftSepSet.2 ⟨?_, ?_⟩, ?_⟩
  · exact fun j => liftEdgePair_block_mem ⟨e₁, e₂, rest⟩ false j
  · rw [show (fun j : Fin m => decide (block (liftEdgePair ⟨e₁, e₂, rest⟩).fst j ∈ A₂)) = e₁.val.fst
      from funext (decide_block_liftEdgePair_fst hdisj ⟨e₁, e₂, rest⟩)]
    exact ha₁
  · exact fun j => liftEdgePair_block_mem ⟨e₁, e₂, rest⟩ true j
  · rw [show (fun j : Fin m => decide (block (liftEdgePair ⟨e₁, e₂, rest⟩).snd j ∈ A₂)) = e₁.val.snd
      from funext (decide_block_liftEdgePair_snd hdisj ⟨e₁, e₂, rest⟩)]
    exact hb₁
  · refine hammingDist_blocksEquiv_symm_eq_one
      (i₀ := hammingPivot (mem_hammingEdges.1 e₁.property).2.2) ?_ ?_
    · simp only [↓reduceDIte]
      cases e₁.val.fst (hammingPivot (mem_hammingEdges.1 e₁.property).2.2)
      · simp only [Bool.false_eq_true, ↓reduceIte, hammingDist_comm, huv]
      · simp only [↓reduceIte, huv]
    · intro j hj
      simp only [hj, ↓reduceDIte]

private theorem liftEdgePair_injective {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) :
    Injective (fun d : LiftEdgeDom A₁ B₁ A₂ B₂ => liftEdgePair d) := by
  rintro ⟨e₁, e₂, rest⟩ ⟨e₁', e₂', rest'⟩ hp
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  have he₁ : e₁ = e₁' := Subtype.ext (Prod.ext
    (funext fun j => by
      rw [← decide_block_liftEdgePair_fst hdisj ⟨e₁, e₂, rest⟩ j, hx,
        decide_block_liftEdgePair_fst hdisj ⟨e₁', e₂', rest'⟩ j])
    (funext fun j => by
      rw [← decide_block_liftEdgePair_snd hdisj ⟨e₁, e₂, rest⟩ j, hy,
        decide_block_liftEdgePair_snd hdisj ⟨e₁', e₂', rest'⟩ j]))
  subst he₁
  have hbx := fun j => congrFun (congrArg block hx) j
  have hby := fun j => congrFun (congrArg block hy) j
  have he₂ : e₂ = e₂' := by
    have hpx := hbx (hammingPivot (mem_hammingEdges.1 e₁.property).2.2)
    have hpy := hby (hammingPivot (mem_hammingEdges.1 e₁.property).2.2)
    simp only [liftEdgePair, block_blocksEquiv_symm, ↓reduceDIte] at hpx hpy
    cases ha : e₁.val.fst (hammingPivot (mem_hammingEdges.1 e₁.property).2.2) <;>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hpx hpy
    · exact Subtype.ext (Prod.ext hpy hpx)
    · exact Subtype.ext (Prod.ext hpx hpy)
  have hrest_eq : rest = rest' := by
    funext ⟨j, hj⟩
    have hxj := hbx j
    simp only [liftEdgePair, block_blocksEquiv_symm, hj, ↓reduceDIte] at hxj
    exact Subtype.ext hxj
  subst he₂
  subst hrest_eq
  rfl

private theorem card_hammingEdges_liftSepSet_ge {A₁ B₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) (hcard : #A₂ = #B₂) :
    #(hammingEdges A₁ B₁) * #(hammingEdges A₂ B₂) * #A₂ ^ (m - 1) ≤
      #(hammingEdges (liftSepSet A₁ A₂ B₂) (liftSepSet B₁ A₂ B₂)) := by
  classical
  have hinj : Injective (fun d : LiftEdgeDom A₁ B₁ A₂ B₂ =>
      (⟨liftEdgePair d, liftEdgePair_mem hdisj d⟩ :
        { p // p ∈ hammingEdges (liftSepSet A₁ A₂ B₂) (liftSepSet B₁ A₂ B₂) })) :=
    fun _ _ h => liftEdgePair_injective hdisj (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hle
  refine le_trans ?_ hle
  rw [Fintype.card_sigma]
  have hfib : ∀ e₁ : { e : BitString m × BitString m // e ∈ hammingEdges A₁ B₁ },
      Fintype.card ({ e : BitString k × BitString k // e ∈ hammingEdges A₂ B₂ } ×
        (∀ j : { j : Fin m // j ≠ hammingPivot (mem_hammingEdges.1 e₁.property).2.2 },
          { u : BitString k // u ∈ if e₁.val.fst j.val then A₂ else B₂ })) =
        #(hammingEdges A₂ B₂) * #A₂ ^ (m - 1) := fun e₁ => by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi]
    congr 1
    calc ∏ j : { j : Fin m // j ≠ hammingPivot (mem_hammingEdges.1 e₁.property).2.2 },
            Fintype.card { u : BitString k // u ∈ if e₁.val.fst j.val then A₂ else B₂ }
        = ∏ _j : { j : Fin m // j ≠ hammingPivot (mem_hammingEdges.1 e₁.property).2.2 }, #A₂ :=
          Finset.prod_congr rfl fun j _ => by
            rw [Fintype.card_coe]
            cases e₁.val.fst j.val <;> simp only [Bool.false_eq_true, ↓reduceIte, hcard]
      _ = #A₂ ^ Fintype.card
            { j : Fin m // j ≠ hammingPivot (mem_hammingEdges.1 e₁.property).2.2 } := by
            simp only [Finset.prod_const, Finset.card_univ]
      _ = #A₂ ^ (m - 1) := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_assoc]
  exact le_rfl

/-- **Exact multiplicative Khrapchenko composition (balanced inner sets).** If `(A₁, B₁)` separates
`f` and `(A₂, B₂)` separates `g` with `#A₂ = #B₂`, then any De Morgan formula computing `f ⋄ g`
satisfies `|E(A₁, B₁)|² · |E(A₂, B₂)|² ≤ L(F) · (|A₁| · |B₁|) · (|A₂| · |B₂|)`
[Khrapchenko1971b], [Jukna2012]. -/
theorem Formula.sq_card_hammingEdges_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g))
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hcard : #A₂ = #B₂) :
    #(hammingEdges A₁ B₁) ^ 2 * #(hammingEdges A₂ B₂) ^ 2 ≤
      F.leafSize * (#A₁ * #B₁) * (#A₂ * #B₂) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : hammingEdges A₁ B₁ = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨a, b⟩ he => by
      obtain ⟨i, _, _⟩ := hammingDist_eq_one_iff.1 (mem_hammingEdges.1 he).2.2
      exact Fin.elim0 i
    simp only [hempty, card_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.zero_mul, Nat.zero_le]
  rcases Nat.eq_zero_or_pos #A₂ with hA₂0 | hA₂pos
  · have hempty : A₂ = ∅ := card_eq_zero.1 hA₂0
    have he2 : hammingEdges A₂ B₂ = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨u, _⟩ he => by
      simpa only [hempty, notMem_empty] using (mem_hammingEdges.1 he).1
    simp only [he2, card_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.mul_zero, Nat.zero_le]
  have hdisj : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun u huA huB =>
    Bool.noConfusion ((hA₂ u huA).symm.trans (hB₂ u huB))
  have hbase := F.sq_card_hammingEdges_le
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
  have hedges := card_hammingEdges_liftSepSet_ge (A₁ := A₁) (B₁ := B₁) hdisj hcard
  rw [card_liftSepSet_of_card_eq (S₁ := A₁) hdisj hcard,
    card_liftSepSet_of_card_eq (S₁ := B₁) hdisj hcard] at hbase
  have hpos : 0 < (#A₂ ^ (m - 1)) ^ 2 := pow_pos (pow_pos hA₂pos _) 2
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hpow : #A₂ ^ m * #A₂ ^ m = (#A₂ * #B₂) * (#A₂ ^ (m - 1)) ^ 2 := by
    rw [← hcard]
    conv_lhs => rw [(Nat.sub_add_cancel hm).symm, pow_succ]
    ring
  calc #(hammingEdges A₁ B₁) ^ 2 * #(hammingEdges A₂ B₂) ^ 2 * (#A₂ ^ (m - 1)) ^ 2
      = (#(hammingEdges A₁ B₁) * #(hammingEdges A₂ B₂) * #A₂ ^ (m - 1)) ^ 2 := by ring
    _ ≤ #(hammingEdges (liftSepSet A₁ A₂ B₂) (liftSepSet B₁ A₂ B₂)) ^ 2 :=
        Nat.pow_le_pow_left hedges 2
    _ ≤ F.leafSize * (#A₁ * #A₂ ^ m) * (#B₁ * #A₂ ^ m) := hbase
    _ = F.leafSize * (#A₁ * #B₁) * (#A₂ ^ m * #A₂ ^ m) := by ring
    _ = F.leafSize * (#A₁ * #B₁) * (#A₂ * #B₂) * (#A₂ ^ (m - 1)) ^ 2 := by
        rw [hpow]
        ring

/-- Exact multiplicative Khrapchenko composition stated directly on `Boolean.formulaSize`. -/
theorem Boolean.sq_card_hammingEdges_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hcard : #A₂ = #B₂) :
    #(hammingEdges A₁ B₁) ^ 2 * #(hammingEdges A₂ B₂) ^ 2 ≤
      Boolean.formulaSize (f ⋄ g) * (#A₁ * #B₁) * (#A₂ * #B₂) := by
  obtain ⟨F, hF, hsF⟩ := Boolean.exists_computes_leafSize_eq (f ⋄ g)
  rw [← hsF]
  exact F.sq_card_hammingEdges_blockCompose hF hA₁ hB₁ hA₂ hB₂ hcard

/-- Domain parameterizing Hamming-1 neighbors of `x` inside `liftSepSet T₁ A₂ B₂`. -/
private abbrev LiftNbrDom (T₁ : Finset (BitString m)) (A₂ B₂ : Finset (BitString k))
    (x : BitString (m * k)) :=
  let a : BitString m := fun i => decide (block x i ∈ A₂)
  Σ b : { b : BitString m // b ∈ T₁.filter fun b => hammingDist a b = 1 },
    { w : BitString k //
      w ∈ (if a (hammingPivot (mem_filter.1 b.property).2) then B₂ else A₂).filter fun w =>
        hammingDist (block x (hammingPivot (mem_filter.1 b.property).2)) w = 1 }

/-- Replace the pivot block of `x` by an inner Hamming-1 neighbor `w`. -/
private noncomputable def liftNbr {T₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} (d : LiftNbrDom T₁ A₂ B₂ x) : BitString (m * k) :=
  let ⟨b, w⟩ := d
  blocksEquiv.symm fun j =>
    if j = hammingPivot (mem_filter.1 b.property).2 then w.val else block x j

private theorem decide_block_liftNbr {T₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} (hdisj : Disjoint A₂ B₂) (d : LiftNbrDom T₁ A₂ B₂ x) (j : Fin m) :
    decide (block (liftNbr d) j ∈ A₂) = d.fst.val j := by
  rcases d with ⟨c, z⟩
  obtain ⟨hneq, hrest⟩ := hammingPivot_spec (mem_filter.1 c.property).2
  obtain ⟨hzS, _⟩ := mem_filter.1 z.property
  simp only [liftNbr, block_blocksEquiv_symm]
  by_cases hj : j = hammingPivot (mem_filter.1 c.property).2
  · simp only [hj, ↓reduceIte]
    exact decide_mem_eq_of_ne_bool hdisj hneq hzS
  · simp only [hj, ↓reduceIte]
    exact hrest j hj

private theorem liftNbr_mem {S₁ T₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} (hdisj : Disjoint A₂ B₂) (hx : x ∈ liftSepSet S₁ A₂ B₂)
    (d : LiftNbrDom T₁ A₂ B₂ x) :
    liftNbr d ∈ (liftSepSet T₁ A₂ B₂).filter fun y => hammingDist x y = 1 := by
  rcases d with ⟨b, w⟩
  obtain ⟨hwS, hwham⟩ := mem_filter.1 w.property
  refine mem_filter.2 ⟨mem_liftSepSet.2 ⟨?_, ?_⟩, ?_⟩
  · intro j
    simp only [liftNbr, block_blocksEquiv_symm]
    by_cases hj : j = hammingPivot (mem_filter.1 b.property).2
    · simp only [hj, ↓reduceIte]
      by_cases ha : block x (hammingPivot (mem_filter.1 b.property).2) ∈ A₂
      · simp only [decide_eq_true ha, ↓reduceIte] at hwS
        exact Or.inr hwS
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte] at hwS
        exact Or.inl hwS
    · simp only [hj, ↓reduceIte]
      exact (mem_liftSepSet.1 hx).1 j
  · rw [show (fun j : Fin m => decide (block (liftNbr ⟨b, w⟩) j ∈ A₂)) = b.val from
      funext (decide_block_liftNbr hdisj ⟨b, w⟩)]
    exact (mem_filter.1 b.property).1
  · refine (congrArg (fun u => hammingDist u (liftNbr ⟨b, w⟩))
      (blocksEquiv_symm_block x)).symm.trans ?_
    refine hammingDist_blocksEquiv_symm_eq_one
      (i₀ := hammingPivot (mem_filter.1 b.property).2) ?_ ?_
    · simp only [↓reduceIte, hwham]
    · intro j hj
      simp only [hj, ↓reduceIte]

private theorem liftNbr_injective {T₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} (hdisj : Disjoint A₂ B₂) :
    Injective (fun d : LiftNbrDom T₁ A₂ B₂ x => liftNbr d) := by
  rintro ⟨b, w⟩ ⟨b', w'⟩ hy
  dsimp only at hy
  have hb : b = b' := Subtype.ext (funext fun j => by
    rw [← decide_block_liftNbr hdisj ⟨b, w⟩ j, hy, decide_block_liftNbr hdisj ⟨b', w'⟩ j])
  subst hb
  have hbp := congrFun (congrArg block hy) (hammingPivot (mem_filter.1 b.property).2)
  simp only [liftNbr, block_blocksEquiv_symm, ↓reduceIte] at hbp
  have hw : w = w' := Subtype.ext hbp
  subst hw
  rfl

/-- Degree lower bound inside `liftSepSet`: lifting neighbor counts across one block-composition
step. -/
private theorem liftSepSet_neighbor_count {S₁ T₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} {s t : ℕ}
    (hdisj : Disjoint A₂ B₂)
    (hdeg₁ : ∀ a ∈ S₁, s ≤ #{b ∈ T₁ | hammingDist a b = 1})
    (hdegA : ∀ a ∈ S₁, ∀ b ∈ T₁, ∀ i : Fin m, hammingDist a b = 1 → a i = true → b i = false →
      ∀ u ∈ A₂, t ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (hdegB : ∀ a ∈ S₁, ∀ b ∈ T₁, ∀ i : Fin m, hammingDist a b = 1 → a i = false → b i = true →
      ∀ v ∈ B₂, t ≤ #{u ∈ A₂ | hammingDist v u = 1})
    {x : BitString (m * k)} (hx : x ∈ liftSepSet S₁ A₂ B₂) :
    s * t ≤ #{y ∈ liftSepSet T₁ A₂ B₂ | hammingDist x y = 1} := by
  classical
  obtain ⟨hxmem, hxind⟩ := mem_liftSepSet.1 hx
  set a : BitString m := fun i => decide (block x i ∈ A₂)
  set N₁ := T₁.filter fun b => hammingDist a b = 1
  have hinj : Injective (fun d : LiftNbrDom T₁ A₂ B₂ x =>
      (⟨liftNbr d, liftNbr_mem hdisj hx d⟩ :
        { y // y ∈ (liftSepSet T₁ A₂ B₂).filter fun y => hammingDist x y = 1 })) :=
    fun _ _ h => liftNbr_injective hdisj (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hle
  refine le_trans ?_ hle
  rw [Fintype.card_sigma]
  have hfib : ∀ b : { b : BitString m // b ∈ N₁ }, t ≤ Fintype.card { w // w ∈
      (if a (hammingPivot (mem_filter.1 b.property).2) then B₂ else A₂).filter fun w =>
        hammingDist (block x (hammingPivot (mem_filter.1 b.property).2)) w = 1 } := by
    intro b
    rw [Fintype.card_coe]
    obtain ⟨hbT, hbham⟩ := mem_filter.1 b.property
    obtain ⟨hneq, _⟩ := hammingPivot_spec hbham
    cases ha : a (hammingPivot hbham) with
    | true =>
        simp only [↓reduceIte]
        have huA : block x (hammingPivot hbham) ∈ A₂ := of_decide_eq_true ha
        have hb0 : b.val (hammingPivot hbham) = false :=
          Bool.eq_false_iff.2 fun h => hneq (ha.trans h.symm)
        exact hdegA a hxind b.val hbT (hammingPivot hbham) hbham ha hb0 _ huA
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hvB : block x (hammingPivot hbham) ∈ B₂ :=
          (hxmem (hammingPivot hbham)).resolve_left (of_decide_eq_false ha)
        have hb1 : b.val (hammingPivot hbham) = true :=
          Bool.eq_true_of_not_eq_false fun h => hneq (ha.trans h.symm)
        exact hdegB a hxind b.val hbT (hammingPivot hbham) hbham ha hb1 _ hvB
  calc s * t ≤ #N₁ * t := Nat.mul_le_mul_right t (hdeg₁ a hxind)
    _ = ∑ _b : { b : BitString m // b ∈ N₁ }, t := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun b _ => hfib b

/-- **Degree-based multiplicative Khrapchenko composition.** Without requiring `#A₂ = #B₂`, if
every `a ∈ A₁` (resp. `b ∈ B₁`) has at least `s₁` (resp. `s₀`) Hamming-1 neighbors in `B₁` (resp.
`A₁`), and every `u ∈ A₂` (resp. `v ∈ B₂`) has at least `t₁` (resp. `t₀`) Hamming-1 neighbors in
`B₂` (resp. `A₂`), then any De Morgan formula computing `f ⋄ g` has leaf size at least
`s₀ * s₁ * (min t₀ t₁) ^ 2`. -/
theorem Formula.mul_le_leafSize_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {s₀ s₁ t₀ t₁ : ℕ}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g))
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    s₀ * s₁ * (min t₀ t₁) ^ 2 ≤ F.leafSize := by
  have hdisj : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun u huA huB =>
    Bool.noConfusion ((hA₂ u huA).symm.trans (hB₂ u huB))
  have h := F.mul_le_leafSize
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (s₀ := s₀ * min t₀ t₁) (s₁ := s₁ * min t₀ t₁)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
    (liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne)
    (fun x hx => liftSepSet_neighbor_count hdisj hs₁
      (fun _ _ _ _ _ _ _ _ u hu => (min_le_right t₀ t₁).trans (ht₁ u hu))
      (fun _ _ _ _ _ _ _ _ v hv => (min_le_left t₀ t₁).trans (ht₀ v hv)) hx)
    (fun y hy => liftSepSet_neighbor_count hdisj hs₀
      (fun _ _ _ _ _ _ _ _ u hu => (min_le_right t₀ t₁).trans (ht₁ u hu))
      (fun _ _ _ _ _ _ _ _ v hv => (min_le_left t₀ t₁).trans (ht₀ v hv)) hy)
  calc s₀ * s₁ * (min t₀ t₁) ^ 2
      = (s₀ * min t₀ t₁) * (s₁ * min t₀ t₁) := by ring
    _ ≤ F.leafSize := h

private theorem monotone_not_false_true_of_hammingDist_one {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) {a b : BitString n} (ha : f a = true) (hb : f b = false) {i : Fin n}
    (hham : hammingDist a b = 1) (hai : a i = false) (hbi : b i = true) : False := by
  have hle : a ≤ b := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hai, hbi]
      exact Bool.false_le true
    · have hupd := update_eq_of_hammingDist_le_one hham.le (by
        rw [hai, hbi]
        exact Bool.false_ne_true)
      have : b j = a j := by
        have := congrFun hupd j
        rw [update_of_ne hj] at this
        exact this.symm
      rw [this]
  have htf : true ≤ false := by
    have := hf hle
    rwa [ha, hb] at this
  exact absurd htf (by decide)

private theorem liftSepSet_neighbor_count_of_monotone {f : BooleanFunction m}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {s₀ s₁ t₀ t₁ : ℕ}
    (hf : Monotone f) (hdisj : Disjoint A₂ B₂)
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    (∀ x ∈ liftSepSet A₁ A₂ B₂, s₁ * t₁ ≤ #{y ∈ liftSepSet B₁ A₂ B₂ | hammingDist x y = 1}) ∧
    (∀ y ∈ liftSepSet B₁ A₂ B₂, s₀ * t₀ ≤ #{x ∈ liftSepSet A₁ A₂ B₂ | hammingDist y x = 1}) :=
  ⟨fun _ hx => liftSepSet_neighbor_count hdisj hs₁
      (fun _ _ _ _ _ _ _ _ u hu => ht₁ u hu)
      (fun a ha b hb _ hham hai hbi _ _ =>
        (monotone_not_false_true_of_hammingDist_one hf (hA₁ a ha) (hB₁ b hb) hham hai hbi).elim)
      hx,
    fun _ hy => liftSepSet_neighbor_count hdisj hs₀
      (fun b hb a ha _ hham hbi hai _ _ =>
        (monotone_not_false_true_of_hammingDist_one hf (hA₁ a ha) (hB₁ b hb)
          (hammingDist_comm b a ▸ hham) hai hbi).elim)
      (fun _ _ _ _ _ _ _ _ v hv => ht₀ v hv) hy⟩

private theorem one_le_card_singleton_hammingDist_one {m : ℕ} (b : Bool) :
    1 ≤ #{y ∈ ({fun _ : Fin (m ^ 0) => !b} : Finset (BitString (m ^ 0))) |
      hammingDist (fun _ : Fin (m ^ 0) => b) y = 1} := by
  have hhd : hammingDist (fun _ : Fin (m ^ 0) => b) (fun _ => !b) = 1 :=
    hammingDist_eq_one_iff.2 ⟨⟨0, Nat.zero_lt_one⟩, by cases b <;> decide, fun j hj =>
      (hj (Fin.ext (Nat.lt_one_iff.1 (j.isLt : j.val < 1)))).elim⟩
  exact Finset.one_le_card.2 ⟨fun _ => !b, mem_filter.2 ⟨mem_singleton_self _, hhd⟩⟩

/-- **Monotone degree-based multiplicative Khrapchenko composition.** When the outer function `f`
is monotone, every Hamming-1 edge from `A₁` to `B₁` flips a `true` coordinate to `false`, giving
the full asymmetric product `s₀ * s₁ * (t₀ * t₁) ≤ F.leafSize` without taking `min t₀ t₁`. -/
theorem Formula.mul_le_leafSize_blockCompose_of_monotone {f : BooleanFunction m}
    {g : BooleanFunction k} {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {s₀ s₁ t₀ t₁ : ℕ}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g)) (hf : Monotone f)
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    s₀ * s₁ * (t₀ * t₁) ≤ F.leafSize := by
  have hdisj : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun u huA huB =>
    Bool.noConfusion ((hA₂ u huA).symm.trans (hB₂ u huB))
  obtain ⟨hdeg₁, hdeg₀⟩ :=
    liftSepSet_neighbor_count_of_monotone hf hdisj hA₁ hB₁ hs₁ hs₀ ht₁ ht₀
  have h := F.mul_le_leafSize
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (s₀ := s₀ * t₀) (s₁ := s₁ * t₁)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
    (liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne) hdeg₁ hdeg₀
  calc s₀ * s₁ * (t₀ * t₁) = (s₀ * t₀) * (s₁ * t₁) := by ring
    _ ≤ F.leafSize := h

/-- Inductive witness family for iterated monotone degree-based Khrapchenko bounds. -/
private theorem exists_sepSets_iterBlockCompose_of_monotone {f : BooleanFunction m}
    (hf : Monotone f) {A₂ B₂ : Finset (BitString m)} {t₀ t₁ : ℕ}
    (hA₂ : ∀ u ∈ A₂, f u = true) (hB₂ : ∀ v ∈ B₂, f v = false)
    (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    ∀ k : ℕ, ∃ A B : Finset (BitString (m ^ k)),
      (∀ a ∈ A, iterBlockCompose f k a = true) ∧
      (∀ b ∈ B, iterBlockCompose f k b = false) ∧
      A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, t₁ ^ k ≤ #{b ∈ B | hammingDist a b = 1}) ∧
      (∀ b ∈ B, t₀ ^ k ≤ #{a ∈ A | hammingDist b a = 1})
  | 0 => by
      refine ⟨{fun _ => true}, {fun _ => false}, ?_, ?_,
        singleton_nonempty _, singleton_nonempty _, ?_, ?_⟩
      · intro a ha
        rw [mem_singleton.1 ha]
        rfl
      · intro b hb
        rw [mem_singleton.1 hb]
        rfl
      · intro a ha
        rw [mem_singleton.1 ha, pow_zero]
        exact one_le_card_singleton_hammingDist_one (m := m) true
      · intro b hb
        rw [mem_singleton.1 hb, pow_zero]
        exact one_le_card_singleton_hammingDist_one (m := m) false
  | k + 1 => by
      obtain ⟨A₁, B₁, hA₁, hB₁, hA₁ne, hB₁ne, hs₁, hs₀⟩ :=
        exists_sepSets_iterBlockCompose_of_monotone hf hA₂ hB₂ hA₂ne hB₂ne ht₁ ht₀ k
      have hdisj : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun u huA huB =>
        Bool.noConfusion ((hA₂ u huA).symm.trans (hB₂ u huB))
      obtain ⟨hdeg₁, hdeg₀⟩ := liftSepSet_neighbor_count_of_monotone
        (monotone_iterBlockCompose hf k) hdisj hA₁ hB₁ hs₁ hs₀ ht₁ ht₀
      refine ⟨liftSepSet A₁ A₂ B₂, liftSepSet B₁ A₂ B₂,
        fun x hx => eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx,
        fun y hy => eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy,
        liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne,
        liftSepSet_nonempty hdisj hB₁ne hA₂ne hB₂ne, ?_, ?_⟩
      · intro x hx
        rw [pow_succ]
        exact hdeg₁ x hx
      · intro y hy
        rw [pow_succ]
        exact hdeg₀ y hy

namespace Boolean

/-- **Unconditional iterated threshold formula-size lower bound.** For any `1 ≤ t ≤ m` and `k : ℕ`,
every De Morgan formula computing `iterBlockCompose (threshold m t) k` has leaf size at least
`(t * (m + 1 - t)) ^ k`. -/
theorem pow_mul_le_formulaSize_iterBlockCompose_threshold {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (k : ℕ) :
    (t * (m + 1 - t)) ^ k ≤ formulaSize (iterBlockCompose (threshold m t) k) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hmono : Monotone (threshold m (t' + 1)) := monotone_threshold (t' + 1)
  obtain ⟨A, B, hA, hB, hAne, _, hs₁, hs₀⟩ :=
    exists_sepSets_iterBlockCompose_of_monotone hmono
      (A₂ := weightLayer m (t' + 1)) (B₂ := weightLayer m t')
      (t₀ := m - t') (t₁ := t' + 1)
      (fun u hu => by simp only [threshold_apply, mem_weightLayer.1 hu, le_rfl, decide_true])
      (fun v hv => by
        simp only [threshold_apply, mem_weightLayer.1 hv, decide_eq_false_iff_not]
        omega)
      (weightLayer_nonempty htm) (weightLayer_nonempty (by omega))
      (fun _ => le_card_neighbors_weight_pred) (fun _ => le_card_neighbors_weight_succ) k
  obtain ⟨F, hF, hleaf⟩ := exists_computes_leafSize_eq (iterBlockCompose (threshold m (t' + 1)) k)
  rw [← hleaf, Nat.succ_sub_succ, mul_pow, mul_comm]
  exact F.mul_le_leafSize (fun a ha => (hF a).trans (hA a ha))
    (fun b hb => (hF b).trans (hB b hb)) hAne hs₁ hs₀

/-- **Unconditional iterated threshold formula-depth lower bound.** -/
theorem clog_pow_mul_le_formulaDepth_iterBlockCompose_threshold {m t : ℕ} (ht1 : 1 ≤ t)
    (htm : t ≤ m) (k : ℕ) :
    Nat.clog 2 ((t * (m + 1 - t)) ^ k) ≤ formulaDepth (iterBlockCompose (threshold m t) k) :=
  clog_le_formulaDepth_of_le_leafSize fun _ hF =>
    (pow_mul_le_formulaSize_iterBlockCompose_threshold ht1 htm k).trans (formulaSize_le hF)

/-- **Unconditional iterated odd-majority formula-size lower bound.** In particular, for `r = 1`
(`majority 3` on `3 ^ k` bits), `4 ^ k ≤ formulaSize (iterBlockCompose (majority 3) k)`. -/
theorem pow_sq_le_formulaSize_iterBlockCompose_majority (r k : ℕ) :
    ((r + 1) ^ 2) ^ k ≤ formulaSize (iterBlockCompose (majority (2 * r + 1)) k) := by
  have hmaj : majority (2 * r + 1) = threshold (2 * r + 1) (r + 1) := by
    unfold majority
    congr 1
    omega
  rw [hmaj]
  have h := pow_mul_le_formulaSize_iterBlockCompose_threshold (m := 2 * r + 1) (t := r + 1)
    (by omega) (by omega) k
  have heq : (r + 1) * (2 * r + 1 + 1 - (r + 1)) = (r + 1) ^ 2 := by
    have : 2 * r + 1 + 1 - (r + 1) = r + 1 := by omega
    rw [this, sq]
  simpa only [heq] using h

/-- **Unconditional iterated odd-majority formula-depth lower bound.** In particular, for `r = 1`,
`2 * k ≤ formulaDepth (iterBlockCompose (majority 3) k)`. -/
theorem clog_pow_sq_le_formulaDepth_iterBlockCompose_majority (r k : ℕ) :
    Nat.clog 2 (((r + 1) ^ 2) ^ k) ≤ formulaDepth (iterBlockCompose (majority (2 * r + 1)) k) :=
  clog_le_formulaDepth_of_le_leafSize fun _ hF =>
    (pow_sq_le_formulaSize_iterBlockCompose_majority r k).trans (formulaSize_le hF)

end Boolean

end KhrapchenkoComposition

/-! ### Section 3: Unconditional Shannon counting bound for formula depth -/

namespace Boolean

/-- Every Boolean function exceeding the Shannon leaf-size threshold `2 ^ m < 3 * m * L(f)` has
De Morgan formula depth `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉`. -/
theorem le_formulaDepth_add_clog_of_two_pow_lt {m : ℕ} {f : BooleanFunction m}
    (hf : 2 ^ m < 3 * m * formulaSize f) :
    m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by
  have hlt : 2 ^ m < 2 ^ (Nat.clog 2 (3 * m) + formulaDepth f) := by
    rw [pow_add]
    calc 2 ^ m < 3 * m * formulaSize f := hf
      _ ≤ 2 ^ Nat.clog 2 (3 * m) * 2 ^ formulaDepth f :=
          Nat.mul_le_mul (Nat.le_pow_clog one_lt_two (3 * m))
            (formulaSize_le_two_pow_formulaDepth f)
  have hmlt := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
  omega

/-- **Shannon's counting bound for De Morgan formula depth.** For all sufficiently large `m`, some
Boolean function `f : BooleanFunction m` has `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉`. -/
theorem exists_hard_function_formulaDepth :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ f : BooleanFunction m, m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨max B 1, fun m hm => ?_⟩
  obtain ⟨f, hf⟩ := hB m ((le_max_left B 1).trans hm)
  exact ⟨f, le_formulaDepth_add_clog_of_two_pow_lt hf⟩

/-- Any Boolean function with positive De Morgan formula depth is surjective (non-constant). -/
theorem surjective_of_pos_formulaDepth {m : ℕ} {f : BooleanFunction m} (hd : 0 < formulaDepth f) :
    Surjective f := by
  intro b
  by_contra hnone
  push Not at hnone
  have hconst : (Formula.const (!b) : Formula signature m).Computes interpretation f := fun x => by
    have hx : f x ≠ b := hnone x
    cases b <;> cases hfx : f x <;>
      simp_all only [Formula.eval_const, Bool.not_false, Bool.not_true, ne_eq, not_true_eq_false]
  have hle : formulaDepth f ≤ 0 :=
    (formulaDepth_le hconst).trans (by simp only [Formula.const, Formula.depthWith_gate,
      binaryCost_const, Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, add_zero, le_rfl])
  omega

end Boolean

/-! ### Section 4: Explicit polynomial-time iterated truth-table evaluator (`krwLang ∈ P`) -/

namespace Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-- Interpret a `2 ^ m`-bit truth table `T` as a Boolean function on `m` bits via
most-significant-first binary indexing (`BitString.binaryValue`). -/
@[expose] def tableFn (m : ℕ) (T : BitString (2 ^ m)) : BooleanFunction m :=
  fun u => T ⟨binaryValue (List.ofFn u), by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)⟩

/-- Encode a Boolean function `f : BooleanFunction m` as its `2 ^ m`-bit truth table. -/
@[expose] def tableOfFn {m : ℕ} (f : BooleanFunction m) : BitString (2 ^ m) :=
  fun idx => f (ofList m (binaryWord m idx.val))

/-- Evaluating the encoded truth table `tableOfFn f` recovers `f` on every input. -/
@[simp] theorem tableFn_tableOfFn {m : ℕ} (f : BooleanFunction m) (u : BitString m) :
    tableFn m (tableOfFn f) u = f u := by
  dsimp only [tableFn, tableOfFn]
  congr 1
  have hlt : binaryValue (List.ofFn u) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hlen : (binaryWord m (binaryValue (List.ofFn u))).length = (List.ofFn u).length := by
    rw [length_binaryWord hlt, List.length_ofFn]
  have hword : binaryWord m (binaryValue (List.ofFn u)) = List.ofFn u :=
    binaryValue_injective_of_length_eq hlen (binaryValue_binaryWord m _)
  rw [hword, ofList_ofFn]

/-- Block arity `m(n) = ⌊log₂(n / 2)⌋` of the explicit KRW iterated-composition language at input
length `n`. -/
@[expose] def krwBlockSize (n : ℕ) : ℕ :=
  Nat.log 2 (n / 2)

/-- Iteration depth `k(n) = ⌊m(n) / (⌈log₂ m(n)⌉ + 1)⌋` of the explicit KRW iterated-composition
language at input length `n`. -/
@[expose] def krwDepthParam (n : ℕ) : ℕ :=
  krwBlockSize n / (Nat.clog 2 (krwBlockSize n) + 1)

/-- For every `n ≥ 2`, the truth table (`2 ^ m` bits) and input vector (`m ^ k` bits) fit inside
an `n`-bit input string. -/
theorem krwInputBound_le {n : ℕ} (hn : 2 ≤ n) :
    2 ^ krwBlockSize n + krwBlockSize n ^ krwDepthParam n ≤ n := by
  set m := krwBlockSize n
  set k := krwDepthParam n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hk0 : k = 0 := by
      change m / (Nat.clog 2 m + 1) = 0
      rw [hm0, Nat.zero_div]
    rw [hm0, hk0]
    omega
  · have hhalf : 2 ^ m ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow : m ^ k ≤ n / 2 := by
      have hmle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
      have hmul : Nat.clog 2 m * k ≤ m := by
        calc Nat.clog 2 m * k ≤ (Nat.clog 2 m + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ _)
          _ ≤ m := Nat.mul_div_le m (Nat.clog 2 m + 1)
      calc m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left hmle k
        _ = 2 ^ (Nat.clog 2 m * k) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hmul
        _ ≤ n / 2 := hhalf
    omega

/-- Slice `n` of the explicit KRW iterated truth-table composition language: for `n ≥ 2`, reads a
`2 ^ m(n)`-bit truth table `T` followed by `m(n) ^ k(n)` input bits `x` (ignoring any remaining
padding bits) and evaluates `iterBlockCompose (tableFn m(n) T) k(n) x`; returns `false` for
`n < 2`. -/
@[expose] def krwSlice (n : ℕ) : BooleanFunction n :=
  if hn : 2 ≤ n then
    let m := krwBlockSize n
    let k := krwDepthParam n
    have hb : 2 ^ m + m ^ k ≤ n := krwInputBound_le hn
    fun w =>
      let T : BitString (2 ^ m) := fun i => w ⟨i.val, by omega⟩
      let x : BitString (m ^ k) := fun i => w ⟨2 ^ m + i.val, by omega⟩
      iterBlockCompose (tableFn m T) k x
  else
    fun _ => false

/-- The explicit KRW iterated truth-table composition language `Language.ofSlices krwSlice`. -/
@[expose] def krwLang : Language Bool :=
  Language.ofSlices krwSlice

/-- **Unconditional restriction lower bound.** Fixing the truth-table prefix of `krwSlice n` to
`tableOfFn f` and padding bits to `false` embeds `iterBlockCompose f (krwDepthParam n)` without
increasing De Morgan formula depth. -/
theorem formulaDepth_iterBlockCompose_le_krwSlice {n : ℕ} (hn : 2 ≤ n)
    (f : BooleanFunction (krwBlockSize n)) :
    formulaDepth (iterBlockCompose f (krwDepthParam n)) ≤ formulaDepth (krwSlice n) := by
  let m := krwBlockSize n
  let k := krwDepthParam n
  have hb : 2 ^ m + m ^ k ≤ n := krwInputBound_le hn
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth (krwSlice n)
  let s : Fin n → Formula signature (m ^ k) := fun i =>
    if h1 : i.val < 2 ^ m then Formula.const (tableOfFn f ⟨i.val, h1⟩)
    else if h2 : i.val < 2 ^ m + m ^ k then Formula.input ⟨i.val - 2 ^ m, by omega⟩
    else Formula.const false
  have hcomp : (F.bind s).Computes interpretation (iterBlockCompose f k) := by
    intro x
    rw [Formula.eval_bind, hF]
    simp only [krwSlice, hn, ↓reduceDIte]
    have hT : (fun i : Fin (2 ^ m) => (s ⟨i.val, by omega⟩).eval interpretation x) =
        tableOfFn f := by
      funext i
      dsimp only [s]
      simp only [i.isLt, ↓reduceDIte, Formula.eval_const]
      rfl
    have hx : (fun i : Fin (m ^ k) => (s ⟨2 ^ m + i.val, by omega⟩).eval interpretation x) = x := by
      funext i
      dsimp only [s]
      have h1 : ¬ (2 ^ m + i.val < 2 ^ m) := by omega
      have h2 : 2 ^ m + i.val < 2 ^ m + m ^ k := by omega
      simp only [h1, ↓reduceDIte, h2, Formula.eval_input, Nat.add_sub_cancel_left]
    have hfn : tableFn m (fun i : Fin (2 ^ m) => (s ⟨i.val, by omega⟩).eval interpretation x) = f :=
      funext fun u => by rw [hT, tableFn_tableOfFn]
    rw [hfn, hx]
  have hs0 : ∀ i : Fin n, (s i).depthWith binaryCost = 0 := by
    intro i
    dsimp only [s]
    split_ifs <;> simp only [Formula.const, Formula.depthWith_gate, binaryCost_const,
      Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, add_zero, Formula.depthWith_input]
  exact (formulaDepth_le hcomp).trans
    ((Formula.depthWith_bind_le (c := 0) (fun i => (hs0 i).le) F).trans_eq hdF)

/-- One bottom-up block-evaluation layer on raw bit lists. -/
private def krwListStep (m : ℕ) (table cur : List Bool) : List Bool :=
  (listRows (cur.length / m) m cur).map fun row =>
    (table[boundedBinaryValue table.length row]?).getD false

private theorem length_krwListStep_le (m : ℕ) (table cur : List Bool) :
    (krwListStep m table cur).length ≤ cur.length := by
  simp only [krwListStep, List.length_map, length_listRows]
  exact Nat.div_le_self _ _

private theorem length_iterate_krwListStep_le (m : ℕ) (table cur : List Bool) :
    ∀ i : ℕ, ((krwListStep m table)^[i] cur).length ≤ cur.length
  | 0 => le_rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (length_krwListStep_le m table _).trans (length_iterate_krwListStep_le m table cur i)

private theorem krwListStep_ofFn {m j : ℕ} (hm : 0 < m) (T : BitString (2 ^ m))
    (x : BitString (m ^ (j + 1))) :
    krwListStep m (List.ofFn T) (List.ofFn x) =
      List.ofFn fun i : Fin (m ^ j) => tableFn m T (block x i) := by
  let x' : BitString (m ^ j * m) := x
  change krwListStep m (List.ofFn T) (List.ofFn x') =
    List.ofFn fun i : Fin (m ^ j) => tableFn m T (block x' i)
  dsimp only [krwListStep]
  have hdiv : (List.ofFn x').length / m = m ^ j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [hdiv, listRows_ofFn (k := m ^ j) (m := m) x', List.map_ofFn]
  congr 1
  funext i
  dsimp only [Function.comp_def, tableFn]
  have hlt : binaryValue (List.ofFn (block x' i)) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (block x' i))
  have hbd : boundedBinaryValue (List.ofFn T).length (List.ofFn (block x' i)) =
      binaryValue (List.ofFn (block x' i)) := by
    rw [boundedBinaryValue_eq, List.length_ofFn, Nat.min_eq_right hlt.le]
  have hlt' : binaryValue (List.ofFn (block x' i)) < (List.ofFn T).length := by
    rw [List.length_ofFn]
    exact hlt
  rw [hbd, List.getElem?_eq_getElem hlt', Option.getD_some, List.getElem_ofFn]

private theorem iterate_krwListStep_ofFn {m : ℕ} (T : BitString (2 ^ m)) :
    ∀ (k : ℕ), (0 < k → 0 < m) → ∀ (x : BitString (m ^ k)),
      (krwListStep m (List.ofFn T))^[k] (List.ofFn x) =
        [iterBlockCompose (tableFn m T) k x]
  | 0, _, x => by
      simp only [Function.iterate_zero, id_eq, iterBlockCompose_zero]
      exact List.ext_getElem (by simp only [List.length_ofFn, pow_zero, List.length_singleton])
        fun i hi _ => by
          have hi0 : i = 0 := by
            simp only [List.length_ofFn, pow_zero] at hi
            omega
          subst hi0
          rfl
  | k + 1, hm, x => by
      have hmpos : 0 < m := hm (Nat.succ_pos k)
      rw [Function.iterate_succ_apply, krwListStep_ofFn hmpos T x]
      exact iterate_krwListStep_ofFn T k (fun _ => hmpos) _

private theorem krwSlice_ofList (w : List Bool) :
    krwSlice w.length (ofList w.length w) =
      let m := krwBlockSize w.length
      let k := krwDepthParam w.length
      let tbl := w.take (2 ^ m)
      let inp := (w.drop (2 ^ m)).take (m ^ k)
      if 2 ≤ w.length then
        (((krwListStep m tbl)^[k] inp)[0]?).getD false
      else false := by
  dsimp only
  by_cases hn : 2 ≤ w.length
  · simp only [krwSlice, hn, ↓reduceDIte, ↓reduceIte]
    set m := krwBlockSize w.length
    set k := krwDepthParam w.length
    have hb : 2 ^ m + m ^ k ≤ w.length := krwInputBound_le hn
    let T : BitString (2 ^ m) := fun i => ofList w.length w ⟨i.val, by omega⟩
    let x : BitString (m ^ k) := fun i => ofList w.length w ⟨2 ^ m + i.val, by omega⟩
    have hT : w.take (2 ^ m) = List.ofFn T := List.ext_getElem
      (by
        simp only [List.length_take, List.length_ofFn]
        omega)
      fun i hi _ => by
        simp only [List.length_take] at hi
        simp only [List.getElem_take, List.getElem_ofFn, T, ofList,
          List.getD_eq_getElem _ _ (by omega : i < w.length)]
    have hx : (w.drop (2 ^ m)).take (m ^ k) = List.ofFn x := List.ext_getElem
      (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega)
      fun i hi _ => by
        simp only [List.length_take, List.length_drop] at hi
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, x, ofList,
          List.getD_eq_getElem _ _ (by omega : 2 ^ m + i < w.length)]
    have hkm : 0 < k → 0 < m := by
      intro hk
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      have hk0 : k = 0 := by
        change m / (Nat.clog 2 m + 1) = 0
        rw [hm_eq0, Nat.zero_div]
      omega
    rw [hT, hx, iterate_krwListStep_ofFn T k hkm x]
    rfl
  · simp only [krwSlice, hn, ↓reduceDIte, ↓reduceIte]

@[local fun_prop]
private theorem computableInPolyTime_krwBlockSize :
    ComputableInPolyTime (fun w : List Bool => krwBlockSize w.length) encBits encUnary := by
  polytime [krwBlockSize]

@[local fun_prop]
private theorem computableInPolyTime_krwDepthParam :
    ComputableInPolyTime (fun w : List Bool => krwDepthParam w.length) encBits encUnary := by
  polytime [krwDepthParam, krwBlockSize]

@[local fun_prop]
private theorem computableInPolyTime_krwTwoPow :
    ComputableInPolyTime (fun w : List Bool => 2 ^ krwBlockSize w.length) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (bound := fun w => w.length + 1)
    (by polytime) (by polytime) fun w => by
      rcases lt_or_ge w.length 2 with hlt | hge
      · have hm0 : krwBlockSize w.length = 0 := by
          simp only [krwBlockSize, show w.length / 2 = 0 by omega, Nat.log_zero_right]
        rw [hm0]
        omega
      · have hbd := krwInputBound_le hge
        omega

@[local fun_prop]
private theorem computableInPolyTime_krwMPow :
    ComputableInPolyTime
      (fun w : List Bool => krwBlockSize w.length ^ krwDepthParam w.length) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (bound := fun w => w.length + 1)
    (by polytime) (by polytime) fun w => by
      rcases lt_or_ge w.length 2 with hlt | hge
      · have hm0 : krwBlockSize w.length = 0 := by
          simp only [krwBlockSize, show w.length / 2 = 0 by omega, Nat.log_zero_right]
        have hk0 : krwDepthParam w.length = 0 := by
          simp only [krwDepthParam, hm0, Nat.zero_div]
        rw [hm0, hk0]
        omega
      · have hbd := krwInputBound_le hge
        have h0 : 0 ≤ 2 ^ krwBlockSize w.length := Nat.zero_le _
        omega

private theorem computableInPolyTime_krwListStep :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => krwListStep p.fst.fst p.fst.snd p.snd)
      (encProd (encProd encUnary encBits) encBits) encBits := by
  let encStepIn : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hrows : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => listRows (p.snd.length / p.fst.fst) p.fst.fst p.snd)
      encStepIn (encList encBits) :=
    ComputableInPolyTime.bitsCompleteRowsWithInput (by polytime) (by polytime)
  have hlookup : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        (q.fst.fst.snd[boundedBinaryValue q.fst.fst.snd.length q.snd]?).getD false)
      (encProd encStepIn encBits) encBool := by polytime
  exact ComputableInPolyTime.mapToBitsWithInput hrows hlookup

private theorem computableInPolyTime_krwIter :
    ComputableInPolyTime
      (fun w : List Bool =>
        (krwListStep (krwBlockSize w.length)
          (w.take (2 ^ krwBlockSize w.length)))^[krwDepthParam w.length]
          ((w.drop (2 ^ krwBlockSize w.length)).take
            (krwBlockSize w.length ^ krwDepthParam w.length)))
      encBits encBits :=
  ComputableInPolyTime.iterateWith
    (par := fun w : List Bool => (krwBlockSize w.length, w.take (2 ^ krwBlockSize w.length)))
    (init := fun w => (w.drop (2 ^ krwBlockSize w.length)).take
      (krwBlockSize w.length ^ krwDepthParam w.length))
    (step := fun p cur => krwListStep p.fst p.snd cur)
    (by polytime) computableInPolyTime_krwDepthParam (by polytime) computableInPolyTime_krwListStep
    (bound := fun w => w.length)
    (by simpa only [encBits_apply] using ComputableInPolyTime.length_bits.polyBounded)
    fun w i _ => by
      have hdrop : (w.drop (2 ^ krwBlockSize w.length)).length ≤ w.length := by
        rw [List.length_drop]
        exact Nat.sub_le _ _
      have htake : ((w.drop (2 ^ krwBlockSize w.length)).take
          (krwBlockSize w.length ^ krwDepthParam w.length)).length ≤
          (w.drop (2 ^ krwBlockSize w.length)).length := by
        rw [List.length_take]
        exact Nat.min_le_right _ _
      simpa only [encBits_apply] using
        (length_iterate_krwListStep_le _ _ _ i).trans (htake.trans hdrop)

/-- **Machine-checked polynomial-time uniformity (`krwLang ∈ P`).** The explicit iterated
truth-table composition language `krwLang` is decided in polynomial time on canonical multi-tape
Turing machines (`Cslib.Complexity.P encBits`). -/
theorem krwLang_mem_P : (krwLang : Set (List Bool)) ∈ P encBits := by
  refine ofSlices_mem_P ?_
  have _ := computableInPolyTime_krwIter
  have heq : (fun w : List Bool => krwSlice w.length (ofList w.length w)) = fun w =>
      if 2 ≤ w.length then
        (((krwListStep (krwBlockSize w.length)
            (w.take (2 ^ krwBlockSize w.length)))^[krwDepthParam w.length]
          ((w.drop (2 ^ krwBlockSize w.length)).take
            (krwBlockSize w.length ^ krwDepthParam w.length)))[0]?).getD false
      else false := funext fun w => krwSlice_ofList w
  rw [heq]
  polytime

end Boolean

/-! ### Section 5: The KRW conjecture and conditional separation `P ⊄ NC¹` -/

namespace Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-- **The Karchmer–Raz–Wigderson (KRW) formula-depth composition conjecture**
[KarchmerRazWigderson1995]: there is an absolute additive constant `c` such that for all
non-constant (`Function.Surjective`) Boolean functions `f` and `g`,
`formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c`.

Surjectivity is required so that constant outer functions (for which `f ⋄ g` is constant and has
depth `0`) are excluded. This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def KRWConjecture : Prop :=
  ∃ c : ℕ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    Surjective f → Surjective g →
    formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c

/-- **Weak (multiplicative-slack) KRW composition conjecture** [KarchmerRazWigderson1995]:
there exist `ε > 0` and `c : ℝ` such that for all non-constant (`Function.Surjective`) Boolean
functions `f` and `g`,
`formulaDepth f + ε * formulaDepth g ≤ formulaDepth (f ⋄ g) + c`.

This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    Surjective f → Surjective g →
    (formulaDepth f : ℝ) + ε * (formulaDepth g : ℝ) ≤ (formulaDepth (f ⋄ g) : ℝ) + c

/-- The additive KRW conjecture implies the weak (multiplicative-slack) KRW conjecture (`ε = 1`). -/
theorem KRWConjecture.toWeak (h : KRWConjecture) : WeakKRWConjecture := by
  obtain ⟨c, hc⟩ := h
  refine ⟨1, one_pos, (c : ℝ), fun f g hf hg => ?_⟩
  cast_linarith [hc f g hf hg]

private theorem iterBlockCompose_depth_ge_of_weakStep {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) {ε c : ℝ}
    (hstep : ∀ {m' k' : ℕ} (f' : BooleanFunction m') (g' : BooleanFunction k'),
      Surjective f' → Surjective g' →
      (formulaDepth f' : ℝ) + ε * (formulaDepth g' : ℝ) ≤ (formulaDepth (f' ⋄ g') : ℝ) + c) :
    ∀ j : ℕ, (j : ℝ) * (ε * (formulaDepth f : ℝ) - c) ≤
      (formulaDepth (iterBlockCompose f (j + 1)) : ℝ)
  | 0 => by
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  | j + 1 => by
      have ih := iterBlockCompose_depth_ge_of_weakStep hf hstep j
      have h1 := hstep (iterBlockCompose f (j + 1)) f
        (surjective_iterBlockCompose hf (j + 1)) hf
      have hdeq : formulaDepth (iterBlockCompose f (j + 2)) =
          formulaDepth (iterBlockCompose f (j + 1) ⋄ f) := rfl
      have hdist : ((j : ℝ) + 1) * (ε * (formulaDepth f : ℝ) - c) =
          (j : ℝ) * (ε * (formulaDepth f : ℝ) - c) + (ε * (formulaDepth f : ℝ) - c) := by ring
      rw [hdeq]
      cast_linarith [ih, h1, hdist]

private theorem sq_le_two_pow_of_four_le : ∀ {t : ℕ}, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction d with
  | zero => decide
  | succ d ih =>
      have h1 : (d + 1 + 4) ^ 2 ≤ 2 * (d + 4) ^ 2 := by
        have hgap : (d + 1 + 4) ^ 2 + (d ^ 2 + 6 * d + 7) = 2 * (d + 4) ^ 2 := by ring
        omega
      calc (d + 1 + 4) ^ 2 ≤ 2 * (d + 4) ^ 2 := h1
        _ ≤ 2 * 2 ^ (d + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (d + 1 + 4) := by ring

/-- Exact parameter evaluation of `krwBlockSize`, `krwDepthParam`, and `Nat.log 2` at the
doubly-exponential length `n = 2 ^ (2 ^ t + 1)` for `t ≥ 5`. -/
theorem krw_params_two_pow {t : ℕ} (ht5 : 5 ≤ t) :
    2 ≤ 2 ^ (2 ^ t + 1) ∧ krwBlockSize (2 ^ (2 ^ t + 1)) = 2 ^ t ∧
      t - 1 ≤ krwDepthParam (2 ^ (2 ^ t + 1)) ∧ Nat.log 2 (2 ^ (2 ^ t + 1)) = 2 ^ t + 1 := by
  have hn2 : 2 ≤ 2 ^ (2 ^ t + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hhalf : 2 ^ (2 ^ t + 1) / 2 = 2 ^ (2 ^ t) := by
    rw [pow_succ, Nat.mul_div_cancel _ two_pos]
  have hm_eq : krwBlockSize (2 ^ (2 ^ t + 1)) = 2 ^ t := by
    rw [krwBlockSize, hhalf, Nat.log_pow one_lt_two]
  have hclog_eq : Nat.clog 2 (krwBlockSize (2 ^ (2 ^ t + 1))) = t := by
    rw [hm_eq, Nat.clog_pow 2 t one_lt_two]
  have hk_ge : t - 1 ≤ krwDepthParam (2 ^ (2 ^ t + 1)) := by
    rw [krwDepthParam, hclog_eq, hm_eq]
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    have hsq := sq_le_two_pow_of_four_le (by omega : 4 ≤ t)
    have hmul : (t - 1) * (t + 1) ≤ t ^ 2 := by
      have hgap : (t - 1) * (t + 1) + 1 = t ^ 2 := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
        rw [hs, Nat.add_sub_cancel]
        ring
      omega
    exact hmul.trans hsq
  exact ⟨hn2, hm_eq, hk_ge, Nat.log_pow one_lt_two (2 ^ t + 1)⟩

/-- From Shannon's formula-depth counting bound, for `t ≥ 5` and `2 ^ t ≥ M₀`, there is a
surjective Boolean function on `2 ^ t` bits with De Morgan formula depth at least `2 ^ t / 2`. -/
theorem exists_hard_surjective_two_pow {M₀ t : ℕ}
    (hM₀ : ∀ m ≥ M₀, ∃ f : BooleanFunction m, m ≤ formulaDepth f + Nat.clog 2 (3 * m))
    (ht5 : 5 ≤ t) (htM₀ : M₀ ≤ 2 ^ t) :
    ∃ f : BooleanFunction (2 ^ t), Surjective f ∧ (2 ^ t : ℝ) / 2 ≤ (formulaDepth f : ℝ) := by
  obtain ⟨f, hf⟩ := hM₀ (2 ^ t) htM₀
  have hclog3 : Nat.clog 2 (3 * 2 ^ t) ≤ t + 2 :=
    Nat.clog_le_of_le_pow (by
      rw [pow_add]
      norm_num
      linarith [Nat.one_le_two_pow (n := t)])
  have ht_half : 2 * (t + 2) ≤ 2 ^ t := by
    have hsq := sq_le_two_pow_of_four_le (by omega : 4 ≤ t)
    nlinarith
  have h2_nat : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hfd_nat : 2 ^ (t - 1) ≤ formulaDepth f := by omega
  refine ⟨f, surjective_of_pos_formulaDepth (lt_of_lt_of_le Nat.one_le_two_pow hfd_nat), ?_⟩
  cast_linarith [hfd_nat, h2_nat]

/-- Real-arithmetic step combining the KRW margin `ε * df - c ≥ (ε / 4) * 2 ^ t` with
`k' * (ε / 4) > 2 * C` to beat `C * (2 ^ t + 2)`. -/
private theorem krw_scale_strict_lt {C t k' d_sl : ℕ} {ε c df : ℝ}
    (hε : 0 < ε) (ht1 : 1 ≤ t) (hfd : (2 ^ t : ℝ) / 2 ≤ df)
    (hc : c ≤ (ε / 4) * (2 ^ t : ℝ)) (hcoeff : 2 * (C : ℝ) < (k' : ℝ) * (ε / 4))
    (hd : (k' : ℝ) * (ε * df - c) ≤ (d_sl : ℝ)) :
    C * (2 ^ t + 1 + 1) < d_sl := by
  have hmargin : (ε / 4) * (2 ^ t : ℝ) ≤ ε * df - c := by
    have h1 : ε * ((2 ^ t : ℝ) / 2) ≤ ε * df := mul_le_mul_of_nonneg_left hfd hε.le
    linarith
  have h2t_ge2 : (2 : ℝ) ≤ (2 ^ t : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ t from Nat.le_self_pow (by omega) 2)
  have hstrict : (C : ℝ) * ((2 ^ t : ℝ) + 2) < (d_sl : ℝ) := by
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc (C : ℝ) * ((2 ^ t : ℝ) + 2)
        ≤ (C : ℝ) * (2 * (2 ^ t : ℝ)) := by nlinarith
      _ = (2 * (C : ℝ)) * (2 ^ t : ℝ) := by ring
      _ < ((k' : ℝ) * (ε / 4)) * (2 ^ t : ℝ) := mul_lt_mul_of_pos_right hcoeff (by positivity)
      _ = (k' : ℝ) * ((ε / 4) * (2 ^ t : ℝ)) := by ring
      _ ≤ (k' : ℝ) * (ε * df - c) := mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg _)
      _ ≤ (d_sl : ℝ) := hd
  have hcast : ((C * (2 ^ t + 1 + 1) : ℕ) : ℝ) < (d_sl : ℝ) := by cast_linarith [hstrict]
  exact_mod_cast hcast

/-- Conditional super-logarithmic De Morgan formula depth of `krwSlice` assuming
`WeakKRWConjecture` [KarchmerRazWigderson1995]. -/
theorem exists_mul_log_lt_formulaDepth_krwSlice_of_weakKRW (hkrw : WeakKRWConjecture) (C : ℕ) :
    ∃ n : ℕ, C * (Nat.log 2 n + 1) < formulaDepth (krwSlice n) := by
  obtain ⟨ε, hε, c, hstep⟩ := hkrw
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  obtain ⟨t₁, ht₁⟩ := exists_nat_gt ((4 * max c 0) / ε)
  obtain ⟨t₂, ht₂⟩ := exists_nat_gt ((8 * (C : ℝ)) / ε)
  set t := max (max 5 M₀) (max (t₁ + 2) (t₂ + 3))
  have ht5 : 5 ≤ t := (le_max_left 5 M₀).trans (le_max_left _ _)
  have htM₀ : M₀ ≤ 2 ^ t :=
    ((le_max_right 5 M₀).trans (le_max_left _ _)).trans (Nat.le_of_lt t.lt_two_pow_self)
  let n := 2 ^ (2 ^ t + 1)
  obtain ⟨hn2, hm_eq, hk_ge, hlogn⟩ := krw_params_two_pow ht5
  have hk_ge' : t - 1 ≤ krwDepthParam n := hk_ge
  obtain ⟨f₀, hfsurj₀, hfd_real₀⟩ := exists_hard_surjective_two_pow hM₀ ht5 htM₀
  obtain ⟨f, hfsurj, hfd_real⟩ :
      ∃ f : BooleanFunction (krwBlockSize n),
        Surjective f ∧ (2 ^ t : ℝ) / 2 ≤ (formulaDepth f : ℝ) :=
    hm_eq.symm ▸ ⟨f₀, hfsurj₀, hfd_real₀⟩
  have hk_pos : 1 ≤ krwDepthParam n := by omega
  have hiter := iterBlockCompose_depth_ge_of_weakStep hfsurj hstep (krwDepthParam n - 1)
  rw [Nat.sub_add_cancel hk_pos] at hiter
  have hrest : (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) ≤
      (formulaDepth (krwSlice n) : ℝ) := by
    exact_mod_cast formulaDepth_iterBlockCompose_le_krwSlice hn2 f
  have hc_le : c ≤ (ε / 4) * (2 ^ t : ℝ) := by
    have ht1_le : (t₁ : ℝ) ≤ (2 ^ t : ℝ) := by
      have : t₁ ≤ 2 ^ t :=
        ((Nat.le_add_right t₁ 2).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
          (Nat.le_of_lt t.lt_two_pow_self)
      exact_mod_cast this
    have hmul : 4 * max c 0 < (t₁ : ℝ) * ε := (div_lt_iff₀ hε).1 ht₁
    have hmul2 : ε * (t₁ : ℝ) ≤ ε * (2 ^ t : ℝ) := mul_le_mul_of_nonneg_left ht1_le hε.le
    linarith [le_max_left c 0]
  have hcoeff : 2 * (C : ℝ) < ((krwDepthParam n - 1 : ℕ) : ℝ) * (ε / 4) := by
    have hk_real : (t₂ : ℝ) ≤ ((krwDepthParam n - 1 : ℕ) : ℝ) := by
      have ht2' : t₂ + 3 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast (by omega : t₂ ≤ krwDepthParam n - 1)
    have hmul : 8 * (C : ℝ) < (t₂ : ℝ) * ε := (div_lt_iff₀ hε).1 ht₂
    have hmul2 : ε * (t₂ : ℝ) ≤ ε * ((krwDepthParam n - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hk_real hε.le
    linarith
  refine ⟨n, ?_⟩
  rw [hlogn]
  exact krw_scale_strict_lt hε (by omega) hfd_real hc_le hcoeff (hiter.trans hrest)

/-- **Conditional non-membership `krwLang ∉ NC¹`** (non-uniform `NC 1`) assuming
`WeakKRWConjecture` [KarchmerRazWigderson1995]. -/
theorem krwLang_notMem_NC_one_of_weakKRW (hkrw : WeakKRWConjecture) : krwLang ∉ NC 1 := by
  intro hmem
  obtain ⟨C, hC⟩ := mem_NC_one_iff_formulaDepth_le.1 hmem
  obtain ⟨n, hn⟩ := exists_mul_log_lt_formulaDepth_krwSlice_of_weakKRW hkrw C
  have hle : formulaDepth (krwSlice n) ≤ C * (Nat.log 2 n + 1) := by
    simpa only [krwLang, Language.slice_ofSlices] using hC n
  omega

/-- **Conditional separation `P ⊄ NC¹` from `WeakKRWConjecture`** [KarchmerRazWigderson1995]:
assuming the weak KRW formula-depth composition conjecture for surjective Boolean functions,
`krwLang` lies in `P encBits` (multi-tape TM polynomial time) and outside non-uniform `NC 1`. -/
theorem exists_mem_P_notMem_NC_one_of_weakKRW (hkrw : WeakKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨krwLang, krwLang_mem_P, krwLang_notMem_NC_one_of_weakKRW hkrw⟩

/-- **Conditional separation `P ⊄ NC¹` from `KRWConjecture`** [KarchmerRazWigderson1995]. -/
theorem exists_mem_P_notMem_NC_one_of_KRW (hkrw : KRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  exists_mem_P_notMem_NC_one_of_weakKRW hkrw.toWeak

end Boolean

end Circuits

end Cslib
