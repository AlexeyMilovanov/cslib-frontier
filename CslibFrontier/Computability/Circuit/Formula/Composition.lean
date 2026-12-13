/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Block composition of Boolean functions and formulas

The *block composition* of an outer function `f : BooleanFunction m` and an inner function
`g : BooleanFunction k` is `f ⋄ g : BooleanFunction (m * k)`, which partitions its `m * k` input
bits into `m` consecutive blocks of `k` bits via `Cslib.BitString.block` and evaluates
`f (fun i => g (BitString.block x i))` [KarchmerRazWigderson1995], [Jukna2012].

At the syntactic level, `Formula.blockCompose F G` substitutes into each input leaf `i` of `F` a
copy of `G` renamed to block `i` via `finProdFinEquiv`. This preserves monotonicity
(`BooleanFunction.monotone_blockCompose`), computes `f ⋄ g` (`Formula.Computes.blockCompose`),
multiplies leaf sizes (`Formula.leafSize_blockCompose`), adds weighted depths up to an upper bound
(`Formula.depthWith_blockCompose_le`) that is exact whenever `F` has no nullary gates
(`Formula.depthWith_blockCompose_of_noNullary`), and yields the unconditional composition upper
bounds for De Morgan formula depth (`Boolean.formulaDepth_blockCompose_le`), De Morgan formula leaf
size (`Boolean.formulaSize_blockCompose_le`), and monotone formula depth
(`Monotone.eformulaDepth_blockCompose_le`).

**Scope note.** This module proves unconditional composition infrastructure and upper bounds only.
The Karchmer–Raz–Wigderson conjecture asserting a super-logarithmic lower bound on the formula
depth of iterated or composed functions remains open and is not claimed here.

## Main definitions

* `Cslib.BooleanFunction.blockCompose` (scoped notation `f ⋄ g`): block composition of Boolean
  functions.
* `Cslib.Circuits.Formula.blockCompose`: block substitution of a formula into each input leaf of an
  outer formula over any signature.
* `Cslib.Circuits.Formula.NoNullary`: predicate that a formula contains no nullary operation gates.

## Main results

* `Cslib.BooleanFunction.monotone_blockCompose`: block composition preserves monotonicity.
* `Cslib.Circuits.Formula.eval_blockCompose`, `Cslib.Circuits.Formula.Computes.blockCompose`:
  evaluation and computation of block-composed formulas.
* `Cslib.Circuits.Formula.leafSize_blockCompose`, `Cslib.Circuits.Formula.cost_blockCompose`,
  `Cslib.Circuits.Formula.size_blockCompose`: exact leaf-size and operation-cost laws.
* `Cslib.Circuits.Formula.depthWith_bind_le`,
  `Cslib.Circuits.Formula.depthWith_blockCompose_le`,
  `Cslib.Circuits.Formula.depthWith_blockCompose_of_noNullary`,
  `Cslib.Circuits.Formula.NoNullary.blockCompose`: substitution and block-composition weighted-depth
  upper bounds, exactness without nullary gates, and closure of `NoNullary` under block
  composition.
* `Cslib.Circuits.Boolean.formulaDepth_blockCompose_le`,
  `Cslib.Circuits.Boolean.formulaSize_blockCompose_le`,
  `Cslib.Circuits.Monotone.eformulaDepth_blockCompose_le`: unconditional depth and size upper
  bounds for De Morgan and monotone formulas.

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib

namespace BooleanFunction

/-- Block composition of an outer Boolean function `f` on `m` bits and an inner Boolean function
`g` on `k` bits, evaluated by partitioning `BitString (m * k)` into `m` blocks of `k` bits via
`BitString.block`. -/
@[expose] def blockCompose {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    BooleanFunction (m * k) :=
  fun x => f fun i => g (BitString.block x i)

/-- Notation `f ⋄ g` for `BooleanFunction.blockCompose f g`. -/
scoped[Cslib.Circuits] infixr:80 " ⋄ " => Cslib.BooleanFunction.blockCompose

/-- Evaluating `blockCompose f g` on `x` evaluates `f` on the block-wise outputs of `g`. -/
@[simp] theorem blockCompose_apply {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k)
    (x : BitString (m * k)) : (blockCompose f g) x = f fun i => g (BitString.block x i) :=
  rfl

/-- Block composition of two monotone Boolean functions is monotone. -/
theorem monotone_blockCompose {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    (hf : Monotone f) (hg : Monotone g) : Monotone (blockCompose f g) := by
  intro x y hxy
  refine hf fun i => hg fun j => ?_
  exact hxy (finProdFinEquiv (i, j))

end BooleanFunction

namespace Circuits

open BooleanFunction

namespace Formula

universe v

variable {σ : Signature.{v}} {U : Type*} {n m k : ℕ}

/-- Renaming the inputs of a formula preserves its weighted depth. -/
@[simp] theorem depthWith_rename (cost : σ.Op → ℕ) (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).depthWith cost = F.depthWith cost := by
  induction F with
  | input => rfl
  | gate op args ih =>
    simp only [rename, gate_bind, depthWith_gate] at ih ⊢
    simp only [ih]

/-- Renaming the inputs of a formula preserves its depth. -/
@[simp] theorem depth_rename (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).depth = F.depth := by
  simpa only [depthWith_one] using depthWith_rename 1 f F

/-- Renaming the inputs of a formula preserves its operation-node count. -/
@[simp] theorem size_rename (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).size = F.size := by
  simpa only [cost_one] using cost_rename (fun _ => 1) f F

/-- Block composition of formulas: substitute into each input leaf `i` of `F` a copy of `G`
reading block `i` of `Fin (m * k)` via `finProdFinEquiv`. -/
def blockCompose (F : Formula σ m) (G : Formula σ k) : Formula σ (m * k) :=
  F.bind fun i => G.rename fun j => finProdFinEquiv (i, j)

/-- Block-composing an input leaf `input i` with `G` yields `G` renamed to block `i`. -/
@[simp] theorem blockCompose_input (i : Fin m) (G : Formula σ k) :
    (input i : Formula σ m).blockCompose G = G.rename fun j => finProdFinEquiv (i, j) := by
  simp only [blockCompose, input_bind]

/-- Block-composing an operation node block-composes each of its arguments. -/
@[simp] theorem blockCompose_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ m)
    (G : Formula σ k) :
    (gate op args).blockCompose G = gate op fun a => (args a).blockCompose G := by
  simp only [blockCompose, gate_bind]

/-- Evaluating `F.blockCompose G` at `x` evaluates `F` on the block-wise evaluations of `G`. -/
@[simp] theorem eval_blockCompose (I : Interpretation σ U) (F : Formula σ m) (G : Formula σ k)
    (x : Fin (m * k) → U) :
    (F.blockCompose G).eval I x = F.eval I fun i => G.eval I (BitString.block x i) := by
  simp only [blockCompose, eval_bind, eval_rename]
  rfl

/-- Block-composing formulas computing `f` and `g` computes `f ⋄ g`. -/
theorem Computes.blockCompose {I : Interpretation σ Bool} {F : Formula σ m} {G : Formula σ k}
    {f : BooleanFunction m} {g : BooleanFunction k} (hF : F.Computes I f)
    (hG : G.Computes I g) : (F.blockCompose G).Computes I (f ⋄ g) := fun x => by
  rw [eval_blockCompose, blockCompose_apply, hF]
  congr 1 with i : 1
  exact hG (BitString.block x i)

/-- The leaf size of `F.blockCompose G` is the product of the leaf sizes of `F` and `G`. -/
@[simp] theorem leafSize_blockCompose (F : Formula σ m) (G : Formula σ k) :
    (F.blockCompose G).leafSize = F.leafSize * G.leafSize := by
  induction F with
  | input => simp only [blockCompose_input, leafSize_rename, leafSize_input, Nat.one_mul]
  | gate op args ih =>
    simp only [blockCompose_gate, leafSize_gate, ih, Finset.sum_mul]

/-- The operation weight `cost weight` of `F.blockCompose G` adds `F.leafSize * G.cost weight` to
`F.cost weight`. -/
@[simp] theorem cost_blockCompose (weight : σ.Op → ℕ) (F : Formula σ m) (G : Formula σ k) :
    (F.blockCompose G).cost weight = F.cost weight + F.leafSize * G.cost weight := by
  induction F with
  | input =>
    simp only [blockCompose_input, cost_rename, cost_input, leafSize_input, Nat.zero_add,
      Nat.one_mul]
  | gate op args ih =>
    simp only [blockCompose_gate, cost_gate, leafSize_gate, ih, Finset.sum_add_distrib,
      Finset.sum_mul]
    omega

/-- The operation-node count of `F.blockCompose G` is `F.size + F.leafSize * G.size`. -/
@[simp] theorem size_blockCompose (F : Formula σ m) (G : Formula σ k) :
    (F.blockCompose G).size = F.size + F.leafSize * G.size := by
  simpa only [cost_one] using cost_blockCompose (fun _ => 1) F G

/-- Substituting formulas of weighted depth at most `c` for the inputs raises the weighted depth by
at most `c`. -/
theorem depthWith_bind_le {cost : σ.Op → ℕ} {s : Fin n → Formula σ m} {c : ℕ}
    (hs : ∀ i, (s i).depthWith cost ≤ c) (F : Formula σ n) :
    (F.bind s).depthWith cost ≤ F.depthWith cost + c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [gate_bind, depthWith_gate, depthWith_gate]
    have : (Finset.univ.sup fun j => ((args j).bind s).depthWith cost) ≤
        (Finset.univ.sup fun j => (args j).depthWith cost) + c :=
      Finset.sup_le fun j _ => (ih j).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j)) c)
    omega

/-- Block composition increases weighted depth by at most the inner formula's weighted depth. -/
theorem depthWith_blockCompose_le (cost : σ.Op → ℕ) (F : Formula σ m) (G : Formula σ k) :
    (F.blockCompose G).depthWith cost ≤ F.depthWith cost + G.depthWith cost :=
  depthWith_bind_le (fun _ => by simp) F

/-- Block composition increases unweighted formula depth by at most `G.depth`. -/
theorem depth_blockCompose_le (F : Formula σ m) (G : Formula σ k) :
    (F.blockCompose G).depth ≤ F.depth + G.depth := by
  simpa only [depthWith_one] using depthWith_blockCompose_le 1 F G

/-- A formula has no nullary gates (`σ.Arity op = 0`), so every root-to-leaf branch reaches an
input leaf. -/
@[expose] def NoNullary : Formula σ n → Prop
  | input _ => True
  | gate op args => 0 < σ.Arity op ∧ ∀ j, (args j).NoNullary

/-- Substituting formulas with no nullary gates preserves `NoNullary`. -/
theorem NoNullary.bind {F : Formula σ n} (hF : F.NoNullary) {s : Fin n → Formula σ m}
    (hs : ∀ i, (s i).NoNullary) : (F.bind s).NoNullary := by
  induction F with
  | input i => exact hs i
  | gate op args ih => exact ⟨hF.1, fun j => ih j (hF.2 j)⟩

/-- Renaming inputs preserves `NoNullary`. -/
theorem NoNullary.rename {F : Formula σ n} (hF : F.NoNullary) (f : Fin n → Fin m) :
    (F.rename f).NoNullary :=
  hF.bind fun _ => trivial

/-- Block composition preserves `NoNullary`. -/
theorem NoNullary.blockCompose {F : Formula σ m} (hF : F.NoNullary) {G : Formula σ k}
    (hG : G.NoNullary) : (F.blockCompose G).NoNullary :=
  hF.bind fun _ => hG.rename _

/-- When the outer formula has no nullary gates, block composition adds weighted depths
exactly. -/
theorem depthWith_blockCompose_of_noNullary (cost : σ.Op → ℕ) {F : Formula σ m}
    (hF : F.NoNullary) (G : Formula σ k) :
    (F.blockCompose G).depthWith cost = F.depthWith cost + G.depthWith cost := by
  induction F with
  | input =>
    simp only [blockCompose_input, depthWith_rename, depthWith_input, Nat.zero_add]
  | gate op args ih =>
    obtain ⟨har, hargs⟩ := hF
    rw [blockCompose_gate, depthWith_gate, depthWith_gate]
    have hne : (Finset.univ : Finset (Fin (σ.Arity op))).Nonempty := ⟨⟨0, har⟩, Finset.mem_univ _⟩
    have hsup : (Finset.univ.sup fun j => ((args j).blockCompose G).depthWith cost) =
        (Finset.univ.sup fun j => (args j).depthWith cost) + G.depthWith cost := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun j _ => ?_
        rw [ih j (hargs j)]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j)) _
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup _ hne fun j => (args j).depthWith cost
        rw [hj₀, ← ih j₀ (hargs j₀)]
        exact Finset.le_sup
          (f := fun j => ((args j).blockCompose G).depthWith cost) (Finset.mem_univ j₀)
    rw [hsup]
    omega

end Formula

namespace Boolean

/-- **De Morgan formula-depth composition upper bound.** For any Boolean functions `f` and `g`,
the De Morgan formula depth of `f ⋄ g` (with negations and constants free) is at most
`formulaDepth f + formulaDepth g`. -/
theorem formulaDepth_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    formulaDepth (f ⋄ g) ≤ formulaDepth f + formulaDepth g := by
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth f
  obtain ⟨G, hG, hdG⟩ := exists_computes_depthWith_eq_formulaDepth g
  refine (formulaDepth_le (hF.blockCompose hG)).trans ?_
  exact (Formula.depthWith_blockCompose_le binaryCost F G).trans_eq (by rw [hdF, hdG])

/-- **De Morgan formula leaf-size composition upper bound.** For any Boolean functions `f` and `g`,
the De Morgan formula leaf size of `f ⋄ g` is at most `formulaSize f * formulaSize g`. -/
theorem formulaSize_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    formulaSize (f ⋄ g) ≤ formulaSize f * formulaSize g := by
  obtain ⟨F, hF, hsF⟩ := exists_computes_leafSize_eq f
  obtain ⟨G, hG, hsG⟩ := exists_computes_leafSize_eq g
  exact (formulaSize_le (hF.blockCompose hG)).trans_eq
    (by rw [Formula.leafSize_blockCompose, hsF, hsG])

end Boolean

namespace Monotone

/-- **Monotone formula-depth composition upper bound.** For any Boolean functions `f` and `g`,
the extended monotone formula depth of `f ⋄ g` is at most `eformulaDepth f + eformulaDepth g`
(holding trivially when either side is `⊤`). -/
theorem eformulaDepth_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    eformulaDepth (f ⋄ g) ≤ eformulaDepth f + eformulaDepth g := by
  by_cases hf : ∃ F : Formula signature m, F.Computes interpretation f
  · by_cases hg : ∃ G : Formula signature k, G.Computes interpretation g
    · obtain ⟨F, hF, hdF⟩ := Formula.exists_depthWith_eq_minDepthWith (cost := binaryCost) hf
      obtain ⟨G, hG, hdG⟩ := Formula.exists_depthWith_eq_minDepthWith (cost := binaryCost) hg
      refine (Formula.minDepthWith_le (hF.blockCompose hG)).trans ?_
      change (Formula.depthWith binaryCost (F.blockCompose G) : ℕ∞) ≤
        Formula.minDepthWith interpretation binaryCost f +
          Formula.minDepthWith interpretation binaryCost g
      rw [← hdF, ← hdG]
      exact_mod_cast Formula.depthWith_blockCompose_le binaryCost F G
    · have htop : eformulaDepth g = ⊤ := not_ne_iff.1 (Formula.minDepthWith_ne_top_iff.not.2 hg)
      rw [htop, add_top]
      exact le_top
  · have htop : eformulaDepth f = ⊤ := not_ne_iff.1 (Formula.minDepthWith_ne_top_iff.not.2 hf)
    rw [htop, top_add]
    exact le_top

end Monotone

end Circuits

end Cslib
