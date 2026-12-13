/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.ModelTheory.Graph
import CslibFrontier.Logics.FirstOrder.Locality.BoundedDegree
import CslibFrontier.Logics.FirstOrder.Locality.Sharp
import CslibFrontier.Logics.FirstOrder.Operator.TransitiveClosure.Expressiveness
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# First-order locality, reachability, sharp thresholds, and bounded-degree BNDP tests

Consolidated tests for Hanf/Gaifman locality, reachability inexpressibility,
sharp locality thresholds, and bounded-degree locality / BNDP.
-/

set_option linter.privateModule false

/-! ## Hanf and Gaifman locality: checked instances -/
namespace Cslib.Tests.FOLocality

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

/-! ### Balls of a simple graph -/

/-- In the Gaifman graph of a simple graph, the ball of radius `r` around `c` is the graph ball. -/
example {V : Type*} (G : SimpleGraph V) (c x : V) (r : ℕ) :
    (letI := G.structure; x ∈ ball Language.graph (fun _ : Fin 1 => c) r) ↔ G.edist c x ≤ r := by
  let := G.structure
  rw [mem_ball_const, gaifmanGraph_structure]

/-! ### The 8-cycle and two disjoint 4-cycles -/

/-- The 8-cycle on `Fin 8`. -/
def cycle8 : SimpleGraph (Fin 8) where
  Adj x y := (x.val + 1) % 8 = y.val ∨ (y.val + 1) % 8 = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> omega⟩

instance : DecidableRel cycle8.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.val + 1) % 8 = y.val ∨ (y.val + 1) % 8 = x.val))

/-- Two disjoint 4-cycles on `Bool × Fin 4`. -/
def twoCycle4 : SimpleGraph (Bool × Fin 4) where
  Adj x y := x.1 = y.1 ∧ ((x.2.val + 1) % 4 = y.2.val ∨ (y.2.val + 1) % 4 = x.2.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by rcases h.2 with h | h <;> omega⟩

instance : DecidableRel twoCycle4.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧
    ((x.2.val + 1) % 4 = y.2.val ∨ (y.2.val + 1) % 4 = x.2.val)))

section Cycles

/-- `cycle8` as a structure of the language of graphs. -/
local instance : Language.graph.Structure (Fin 8) := cycle8.structure

/-- `twoCycle4` as a structure of the language of graphs. -/
local instance : Language.graph.Structure (Bool × Fin 4) := twoCycle4.structure

theorem mem_ball_one_cycle8 {c x : Fin 8} :
    x ∈ ball Language.graph (fun _ : Fin 1 => c) 1 ↔ cycle8.Adj c x ∨ c = x := by
  rw [mem_ball_const, Nat.cast_one, ← SimpleGraph.edist_le_one_iff_adj_or_eq]
  exact Iff.of_eq (congrArg (· ≤ 1) (congrArg (fun G : SimpleGraph (Fin 8) => G.edist c x)
    (gaifmanGraph_structure cycle8)))

theorem mem_ball_one_twoCycle4 {c x : Bool × Fin 4} :
    x ∈ ball Language.graph (fun _ : Fin 1 => c) 1 ↔ twoCycle4.Adj c x ∨ c = x := by
  rw [mem_ball_const, Nat.cast_one, ← SimpleGraph.edist_le_one_iff_adj_or_eq]
  exact Iff.of_eq (congrArg (· ≤ 1)
    (congrArg (fun G : SimpleGraph (Bool × Fin 4) => G.edist c x)
      (gaifmanGraph_structure twoCycle4)))

/-- Vertex `v` of the 8-cycle goes to vertex `v mod 4` of the first 4-cycle if `v < 4`, of the
second otherwise. -/
def e8 : Fin 8 ≃ Bool × Fin 4 where
  toFun v := (decide (4 ≤ v.val), ⟨v.val % 4, by omega⟩)
  invFun p := ⟨p.2.val + if p.1 then 4 else 0, by split <;> omega⟩
  left_inv := by decide
  right_inv := by decide

/-- The local isomorphism at `c`: reduce modulo `4`, in the copy of `c`. -/
def hAt (c : Fin 8) (x : Fin 8) : Bool × Fin 4 := (decide (4 ≤ c.val), ⟨x.val % 4, by omega⟩)

/-- Every vertex of the 8-cycle has the same radius-`1` neighborhood as its image. -/
theorem nbhdIso_cycle8 (c : Fin 8) :
    NbhdIso Language.graph 1 (fun _ : Fin 1 => c) (fun _ : Fin 1 => e8 c) := by
  refine (IsNbhdIso.nbhdIso (h := hAt c) ⟨⟨?_, ?_, ?_⟩, fun _ => ?_, ?_⟩)
  · intro x hx
    rw [mem_ball_one_cycle8] at hx
    rw [mem_ball_one_twoCycle4]
    revert c x
    decide
  · intro x hx y hy hxy
    rw [mem_ball_one_cycle8] at hx hy
    revert c x y
    decide
  · intro y hy
    rw [mem_ball_one_twoCycle4] at hy
    simp only [Set.mem_image, mem_ball_one_cycle8]
    revert c y
    decide
  · revert c
    decide
  · intro l R t ht
    cases R
    simp only [mem_ball_one_cycle8] at ht
    change twoCycle4.Adj (hAt c (t 0)) (hAt c (t 1)) ↔ cycle8.Adj (t 0) (t 1)
    have key : ∀ c x y : Fin 8, (cycle8.Adj c x ∨ c = x) → (cycle8.Adj c y ∨ c = y) →
        (twoCycle4.Adj (hAt c x) (hAt c y) ↔ cycle8.Adj x y) := by decide
    exact key c (t 0) (t 1) (ht 0) (ht 1)

/-- **Hanf locality applied**: the 8-cycle and two disjoint 4-cycles satisfy the same sentences of
quantifier rank at most `1`. -/
example {φ : Language.graph.Sentence} (hφ : quantifierRank φ ≤ 1) :
    Fin 8 ⊨ φ ↔ (Bool × Fin 4) ⊨ φ :=
  realize_sentence_iff_of_nbhdIso (n := 1) e8 nbhdIso_cycle8 hφ

/-- The two graphs are not isomorphic: two disjoint 4-cycles contain a 4-cycle, and the 8-cycle
does not. -/
example : IsEmpty (cycle8 ≃g twoCycle4) := by
  refine ⟨fun f => ?_⟩
  have h8 : ∀ x y : Fin 8, cycle8.Adj x y → ∀ z, cycle8.Adj y z → ∀ w, cycle8.Adj z w →
      cycle8.Adj w x → x ≠ z → y = w := by decide
  have := h8 _ _ (f.symm.map_adj_iff.2 (by decide : twoCycle4.Adj (false, 0) (false, 1))) _
    (f.symm.map_adj_iff.2 (by decide : twoCycle4.Adj (false, 1) (false, 2))) _
    (f.symm.map_adj_iff.2 (by decide : twoCycle4.Adj (false, 2) (false, 3)))
    (f.symm.map_adj_iff.2 (by decide : twoCycle4.Adj (false, 3) (false, 0)))
    (fun h => absurd (f.symm.injective h) (by decide))
  exact absurd (f.symm.injective this) (by decide)

end Cycles

/-! ### The nonempty hypothesis -/

/-- A language with a single nullary relation symbol. -/
def nullaryLang : Language := ⟨fun _ => Empty, fun | 0 => Unit | _ + 1 => Empty⟩

/-- On `Empty` the nullary relation holds. -/
local instance : nullaryLang.Structure Empty where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun _ _ => True

/-- On `PEmpty` the nullary relation fails. -/
local instance : nullaryLang.Structure PEmpty.{1} where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun _ _ => False

/-- The relation symbol. -/
def nullaryRel : nullaryLang.Relations 0 := ()

/-- Two empty structures are Hanf-equivalent at every radius. -/
example (d : ℕ) :
    HanfEquiv nullaryLang d (default : Fin 0 → Empty) (default : Fin 0 → PEmpty) :=
  hanfEquiv_iff.2 ⟨Equiv.equivPEmpty Empty, fun c => c.elim⟩

/-- They differ on the nullary relation, so Duplicator loses the `0`-round game. -/
example :
    ¬ DuplicatorWins nullaryLang 0 (default : Fin 0 → Empty) (default : Fin 0 → PEmpty) := by
  intro h
  have := (duplicatorWins_zero.1 h).relMap_iff nullaryRel Fin.elim0
  exact this.1 trivial

end Cslib.Tests.FOLocality

/-! ## Transitive closure and reachability by Gaifman locality: checked instances -/
namespace Cslib.Tests.FOLocalityReachability

open FirstOrder Language Structure SimpleGraph
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Locality

/-! ### Quantifier rank `1` -/

/-- No formula of quantifier rank at most `1` defines `≤` on the successor relation on `19`
points. -/
example {φ : Language.graph.Formula (Fin 2)} (hφ : quantifierRank φ ≤ 1) :
    ¬ ∀ a b : Fin 19, (letI := relStructure (M := Fin 19) (· ⋖ ·); φ.Realize ![a, b]) ↔
      Relation.ReflTransGen (· ⋖ ·) a b := by
  intro h
  have := card_le_of_realize_iff_reflTransGen h
  have h3 : 3 ^ (quantifierRank φ + 1) ≤ 9 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega) : _ ≤ 3 ^ 2).trans_eq (by norm_num)
  omega

/-- No formula of quantifier rank at most `1` defines `<` on the successor relation on `19`
points. -/
example {φ : Language.graph.Formula (Fin 2)} (hφ : quantifierRank φ ≤ 1) :
    ¬ ∀ a b : Fin 19, (letI := relStructure (M := Fin 19) (· ⋖ ·); φ.Realize ![a, b]) ↔
      Relation.TransGen (· ⋖ ·) a b := by
  intro h
  have := card_le_of_realize_iff_transGen h
  have h3 : 3 ^ (quantifierRank φ + 1) ≤ 9 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega) : _ ≤ 3 ^ 2).trans_eq (by norm_num)
  omega

/-- No formula of quantifier rank at most `1` defines reachability in `P_11 ⊕ P_11`. -/
example {φ : Language.graph.Formula (Fin 2)} (hφ : quantifierRank φ ≤ 1) :
    ¬ ∀ x y : Fin 11 ⊕ Fin 11, (letI := (pathGraph 11 ⊕g pathGraph 11).structure;
      φ.Realize ![x, y]) ↔ (pathGraph 11 ⊕g pathGraph 11).Reachable x y := by
  intro h
  have := card_le_of_realize_iff_reachable_pathGraph h
  have h3 : 3 ^ (quantifierRank φ + 1) ≤ 9 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega) : _ ≤ 3 ^ 2).trans_eq (by norm_num)
  omega

/-! ### Small chains -/

/-- On the successor relation, `distLE 0` says `x = y ∨ x ⋖ y`. -/
theorem realize_distLE_zero_covBy {N : ℕ} (a b : Fin N) :
    (letI := relStructure (M := Fin N) (· ⋖ ·); (distLE 0).Realize ![a, b]) ↔ a = b ∨ a ⋖ b := by
  let := relStructure (M := Fin N) (· ⋖ ·)
  rw [realize_distLE_zero, relMap_relStructure]

/-- On `Fin 2` the rank-`0` formula `x = y ∨ E(x, y)` defines `≤`. -/
example : ∀ a b : Fin 2, (letI := relStructure (M := Fin 2) (· ⋖ ·); (distLE 0).Realize ![a, b]) ↔
    Relation.ReflTransGen (· ⋖ ·) a b := by
  intro a b
  rw [realize_distLE_zero_covBy, ← le_iff_reflTransGen_covBy]
  fin_cases a <;> fin_cases b <;> simp [Fin.covBy_iff]

/-- On `Fin 3` it does not: `0 ≤ 2`, but `0 ≠ 2` and `0` is not covered by `2`. -/
example : ¬ ∀ a b : Fin 3, (letI := relStructure (M := Fin 3) (· ⋖ ·);
    (distLE 0).Realize ![a, b]) ↔ Relation.ReflTransGen (· ⋖ ·) a b := by
  intro h
  have := (h 0 2).2 (le_iff_reflTransGen_covBy.1 (by decide))
  rw [realize_distLE_zero_covBy] at this
  simp [Fin.covBy_iff] at this

/-! ### Distance formulas -/

/-- The ends of `P_5` satisfy `distLE 2`: their distance `4` is at most `2 ^ 2`. -/
example : letI := (pathGraph 5).structure; (distLE 2).Realize ![(0 : Fin 5), 4] := by
  rw [realize_distLE, edist_pathGraph]
  norm_num

/-- The ends of `P_5` do not satisfy `distLE 1`: their distance `4` exceeds `2 ^ 1`. -/
example : ¬ (letI := (pathGraph 5).structure; (distLE 1).Realize ![(0 : Fin 5), 4]) := by
  rw [realize_distLE, edist_pathGraph]
  norm_num

/-! ### The exponential radius -/

/-- The rank-`3` formula `distLE 3` separates two pairs with isomorphic radius-`3`
neighborhoods. -/
example : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (a b : Fin 2 → V),
    (letI := G.structure; NbhdIso Language.graph 3 a b) ∧
    (letI := G.structure; (distLE 3).Realize a) ∧ ¬ (letI := G.structure; (distLE 3).Realize b) :=
  exists_nbhdIso_realize_distLE 2

/-- Libkin's Gaifman radius satisfies the hypothesis of `two_pow_le_of_gaifman_radius`, so the
hypothesis is not vacuous, and the lower bound follows. -/
example (k : ℕ) : 2 ^ k ≤ (3 ^ (k + 1 + 1) - 1) / 2 :=
  two_pow_le_of_gaifman_radius (ρ := fun n => (3 ^ (n + 1) - 1) / 2)
    (fun _ _ _ G _ _ _ hφ hab => by
      let := G.structure
      exact hab.formula_realize_iff hφ) k

/-! ### FO(TC) -/

/-- The FO(TC) closure formula defines `≤` on every successor relation `(Fin N, ⋖)`. -/
example : ∃ φ : Operator.Formula Language.graph TC.shape [] (Fin 2),
    φ.wellFormed TC.policy = true ∧ ∀ (N : ℕ) (a b : Fin N),
      (letI := relStructure (M := Fin N) (· ⋖ ·);
        φ.Realize TC.interpretation ScopedEnv.empty ![a, b]) ↔ a ≤ b := by
  obtain ⟨φ, hwf, hφ⟩ := TC.exists_formula_reflTransGen.{0}
  refine ⟨φ, hwf, fun N a b => ?_⟩
  let := relStructure (M := Fin N) (· ⋖ ·)
  have hR : (fun x y : Fin N => RelMap adj ![x, y]) = (· ⋖ ·) :=
    funext₂ fun x y => propext (relMap_relStructure _ x y)
  rw [hφ, hR, le_iff_reflTransGen_covBy]

end Cslib.Tests.FOLocalityReachability

/-! ## Exact Hanf and Gaifman locality ranks: checked instances -/
namespace Cslib.Tests.FOLocalitySharp

open FirstOrder Language Structure SimpleGraph
open Cslib.Logic.FO Cslib.Logic.FO.Locality
open Cslib.Tests.FOLocality (cycle8 twoCycle4 e8 nbhdIso_cycle8 nullaryLang nullaryRel)

/-! ### `C_8` versus `C_4 ⊕ C_4`: agreement up to rank `2`, separation at rank `3` -/

section Cycles

/-- `cycle8` as a `Language.graph`-structure. -/
local instance instStructureCycle8 : Language.graph.Structure (Fin 8) := cycle8.structure

/-- `twoCycle4` as a `Language.graph`-structure. -/
local instance instStructureTwoCycle4 : Language.graph.Structure (Bool × Fin 4) :=
  twoCycle4.structure

/-- **Sharp Hanf locality at `n = 2`**: because `2 ^ (2 - 1) - 1 = 1`, the 8-cycle and two disjoint
4-cycles agree on every sentence of quantifier rank at most `2` (upgrading the rank-`1` bound in
`CslibFrontierTests.FOLocality`, where `(3 ^ 2 - 1) / 2 = 4` was out of reach). -/
example {φ : Language.graph.Sentence} (hφ : quantifierRank φ ≤ 2) :
    Fin 8 ⊨ φ ↔ (Bool × Fin 4) ⊨ φ :=
  realize_sentence_iff_of_nbhdIso_two_pow (n := 2) e8 nbhdIso_cycle8 hφ

/-- Duplicator wins the `2`-round Ehrenfeucht–Fraïssé game between `C_8` and `C_4 ⊕ C_4`. -/
example : DuplicatorWins Language.graph 2
    (default : Fin 0 → Fin 8) (default : Fin 0 → Bool × Fin 4) :=
  HanfEquiv.duplicatorWins_of_two_pow (n := 2)
    (hanfEquiv_zero_iff.2 ⟨e8, nbhdIso_cycle8⟩)

/-- `∃ x z, x ≠ z ∧ ∀ y, adj x y → adj z y`, a sentence of quantifier rank `3`. -/
def hasTwinVertices : Language.graph.Sentence :=
  ((Term.bdEqual (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))).not ⊓
    (adj.boundedFormula₂ (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3))) ⟹
      adj.boundedFormula₂ (Term.var (Sum.inr (1 : Fin 3)))
        (Term.var (Sum.inr (2 : Fin 3)))).all).ex.ex

theorem quantifierRank_hasTwinVertices : quantifierRank hasTwinVertices = 3 := by
  simp only [hasTwinVertices, Relations.boundedFormula₂, quantifierRank_ex, quantifierRank_inf,
    quantifierRank_not, quantifierRank_bdEqual, quantifierRank_all, quantifierRank_imp,
    quantifierRank_relations_boundedFormula]
  decide

theorem realize_hasTwinVertices {V : Type*} (G : SimpleGraph V) :
    (letI := G.structure; V ⊨ hasTwinVertices) ↔
      ∃ x z : V, x ≠ z ∧ ∀ y : V, G.Adj x y → G.Adj z y := by
  let := G.structure
  fo_simp [hasTwinVertices, Sentence.Realize, Formula.Realize]
  exact Iff.rfl

/-- `C_4 ⊕ C_4` satisfies `hasTwinVertices` (opposite corners of a 4-cycle share both neighbors). -/
example : (Bool × Fin 4) ⊨ hasTwinVertices :=
  (realize_hasTwinVertices twoCycle4).2 ⟨(false, 0), (false, 2), by decide, by decide⟩

/-- `C_8` refutes `hasTwinVertices`, so rank `2` cannot be improved to rank `3` at radius `1`. -/
example : ¬ (Fin 8 ⊨ hasTwinVertices) := by
  intro h
  have h8 : ¬ (∃ x z : Fin 8, x ≠ z ∧ ∀ y : Fin 8, cycle8.Adj x y → cycle8.Adj z y) := by decide
  exact h8 ((realize_hasTwinVertices cycle8).1 h)

/-- Consequently Duplicator loses the `3`-round EF game between `C_8` and `C_4 ⊕ C_4`. -/
example : ¬ DuplicatorWins Language.graph 3
    (default : Fin 0 → Fin 8) (default : Fin 0 → Bool × Fin 4) := by
  intro h
  have hiff : Fin 8 ⊨ hasTwinVertices ↔ (Bool × Fin 4) ⊨ hasTwinVertices :=
    h.realize_iff (φ := hasTwinVertices) quantifierRank_hasTwinVertices.le
  have htrue : (Bool × Fin 4) ⊨ hasTwinVertices :=
    (realize_hasTwinVertices twoCycle4).2 ⟨(false, 0), (false, 2), by decide, by decide⟩
  have h8 : ¬ (∃ x z : Fin 8, x ≠ z ∧ ∀ y : Fin 8, cycle8.Adj x y → cycle8.Adj z y) := by decide
  exact h8 ((realize_hasTwinVertices cycle8).1 (hiff.2 htrue))

end Cycles

/-! ### Hanf locality at `n = 1` uses radius `0` (`K_2` versus two isolated vertices) -/

section RankOneRadiusZero

/-- Any two simple graphs on the same vertex type have isomorphic radius-`0` singleton balls,
because simple graphs are irreflexive. -/
theorem nbhdIso_zero_of_simpleGraph {V : Type*} (G₁ G₂ : SimpleGraph V) (c : V) :
    @NbhdIso Language.graph V V G₁.structure G₂.structure 1 0 (fun _ => c) (fun _ => c) := by
  refine @IsNbhdIso.nbhdIso Language.graph V V G₁.structure G₂.structure 1 0
    (fun _ => c) (fun _ => c) id
    (@IsNbhdIso.mk Language.graph V V G₁.structure G₂.structure 1 0
      (fun _ => c) (fun _ => c) id ⟨fun u hu => ?_, fun _ _ _ _ h => h, fun v hv => ⟨v, ?_, rfl⟩⟩
      (fun _ => rfl) (fun {l} R t ht => ?_))
  · rw [@mem_ball_const Language.graph V G₁.structure, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff] at hu
    subst hu
    rw [@mem_ball_const Language.graph V G₂.structure]
    dsimp only [id_eq]
    rw [SimpleGraph.edist_self, Nat.cast_zero]
  · rw [@mem_ball_const Language.graph V G₂.structure, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff] at hv
    subst hv
    rw [@mem_ball_const Language.graph V G₁.structure, SimpleGraph.edist_self, Nat.cast_zero]
  · cases R
    have h0 := ht 0
    have h1 := ht 1
    rw [@mem_ball_const Language.graph V G₁.structure, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff] at h0 h1
    change G₂.Adj (t 0) (t 1) ↔ G₁.Adj (t 0) (t 1)
    rw [← h0, ← h1]
    exact iff_of_false (G₂.loopless.irrefl _) (G₁.loopless.irrefl _)

/-- `K_2` and the edgeless graph on `Fin 2` satisfy the same sentences of quantifier rank `≤ 1`,
since `2 ^ (1 - 1) - 1 = 0`. -/
example {φ : Language.graph.Sentence} (hφ : quantifierRank φ ≤ 1) :
    (letI := (⊤ : SimpleGraph (Fin 2)).structure; Fin 2 ⊨ φ) ↔
      (letI := (⊥ : SimpleGraph (Fin 2)).structure; Fin 2 ⊨ φ) :=
  @realize_sentence_iff_of_nbhdIso_two_pow Language.graph (Fin 2) (Fin 2)
    (⊤ : SimpleGraph (Fin 2)).structure (⊥ : SimpleGraph (Fin 2)).structure _ _ _ 1
    (Equiv.refl (Fin 2)) (nbhdIso_zero_of_simpleGraph ⊤ ⊥) φ hφ

/-- At quantifier rank `2`, `∃ x y, adj x y` separates `K_2` from the edgeless graph on `Fin 2`. -/
def hasEdgeSentence : Language.graph.Sentence :=
  (adj.boundedFormula₂ (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))).ex.ex

example : quantifierRank hasEdgeSentence = 2 ∧
    (letI := (⊤ : SimpleGraph (Fin 2)).structure; Fin 2 ⊨ hasEdgeSentence) ∧
    ¬ (letI := (⊥ : SimpleGraph (Fin 2)).structure; Fin 2 ⊨ hasEdgeSentence) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hasEdgeSentence, Relations.boundedFormula₂, quantifierRank_ex,
      quantifierRank_relations_boundedFormula]
  · let := (⊤ : SimpleGraph (Fin 2)).structure
    fo_simp [hasEdgeSentence, Sentence.Realize, Formula.Realize]
    change ∃ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y
    exact ⟨0, 1, by decide⟩
  · let := (⊥ : SimpleGraph (Fin 2)).structure
    fo_simp [hasEdgeSentence, Sentence.Realize, Formula.Realize]
    rintro ⟨x, y, hxy⟩
    exact hxy

end RankOneRadiusZero

/-! ### Sharp Gaifman locality on `P_6`: radius `1 = 2 ^ 1 - 1` suffices for quantifier rank `1` -/

section PathSix

/-- `pathGraph 6` as a `Language.graph`-structure. -/
local instance instStructurePath6 : Language.graph.Structure (Fin 6) := (pathGraph 6).structure

theorem mem_ball_one_path6 {c x : Fin 6} :
    x ∈ ball Language.graph (fun _ : Fin 1 => c) 1 ↔
      x.val ≤ c.val + 1 ∧ c.val ≤ x.val + 1 := by
  rw [mem_ball_const, gaifmanGraph_structure, edist_pathGraph, Nat.cast_le]
  omega

/-- Shift by `+2` maps the radius-`1` ball `{0, 1, 2}` around `1` isomorphically onto the
radius-`1` ball `{2, 3, 4}` around `3` in `P_6`. -/
theorem nbhdIso_path6_one_three :
    NbhdIso Language.graph 1 (fun _ : Fin 1 => (1 : Fin 6)) (fun _ : Fin 1 => (3 : Fin 6)) := by
  refine IsNbhdIso.nbhdIso (h := fun x : Fin 6 => ⟨min (x.val + 2) 5, by omega⟩)
    ⟨⟨?_, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro x hx
    rw [mem_ball_one_path6] at hx ⊢
    dsimp only; omega
  · intro x hx y hy hxy
    rw [mem_ball_one_path6] at hx hy
    have hv := congrArg Fin.val hxy
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro y hy
    rw [mem_ball_one_path6] at hy
    refine ⟨⟨y.val - 2, by omega⟩, ?_, Fin.ext ?_⟩
    · rw [mem_ball_one_path6]; dsimp only; omega
    · dsimp only; omega
  · intro l R t ht
    cases R
    have h0 := mem_ball_one_path6.1 (ht 0)
    have h1 := mem_ball_one_path6.1 (ht 1)
    change (pathGraph 6).Adj ⟨min ((t 0).val + 2) 5, _⟩ ⟨min ((t 1).val + 2) 5, _⟩ ↔
      (pathGraph 6).Adj (t 0) (t 1)
    simp only [pathGraph_adj]
    omega

/-- **Sharp Gaifman locality at `n = 1`**: vertices `1` and `3` of `P_6` satisfy the same formulas
of quantifier rank at most `1` (using radius `2 ^ 1 - 1 = 1` instead of `(3 ^ 2 - 1) / 2 = 4`). -/
example {φ : Language.graph.Formula (Fin 1)} (hφ : quantifierRank φ ≤ 1) :
    φ.Realize ![(1 : Fin 6)] ↔ φ.Realize ![(3 : Fin 6)] := by
  have h1 : (![(1 : Fin 6)] : Fin 1 → Fin 6) = fun _ => 1 := funext fun i => by fin_cases i; rfl
  have h3 : (![(3 : Fin 6)] : Fin 1 → Fin 6) = fun _ => 3 := funext fun i => by fin_cases i; rfl
  rw [h1, h3]
  exact nbhdIso_path6_one_three.formula_realize_iff_of_two_pow (n := 1) hφ

/-- No graph automorphism of `P_6` maps `1` to `3`, and the rank-`2` formula `hasLeafNeighbor`
(`∃ y, adj x y ∧ ∀ z, adj y z → z = x`) separates `1` from `3`. -/
def hasLeafNeighbor : Language.graph.Formula (Fin 1) :=
  (adj.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inr (0 : Fin 1))) ⊓
    (adj.boundedFormula₂ (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2))) ⟹
      Term.bdEqual (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inl 0))).all).ex

example : quantifierRank hasLeafNeighbor = 2 ∧
    hasLeafNeighbor.Realize ![(1 : Fin 6)] ∧
    ¬ hasLeafNeighbor.Realize ![(3 : Fin 6)] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hasLeafNeighbor, Relations.boundedFormula₂, quantifierRank_ex, quantifierRank_inf,
      quantifierRank_all, quantifierRank_imp, quantifierRank_relations_boundedFormula,
      quantifierRank_bdEqual]
    decide
  · fo_simp [hasLeafNeighbor, Formula.Realize]
    change ∃ y : Fin 6, (pathGraph 6).Adj 1 y ∧ ∀ z : Fin 6, (pathGraph 6).Adj y z → z = 1
    exact ⟨0, by decide, by decide⟩
  · fo_simp [hasLeafNeighbor, Formula.Realize]
    change ¬ ∃ y : Fin 6, (pathGraph 6).Adj 3 y ∧ ∀ z : Fin 6, (pathGraph 6).Adj y z → z = 3
    decide

end PathSix

/-! ### `loopReach` on a concrete 3-vertex directed chain with a terminal self-loop -/

/-- Directed chain `0 → 1 → 2` on `Fin 3` with a single self-loop at `2`. -/
def dirChain3Rel (x y : Fin 3) : Prop :=
  (x.val + 1 = y.val) ∨ (x = 2 ∧ y = 2)

section LoopReachChain

/-- `dirChain3Rel` as a `Language.graph`-structure on `Fin 3`. -/
local instance instStructureDirChain3 : Language.graph.Structure (Fin 3) :=
  relStructure dirChain3Rel

/-- `loopReach 0` holds at `2` (which has a self-loop) and fails at `1`. -/
example : (loopReach 0).Realize ![(2 : Fin 3)] ∧ ¬ (loopReach 0).Realize ![(1 : Fin 3)] := by
  simp only [realize_loopReach_zero, relMap_relStructure, dirChain3Rel]
  decide

/-- `loopReach 1` holds at `1` (distance `1 ≤ 2 ^ 1 - 1` to `2`) and fails at `0` (distance `2`). -/
example : (loopReach 1).Realize ![(1 : Fin 3)] ∧ ¬ (loopReach 1).Realize ![(0 : Fin 3)] := by
  simp only [realize_loopReach_succ, realize_distLE_zero, realize_loopReach_zero,
    relMap_relStructure, dirChain3Rel]
  decide

/-- `loopReach 2` holds at `0` (distance `2 ≤ 2 ^ 2 - 1 = 3` to `2`). -/
example : (loopReach 2).Realize ![(0 : Fin 3)] := by
  simp only [realize_loopReach_succ, realize_distLE_succ, realize_distLE_zero,
    realize_loopReach_zero, relMap_relStructure, dirChain3Rel]
  exact ⟨1, ⟨1, .inr (.inl rfl), .inl rfl⟩, 2, .inr (.inl rfl), .inr ⟨rfl, rfl⟩⟩

end LoopReachChain

/-! ### Concrete lower-bound witnesses and nonvacuity/minimality of the exact ranks -/

/-- At `n = 2` and `r = 2 < 2 ^ 2 - 1 = 3`, two vertices of a finite `Language.graph`-structure
have isomorphic radius-`2` neighborhoods yet `loopReach 2` separates them. -/
example : ∃ (M : Type) (_ : Finite M) (_ : Language.graph.Structure M) (a b : Fin 1 → M),
    NbhdIso Language.graph 2 a b ∧ (loopReach 2).Realize a ∧ ¬ (loopReach 2).Realize b :=
  exists_nbhdIso_realize_loopReach (n := 2) (r := 2) (by decide) (by decide)

/-- At `n = 3` and `d = 2 < 2 ^ (3 - 1) - 1 = 3`, two finite nonempty `Language.graph`-structures
are Hanf-equivalent at radius `2` yet disagree on a sentence of quantifier rank `3`. -/
example : ∃ (M N : Type) (_ : Finite M) (_ : Nonempty M)
    (_ : Language.graph.Structure M) (_ : Language.graph.Structure N)
    (σ : Language.graph.Sentence),
    quantifierRank σ = 3 ∧
    HanfEquiv Language.graph 2 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ∧
    M ⊨ σ ∧ ¬ (N ⊨ σ) :=
  exists_hanfEquiv_sentence_not_realize_iff (n := 3) (d := 2) (by decide) (by decide)

/-- Likewise for `1`-tuples at `n = 3` and `d = 2`. -/
example : ∃ (M N : Type) (_ : Finite M) (_ : Nonempty M)
    (_ : Language.graph.Structure M) (_ : Language.graph.Structure N)
    (a : Fin 1 → M) (b : Fin 1 → N) (φ : Language.graph.Formula (Fin 1)),
    quantifierRank φ = 3 ∧ HanfEquiv Language.graph 2 a b ∧ φ.Realize a ∧ ¬ φ.Realize b :=
  exists_hanfEquiv_formula_not_realize_iff (n := 3) (d := 2) (by decide) (by decide)

/-- **Exactness of `2 ^ n - 1` for Gaifman locality**: `fun n => 2 ^ n - 1` satisfies the Gaifman
locality hypothesis of `two_pow_sub_one_le_of_gaifman_radius` (confirming nonvacuity) and is
pointwise minimal among all functions with that property. -/
theorem isExactGaifmanRank :
    (∀ (n : ℕ) (M : Type) [Finite M] [Language.graph.Structure M]
      (a b : Fin 1 → M) (φ : Language.graph.Formula (Fin 1)),
      quantifierRank φ ≤ n → NbhdIso Language.graph (2 ^ n - 1) a b →
      (φ.Realize a ↔ φ.Realize b)) ∧
    ∀ ρ : ℕ → ℕ,
      (∀ (n : ℕ) (M : Type) [Finite M] [Language.graph.Structure M]
        (a b : Fin 1 → M) (φ : Language.graph.Formula (Fin 1)),
        quantifierRank φ ≤ n → NbhdIso Language.graph (ρ n) a b →
        (φ.Realize a ↔ φ.Realize b)) →
      ∀ n, 2 ^ n - 1 ≤ ρ n :=
  ⟨fun _ _ _ _ _ _ _ hφ hab => hab.formula_realize_iff_of_two_pow hφ,
    fun _ hρ => two_pow_sub_one_le_of_gaifman_radius hρ⟩

/-- **Exactness of `2 ^ (n - 1) - 1` for Hanf sentence locality**: `fun n => 2 ^ (n - 1) - 1`
satisfies the sentence Hanf-locality hypothesis of `two_pow_pred_sub_one_le_of_hanf_sentence_radius`
and is pointwise minimal among all functions with that property. -/
theorem isExactHanfSentenceRank :
    (∀ (n : ℕ) (M N : Type) [Finite M] [Nonempty M]
      [Language.graph.Structure M] [Language.graph.Structure N]
      (σ : Language.graph.Sentence), quantifierRank σ ≤ n →
      HanfEquiv Language.graph (2 ^ (n - 1) - 1) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
      (M ⊨ σ ↔ N ⊨ σ)) ∧
    ∀ ρ : ℕ → ℕ,
      (∀ (n : ℕ) (M N : Type) [Finite M] [Nonempty M]
        [Language.graph.Structure M] [Language.graph.Structure N]
        (σ : Language.graph.Sentence), quantifierRank σ ≤ n →
        HanfEquiv Language.graph (ρ n) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        (M ⊨ σ ↔ N ⊨ σ)) →
      ∀ n, 2 ^ (n - 1) - 1 ≤ ρ n :=
  ⟨fun _ _ _ _ _ _ _ σ hσ hMN => by
      obtain ⟨f, hf⟩ := hanfEquiv_zero_iff.1 hMN
      exact realize_sentence_iff_of_nbhdIso_two_pow f hf hσ,
    fun _ hρ => two_pow_pred_sub_one_le_of_hanf_sentence_radius hρ⟩

/-- **Exactness of `2 ^ (n - 1) - 1` for Hanf `1`-tuple locality**: `fun n => 2 ^ (n - 1) - 1`
satisfies the `1`-tuple Hanf-locality hypothesis of `two_pow_pred_sub_one_le_of_hanf_radius` and is
pointwise minimal among all functions with that property. -/
theorem isExactHanfTupleRank :
    (∀ (n : ℕ) (M N : Type) [Finite M] [Nonempty M]
      [Language.graph.Structure M] [Language.graph.Structure N]
      (a : Fin 1 → M) (b : Fin 1 → N) (φ : Language.graph.Formula (Fin 1)),
      quantifierRank φ ≤ n → HanfEquiv Language.graph (2 ^ (n - 1) - 1) a b →
      (φ.Realize a ↔ φ.Realize b)) ∧
    ∀ ρ : ℕ → ℕ,
      (∀ (n : ℕ) (M N : Type) [Finite M] [Nonempty M]
        [Language.graph.Structure M] [Language.graph.Structure N]
        (a : Fin 1 → M) (b : Fin 1 → N) (φ : Language.graph.Formula (Fin 1)),
        quantifierRank φ ≤ n → HanfEquiv Language.graph (ρ n) a b →
        (φ.Realize a ↔ φ.Realize b)) →
      ∀ n, 2 ^ (n - 1) - 1 ≤ ρ n :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hφ hab => hab.formula_realize_iff_of_two_pow hφ,
    fun _ hρ => two_pow_pred_sub_one_le_of_hanf_radius hρ⟩

/-! ### Negative control: `[Nonempty M]` cannot be dropped even at `n = 1` -/

section EmptyControl

/-- On `Empty` the nullary relation holds. -/
local instance instStructureEmpty : nullaryLang.Structure Empty where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun _ _ => True

/-- On `PEmpty` the nullary relation fails. -/
local instance instStructurePEmpty : nullaryLang.Structure PEmpty.{1} where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun _ _ => False

/-- Two empty structures disagreeing on a nullary relation satisfy `HanfEquiv` at radius
`2 ^ (1 - 1) - 1 = 0`, yet Duplicator loses the `1`-round EF game (`DuplicatorWins.mono` down to
round `0`), showing `[Nonempty M]` is required in `HanfEquiv.duplicatorWins_of_two_pow` for `n ≥ 1`
as well as `n = 0`. -/
example : HanfEquiv nullaryLang (2 ^ (1 - 1) - 1) (default : Fin 0 → Empty)
      (default : Fin 0 → PEmpty) ∧
    ¬ DuplicatorWins nullaryLang 1 (default : Fin 0 → Empty) (default : Fin 0 → PEmpty) := by
  refine ⟨hanfEquiv_iff.2 ⟨Equiv.equivPEmpty Empty, fun c => c.elim⟩, fun h => ?_⟩
  have h0 : DuplicatorWins nullaryLang 0 (default : Fin 0 → Empty) (default : Fin 0 → PEmpty) :=
    h.mono (Nat.zero_le 1)
  exact ((duplicatorWins_zero.1 h0).relMap_iff nullaryRel Fin.elim0).1 trivial

end EmptyControl

end Cslib.Tests.FOLocalitySharp

/-! ## Bounded-degree locality and BNDP: checked instances and counterexamples -/
namespace Cslib.Tests.FOLocalityBoundedDegree

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

/-! ### Directed paths and Lemma 4.15 degree bounds -/

private theorem covBy_unique {n : ℕ} {i : Fin 2} {a : Fin n} {t₁ t₂ : Fin 2 → Fin n}
    (ht₁ : t₁ 0 ⋖ t₁ 1) (hi₁ : t₁ i = a) (ht₂ : t₂ 0 ⋖ t₂ 1) (hi₂ : t₂ i = a) : t₁ = t₂ := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at ht₁ ht₂
  fin_cases i
  · have h0 : t₁ 0 = t₂ 0 := hi₁.trans hi₂.symm
    have h0' : (t₁ 0).val = (t₂ 0).val := congrArg Fin.val h0
    exact funext (Fin.forall_fin_two.2 ⟨h0, Fin.ext (by omega)⟩)
  · have h1 : t₁ 1 = t₂ 1 := hi₁.trans hi₂.symm
    have h1' : (t₁ 1).val = (t₂ 1).val := congrArg Fin.val h1
    exact funext (Fin.forall_fin_two.2 ⟨Fin.ext (by omega), h1⟩)

private theorem card_covBy_le_one {n : ℕ} {P : (Fin 2 → Fin n) → Prop}
    (hP : ∀ t, P t → t 0 ⋖ t 1) (i : Fin 2) (a : Fin n) :
    ENat.card {t : Fin 2 → Fin n // P t ∧ t i = a} ≤ 1 := by
  have : Subsingleton {t : Fin 2 → Fin n // P t ∧ t i = a} :=
    ⟨fun ⟨t₁, ht₁, hi₁⟩ ⟨t₂, ht₂, hi₂⟩ =>
      Subtype.ext (covBy_unique (hP t₁ ht₁) hi₁ (hP t₂ ht₂) hi₂)⟩
  exact (ENat.card_le_one_iff_subsingleton _).2 inferInstance

/-- Every directed successor path `(Fin n, ⋖)` has in-degree and out-degree at most `1`, i.e.,
belongs to `STRUCT_1[graph]`. -/
private theorem hasBoundedRelDegree_covBy (n : ℕ) :
    @HasBoundedRelDegree Language.graph 1 (Fin n) (relStructure (· ⋖ ·)) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  rintro _ ⟨_, ⟨⟩, i, a, rfl⟩
  refine card_covBy_le_one (fun t ht => ?_) i a
  have h : t = ![t 0, t 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h, relMap_relStructure] at ht
  exact ht

/-- On `(Fin 3, ⋖)`, relation degrees are at most `1`, yet vertex `1` has Gaifman-graph degree
at least `2` (neighbors `0` and `2`), witnessing that relation-degree and Gaifman-graph-degree
bounds differ by a vocabulary-dependent factor ([Libkin, Lemma 4.15][Libkin2004]). -/
example :
    @HasBoundedRelDegree Language.graph 1 (Fin 3) (relStructure (· ⋖ ·)) ∧
      ¬ @HasBoundedGaifmanDegree Language.graph 1 (Fin 3) (relStructure (· ⋖ ·)) := by
  refine ⟨hasBoundedRelDegree_covBy 3, fun hdeg => ?_⟩
  let := relStructure (M := Fin 3) (· ⋖ ·)
  let pair : Fin 2 → (gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3) :=
    ![⟨0, (SimpleGraph.mem_neighborSet (gaifmanGraph Language.graph (Fin 3)) 1 0).2 (by
          rw [gaifmanGraph_covBy, SimpleGraph.hasse_adj]
          exact .inr (by decide))⟩,
      ⟨2, (SimpleGraph.mem_neighborSet (gaifmanGraph Language.graph (Fin 3)) 1 2).2 (by
          rw [gaifmanGraph_covBy, SimpleGraph.hasse_adj]
          exact .inl (by decide))⟩]
  have hinj : Function.Injective pair := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd (congrArg Subtype.val hab) (by decide)
  have h2 : 2 ≤ Nat.card ((gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective pair hinj
  have h1 : Nat.card ((gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3)) ≤ 1 :=
    ENat.toNat_le_of_le_natCast (hdeg 1)
  omega

/-! ### Positive FO witness -/

/-- The atomic directed-edge formula `E(x, y)`. -/
private def edgeFormula : Language.graph.Formula (Fin 2) :=
  rel₂ adj 0 1

/-- Check explicit output degrees `{0, 1}` of `edgeFormula` on `(Fin 3, ⋖)`. -/
example :
    (letI := relStructure (M := Fin 3) (· ⋖ ·);
      degreeSet (M := Fin 3) (fun a => edgeFormula.Realize a)) = {(0 : ℕ∞), 1} := by
  let := relStructure (M := Fin 3) (· ⋖ ·)
  ext d
  simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, a, rfl⟩
    have hle : relDeg (fun a => edgeFormula.Realize a) i a ≤ 1 :=
      card_covBy_le_one (fun t ht => by
        simpa only [edgeFormula, realize_rel₂, relMap_relStructure] using ht) i a
    lift relDeg (fun a => edgeFormula.Realize a) i a to ℕ using
      ne_top_of_le_ne_top ENat.one_ne_top hle with d hd
    norm_cast at hle ⊢
    omega
  · rintro (rfl | rfl)
    · refine ⟨0, 2, (ENat.card_eq_zero_iff_empty _).2 (Subtype.isEmpty_of_false ?_)⟩
      rintro t ⟨ht, h0⟩
      simp only [edgeFormula, realize_rel₂, relMap_relStructure, Fin.covBy_iff,
        Nat.covBy_iff_add_one_eq, h0] at ht
      omega
    · refine ⟨0, 0, ?_⟩
      let e : {t : Fin 2 → Fin 3 // edgeFormula.Realize t ∧ t 0 = 0} ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => ⟨![0, 1], by
            simp only [edgeFormula, realize_rel₂, relMap_relStructure]; decide, rfl⟩
          left_inv := fun ⟨t, ht, h0⟩ => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h0.symm, by
            simp only [edgeFormula, realize_rel₂, relMap_relStructure, Fin.covBy_iff,
              Nat.covBy_iff_add_one_eq, h0, Fin.val_zero] at ht
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.ext_iff, Fin.val_one]
            omega⟩))
          right_inv := fun k => Fin.ext (by omega) }
      dsimp only [relDeg]
      exact (ENat.card_congr e).trans
        (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_one])

/-! ### Transitive closure lacks BNDP and is not FO-definable on `STRUCT_1[graph]` -/

/-- The directed transitive-closure query `TC(x, y)`. -/
private def tcQuery (M : Type) [Language.graph.Structure M] (a : Fin 2 → M) : Prop :=
  Relation.TransGen (fun x y : M => RelMap adj ![x, y]) (a 0) (a 1)

private theorem relDeg_tcQuery_covBy {n : ℕ} (a : Fin n) :
    (letI := relStructure (M := Fin n) (· ⋖ ·);
      relDeg (tcQuery (Fin n)) 0 a) = ((n - 1 - a.val : ℕ) : ℕ∞) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  have hiff : ∀ t : Fin 2 → Fin n, tcQuery (Fin n) t ↔ t 0 < t 1 := fun t => by
    simp only [tcQuery, relMap_relStructure, ← lt_iff_transGen_covBy]
  let e : {t : Fin 2 → Fin n // tcQuery (Fin n) t ∧ t 0 = a} ≃ Fin (n - 1 - a.val) :=
    { toFun := fun t => ⟨(t.val 1).val - a.val - 1, by
        have hlt := (hiff t.val).1 t.property.1
        rw [t.property.2, Fin.lt_def] at hlt
        omega⟩
      invFun := fun k => ⟨![a, ⟨a.val + 1 + k.val, by omega⟩],
        (hiff _).2 (Fin.lt_def.2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)),
        rfl⟩
      left_inv := fun t => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨t.property.2.symm, by
        have hlt := (hiff t.val).1 t.property.1
        rw [t.property.2, Fin.lt_def] at hlt
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.ext_iff]
        omega⟩))
      right_inv := fun k => Fin.ext (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega) }
  dsimp only [relDeg]
  exact (ENat.card_congr e).trans
    (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin])

/-- On `(Fin n, ⋖)`, `tcQuery` realizes every degree `0 ≤ d < n`. -/
private theorem subset_degreeSet_tcQuery_covBy (n : ℕ) :
    Nat.cast '' (Finset.range n : Set ℕ) ⊆
      (letI := relStructure (M := Fin n) (· ⋖ ·); degreeSet (tcQuery (Fin n))) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  rintro _ ⟨d, hd, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hd
  refine ⟨0, ⟨n - 1 - d, by omega⟩, ?_⟩
  rw [relDeg_tcQuery_covBy]
  dsimp only
  congr 1
  omega

private theorem finite_degreeSet {M : Type} {l : ℕ} [Finite M] (S : (Fin l → M) → Prop) :
    (degreeSet S).Finite := by
  have heq : degreeSet S = Set.range (fun p : Fin l × M => relDeg S p.1 p.2) := by
    ext d
    simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  rw [heq]
  exact Set.finite_range _

/-- On `(Fin n, ⋖)`, `tcQuery` realizes at least `n` distinct degrees. -/
private theorem le_ncard_degreeSet_tcQuery_covBy (n : ℕ) :
    n ≤ (letI := relStructure (M := Fin n) (· ⋖ ·); (degreeSet (tcQuery (Fin n))).ncard) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  have hle : (Nat.cast '' (Finset.range n : Set ℕ)).ncard ≤ (degreeSet (tcQuery (Fin n))).ncard :=
    Set.ncard_le_ncard (subset_degreeSet_tcQuery_covBy n) (finite_degreeSet _)
  rwa [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
    Finset.card_range] at hle

/-- Transitive closure does not have the BNDP, even on `STRUCT_1[graph]`. -/
theorem not_hasBNDP_tcQuery : ¬ HasBNDP Language.graph tcQuery := by
  intro h
  obtain ⟨c, hc⟩ := h 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle := le_ncard_degreeSet_tcQuery_covBy (c + 1)
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  omega

/-- By Corollary 4.19 (`Formula.hasBNDP`), no first-order formula defines transitive closure
even when restricted to `STRUCT_1[graph]`. -/
theorem not_exists_formula_tcQuery_boundedRelDegree :
    ¬ ∃ φ : Language.graph.Formula (Fin 2), ∀ (M : Type) [Language.graph.Structure M] [Finite M],
      HasBoundedRelDegree Language.graph 1 M → ∀ a, tcQuery M a ↔ φ.Realize a := by
  rintro ⟨φ, hφ⟩
  obtain ⟨c, hc⟩ := (Formula.hasBNDP φ) 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle := le_ncard_degreeSet_tcQuery_covBy (c + 1)
  have heq : (fun a => φ.Realize a) = tcQuery (Fin (c + 1)) :=
    funext fun a => propext (hφ (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1)) a).symm
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  dsimp only at hbound
  rw [heq] at hbound
  omega

/-! ### Infinite-structure boundary checks -/

/-- Infinite-degree structure `(ℕ, <)` does not vacuously satisfy `HasBoundedRelDegree 0` or
`HasBoundedGaifmanDegree 0`. -/
example :
    ¬ @HasBoundedRelDegree Language.graph 0 ℕ (relStructure (· < ·)) ∧
      ¬ @HasBoundedGaifmanDegree Language.graph 0 ℕ (relStructure (· < ·)) := by
  let := relStructure (M := ℕ) (· < ·)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hinf : Infinite {t : Fin 2 → ℕ // RelMap adj t ∧ t 0 = 0} :=
      Infinite.of_injective (fun n : ℕ => ⟨![0, n + 1], by
        rw [relMap_relStructure]; exact Nat.zero_lt_succ n, rfl⟩)
        (fun _ _ he => Nat.succ.inj (by simpa using congrFun (congrArg Subtype.val he) 1))
    have h0 := h (relDeg (RelMap adj) 0 0) ⟨2, adj, 0, 0, rfl⟩
    rw [relDeg, ENat.card_eq_top_of_infinite] at h0
    exact absurd h0 (by simp)
  · have hinf : Infinite ↑((gaifmanGraph Language.graph ℕ).neighborSet 0) :=
      Infinite.of_injective (fun n : ℕ => ⟨n + 1, (SimpleGraph.mem_neighborSet _ 0 _).2 (by
        rw [gaifmanGraph_adj]
        exact ⟨Nat.zero_ne_add_one n, 2, adj, ![0, n + 1], by
          rw [relMap_relStructure]; exact Nat.zero_lt_succ n, ⟨0, rfl⟩, 1, rfl⟩)⟩)
        (fun _ _ he => Nat.succ.inj (congrArg Subtype.val he))
    have h0 := h 0
    rw [ENat.card_eq_top_of_infinite] at h0
    exact absurd h0 (by simp)

/-- Both halves of Lemma 4.15 apply directly on infinite carriers (such as `ℕ`) without
`[Finite M]`. -/
example (l : ℕ) :
    (∃ B, ∀ [Language.graph.Structure ℕ],
      HasBoundedRelDegree Language.graph l ℕ → HasBoundedGaifmanDegree Language.graph B ℕ) ∧
    (∃ B, ∀ [Language.graph.Structure ℕ],
      HasBoundedGaifmanDegree Language.graph l ℕ → HasBoundedRelDegree Language.graph B ℕ) := by
  obtain ⟨B₁, hB₁⟩ := exists_hasBoundedGaifmanDegree_of_relDegree (L := Language.graph) l
  obtain ⟨B₂, hB₂⟩ := exists_hasBoundedRelDegree_of_gaifmanDegree (L := Language.graph) l
  exact ⟨⟨B₁, fun h => hB₁ ℕ h⟩, ⟨B₂, fun h => hB₂ ℕ h⟩⟩

end Cslib.Tests.FOLocalityBoundedDegree
