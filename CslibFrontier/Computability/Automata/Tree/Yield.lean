/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Computability.Automata.Tree.TopDown
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Context-Free Languages as Yields of Recognizable Tree Languages

This module formalizes the characterization of context-free word languages as yields of
recognizable (regular) ranked-tree languages from Gécseg and Steinby, *Tree Languages*
[GecsegSteinby1997] and their open monograph *Tree Automata* [GecsegSteinby2015]
(`arXiv:1509.06233v1`; cf. Comon et al., *Tree Automata Techniques and Applications*
[ComonEtAl2008]):

* **`ΣX`-trees and yields** (`RankedAlphabet.withLeaves`, `RTree.yield`, `yieldLanguage`):
  extends a finite ranked alphabet `A` by a disjoint finite frontier (leaf) alphabet `T` of
  rank `0` (`A.Symbol ⊕ T`). Following [GecsegSteinby1997], frontier leaves `Sum.inr a`
  yield `[a]`, internal nodes `Sum.inl f` concatenate their children's yields left to right, and
  nullary operator symbols `Sum.inl c` (`A.rank c = 0`) yield the empty word `[]` (`ε`). Without
  nullary operator symbols, every tree has a nonempty yield (`RTree.yield_ne_nil_of_pos_rank`).
* **Production trees, CFG derivations, and deterministic top-down recognizability** (`ruleAlphabet`,
  `IsDerivationTree`, `derivationTrees`, `derives_iff_exists_isDerivationTree`,
  `yieldLanguage_derivationTrees`, `derivationTreesTopDownDFTA`,
  `language_derivationTreesTopDownDFTA`, `isRegular_derivationTrees`,
  `exists_isRegular_yieldLanguage_of_isContextFree`): indexes the ranked operator alphabet by the
  rules of a `ContextFreeGrammar T` (each rule `r` has rank `r.output.length`, so `ε`-rules are
  nullary operator symbols), proves both directions between `IsDerivationTree` and Mathlib's
  `ContextFreeGrammar.Derives`, and recognizes `derivationTrees g` with a deterministic top-down
  finite tree automaton `derivationTreesTopDownDFTA g : TopDownDFTA ((ruleAlphabet g).withLeaves T)`
  (even when `g.NT` is infinite, by indexing active grammar symbols), from which bottom-up
  recognizability `isRegular_derivationTrees` follows via `TopDownDFTA.isRegular`
  ([GecsegSteinby2015], Theorems 3.2.7 and 3.2.9; cf. [GecsegSteinby1997]).
* **Recognizable tree languages have context-free yields** (`NFTA.toCFG`, `NFTA.language_toCFG`,
  `IsRegular.isContextFree_yieldLanguage`): a computable translation from any bottom-up `NFTA`
  over `A.withLeaves T` to a Mathlib `ContextFreeGrammar T` generating the exact yield language,
  turning nullary operator transitions into `ε`-rules [GecsegSteinby1997].
* **Aggregate characterization** (`isContextFree_iff_exists_isRegular_yield`,
  `isContextFree_iff_exists_topDownDFTA_yield`): a language `L : Language T` over a finite alphabet
  `T` is context-free if and only if it is the yield of a regular tree language over
  `A.withLeaves T` for some finite ranked alphabet `A`, and equivalently if and only if it is
  the yield of a deterministic top-down recognizable (`TopDownDFTA`) tree language
  ([GecsegSteinby2015], Definition 3.1.1, Theorem 3.2.9, Corollary 3.2.10, Theorem 3.2.7).
* **Single-hole context yields** (`Context.leftYield`, `Context.rightYield`,
  `Context.yield_subst`, `Context.leftYield_comp`, `Context.rightYield_comp`,
  `Context.yield_iter`): left and right frontier yields of single-hole `ΣX`-contexts, together
  with substitution, composition, and iteration laws.

## Main definitions

* `Cslib.Automata.Tree.RankedAlphabet.withLeaves`: extend a finite ranked alphabet by a disjoint
  finite frontier alphabet of rank `0`.
* `Cslib.Automata.Tree.RTree.yield`, `Cslib.Automata.Tree.yieldLanguage`: the frontier word of a
  `ΣX`-tree and the yield language of a tree language.
* `Cslib.Automata.Tree.Context.leftYield`, `Cslib.Automata.Tree.Context.rightYield`: frontier
  yields to the left and right of a single-hole `ΣX`-context's hole.
* `Cslib.Automata.Tree.ruleAlphabet`, `Cslib.Automata.Tree.IsDerivationTree`,
  `Cslib.Automata.Tree.derivationTrees`, `Cslib.Automata.Tree.derivationTreesTopDownDFTA`:
  production-tree ranked alphabet, inductive derivation-tree relation, derivation-tree language,
  and deterministic top-down recognizer of a Mathlib `ContextFreeGrammar`.
* `Cslib.Automata.Tree.NFTA.toCFG`: computable context-free grammar generating the yield language
  of a bottom-up nondeterministic finite tree automaton.

## Main results

* `Cslib.Automata.Tree.RTree.yield_nullary`, `Cslib.Automata.Tree.RTree.yield_ne_nil_of_pos_rank`:
  nullary operator symbols yield `[]`, whereas nullary-free ranked alphabets only produce nonempty
  yields.
* `Cslib.Automata.Tree.Context.yield_subst`, `Cslib.Automata.Tree.Context.leftYield_comp`,
  `Cslib.Automata.Tree.Context.rightYield_comp`, `Cslib.Automata.Tree.Context.yield_iter`:
  frontier yield laws for single-hole context substitution, composition, and iteration.
* `Cslib.Automata.Tree.derives_iff_exists_isDerivationTree`,
  `Cslib.Automata.Tree.yieldLanguage_derivationTrees`,
  `Cslib.Automata.Tree.language_derivationTreesTopDownDFTA`,
  `Cslib.Automata.Tree.isRegular_derivationTrees`,
  `Cslib.Automata.Tree.exists_isRegular_yieldLanguage_of_isContextFree`: exact bridge between CFG
  derivations and derivation trees, deterministic top-down and regular recognizability of the
  derivation-tree language ([GecsegSteinby2015], Theorems 3.2.7 and 3.2.9), and the aggregate
  yield direction ([GecsegSteinby2015], Corollary 3.2.10; [GecsegSteinby1997]).
* `Cslib.Automata.Tree.NFTA.language_toCFG`,
  `Cslib.Automata.Tree.IsRegular.isContextFree_yieldLanguage`: the yield of every regular tree
  language is context-free [GecsegSteinby1997].
* `Cslib.Automata.Tree.isContextFree_iff_exists_isRegular_yield`,
  `Cslib.Automata.Tree.isContextFree_iff_exists_topDownDFTA_yield`: a language over a finite
  alphabet is context-free if and only if it is the yield of a recognizable
  ([GecsegSteinby1997]) or equivalently deterministic top-down recognizable ([GecsegSteinby2015],
  Theorems 3.2.7 and 3.2.9, Corollary 3.2.10) tree language.

## References

* [F. Gécseg and M. Steinby, *Tree Languages*, in *Handbook of Formal Languages, Volume 3:
  Beyond Words*][GecsegSteinby1997]
* [F. Gécseg and M. Steinby, *Tree Automata*][GecsegSteinby2015]
* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, and
  M. Tommasi, *Tree Automata Techniques and Applications*][ComonEtAl2008]
-/

public section

universe u v

namespace Cslib.Automata.Tree

/-! ### `ΣX`-Trees and the Yield Mapping -/

/-- Extend a finite ranked alphabet `A` by a disjoint finite frontier (leaf) alphabet `T` whose
symbols have rank `0`, representing Gécseg and Steinby's `ΣX`-trees `T_Σ(X)`
[GecsegSteinby1997]. Using `A.Symbol ⊕ T` keeps nullary operator symbols in `A` (which yield `[]`)
distinct from frontier leaves in `T` (which yield singleton words). -/
abbrev RankedAlphabet.withLeaves (A : RankedAlphabet.{v}) (T : Type u)
    [Fintype T] [DecidableEq T] : RankedAlphabet.{max v u} where
  Symbol := A.Symbol ⊕ T
  rank
    | .inl f => A.rank f
    | .inr _ => 0

/-- The yield (frontier word) of a `ΣX`-tree `t : RTree (A.withLeaves T)` [GecsegSteinby1997]:
- a frontier leaf `Sum.inr a` (`a : T`) yields `[a]`;
- an operator node `Sum.inl f` yields the left-to-right concatenation of its children's yields,
  so a nullary operator symbol (`A.rank f = 0`) yields the empty word `[]` (`ε`). -/
@[expose] def RTree.yield {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T] :
    RTree (A.withLeaves T) → List T
  | .node (Sum.inr a) _ => [a]
  | .node (Sum.inl _) children => (List.ofFn fun i => (children i).yield).flatten

@[simp] theorem RTree.yield_leaf {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (a : T) (children : Fin 0 → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inr a) children).yield = [a] := rfl

@[simp] theorem RTree.yield_node {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (f : A.Symbol)
    (children : Fin (A.rank f) → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inl f) children).yield =
      (List.ofFn fun i => (children i).yield).flatten := rfl

/-- Every nullary operator symbol (`A.rank f = 0`) contributes the empty word `[]` (`ε`) to the
yield [GecsegSteinby1997]. -/
theorem RTree.yield_nullary {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {f : A.Symbol} (hf : A.rank f = 0)
    (children : Fin (A.rank f) → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inl f) children).yield = [] := by
  rw [yield_node]
  have hnil : (List.ofFn fun i => (children i).yield) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hf])
  rw [hnil, List.flatten_nil]

/-- If a ranked alphabet `A` has no nullary symbols (`0 < A.rank f` for all `f`), then every
`ΣX`-tree over `A` and `T` has a nonempty yield. -/
theorem RTree.yield_ne_nil_of_pos_rank {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (hpos : ∀ f : A.Symbol, 0 < A.rank f)
    (t : RTree (A.withLeaves T)) : t.yield ≠ [] := by
  induction t with
  | node s children ih =>
    cases s with
    | inr a => simp
    | inl f =>
      intro h
      have h0 : (children ⟨0, hpos f⟩).yield ∈ List.ofFn fun i => (children i).yield :=
        List.mem_ofFn.mpr ⟨⟨0, hpos f⟩, rfl⟩
      exact ih ⟨0, hpos f⟩ (List.flatten_eq_nil_iff.mp h _ h0)

/-- The word language obtained by taking the yields of all trees in `K` [GecsegSteinby1997]. -/
@[expose] def yieldLanguage {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T]
    (K : Set (RTree (A.withLeaves T))) : Language T :=
  RTree.yield '' K

@[simp] theorem mem_yieldLanguage_iff {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {K : Set (RTree (A.withLeaves T))} {w : List T} :
    w ∈ yieldLanguage K ↔ ∃ t ∈ K, t.yield = w := Iff.rfl

/-! ### Production Trees, CFG Derivations, and Bottom-Up Recognizability -/

private theorem derives_ofFn_flatten {T : Type u} {g : ContextFreeGrammar T} :
    ∀ {n : ℕ} (s : Fin n → Symbol T g.NT) (ws : Fin n → List T),
      (∀ i, g.Derives [s i] ((ws i).map .terminal)) →
      g.Derives (List.ofFn s) ((List.ofFn ws).flatten.map .terminal)
  | 0, _, _, _ => by simp [ContextFreeGrammar.Derives.refl]
  | _ + 1, s, ws, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.map_append]
    exact ContextFreeGrammar.Derives.append (u := [s 0]) (v := List.ofFn fun i => s i.succ)
      (h 0) (derives_ofFn_flatten (fun i => s i.succ) (fun i => ws i.succ) fun i => h i.succ)

/-- The finite ranked alphabet of productions of a context-free grammar `g`, where each rule
`r ∈ g.rules` has rank `r.output.length` (so `ε`-rules are nullary operator symbols of rank `0`)
[GecsegSteinby1997]. -/
abbrev ruleAlphabet {T : Type u} [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] : RankedAlphabet.{u} where
  Symbol := { r // r ∈ g.rules }
  rank r := r.val.output.length

/-- `IsDerivationTree g s t` holds when `t : RTree ((ruleAlphabet g).withLeaves T)` is a valid
production (derivation) tree of `g` rooted at the grammar symbol `s : Symbol T g.NT`:
- a terminal symbol `.terminal a` is witnessed by the frontier leaf `.node (Sum.inr a) _`;
- a nonterminal symbol `.nonterminal A` is witnessed by a production node `.node (Sum.inl r) ch`
  with `r.val.input = A` whose `i`-th child is a derivation tree for `r.val.output[i]` (with `0`
  children when `r` is an `ε`-rule). -/
inductive IsDerivationTree {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Symbol T g.NT → RTree ((ruleAlphabet g).withLeaves T) → Prop
  /-- A frontier leaf `a` is a derivation tree for `.terminal a`. -/
  | terminal (a : T) (children : Fin 0 → RTree ((ruleAlphabet g).withLeaves T)) :
      IsDerivationTree g (.terminal a) (.node (Sum.inr a) children)
  /-- A rule node `r` with child derivation trees matching `r.output` is a derivation tree for
  `.nonterminal r.input`. -/
  | rule (r : { r // r ∈ g.rules })
      (children : Fin r.val.output.length → RTree ((ruleAlphabet g).withLeaves T))
      (hchildren : ∀ i : Fin r.val.output.length,
        IsDerivationTree g r.val.output[i] (children i)) :
      IsDerivationTree g (.nonterminal r.val.input) (.node (Sum.inl r) children)

@[simp] theorem isDerivationTree_leaf_iff {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT} {a : T}
    {children : Fin 0 → RTree ((ruleAlphabet g).withLeaves T)} :
    IsDerivationTree g s (.node (Sum.inr a) children) ↔ s = .terminal a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .terminal a children⟩

@[simp] theorem isDerivationTree_rule_iff {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT}
    {r : { r // r ∈ g.rules }}
    {children : Fin r.val.output.length → RTree ((ruleAlphabet g).withLeaves T)} :
    IsDerivationTree g s (.node (Sum.inl r) children) ↔
      s = .nonterminal r.val.input ∧
        ∀ i : Fin r.val.output.length, IsDerivationTree g r.val.output[i] (children i) :=
  ⟨fun h => by cases h with | rule _ _ hch => exact ⟨rfl, hch⟩,
    fun ⟨hs, hch⟩ => hs ▸ .rule r children hch⟩

/-- Every derivation tree for `s` yields a terminal word derivable from `[s]` in `g`. -/
theorem IsDerivationTree.derives {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT}
    {t : RTree ((ruleAlphabet g).withLeaves T)} (ht : IsDerivationTree g s t) :
    g.Derives [s] (t.yield.map .terminal) := by
  induction ht with
  | terminal a _ => exact .refl _
  | rule r children _ ih =>
    have hprod : g.Produces [.nonterminal r.val.input] r.val.output :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r.val, r.property, rfl, rfl⟩
    have hch := derives_ofFn_flatten (fun i : Fin r.val.output.length => r.val.output[i])
      (fun i => (children i).yield) ih
    have hofFn : (List.ofFn fun i : Fin r.val.output.length => r.val.output[i]) = r.val.output := by
      refine List.ext_getElem (by simp) fun i h₁ _ => by simp
    rw [hofFn] at hch
    exact hprod.trans_derives hch

private inductive DerivationForest {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    List (Symbol T g.NT) → List T → Prop
  | nil : DerivationForest g [] []
  | cons {s : Symbol T g.NT} {t : RTree ((ruleAlphabet g).withLeaves T)}
      (ht : IsDerivationTree g s t) {u : List (Symbol T g.NT)} {w : List T} :
      DerivationForest g u w → DerivationForest g (s :: u) (t.yield ++ w)

private theorem DerivationForest.of_map_terminal {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] (w : List T) :
    DerivationForest g (w.map .terminal) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons (.terminal a Fin.elim0) ih

private theorem DerivationForest.append {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u₁ u₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} (h₁ : DerivationForest g u₁ w₁) (h₂ : DerivationForest g u₂ w₂) :
    DerivationForest g (u₁ ++ u₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons ht _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons ht ih

private theorem DerivationForest.append_inv {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u₁ u₂ : List (Symbol T g.NT)} {w : List T}
    (h : DerivationForest g (u₁ ++ u₂) w) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ DerivationForest g u₁ w₁ ∧ DerivationForest g u₂ w₂ := by
  induction u₁ generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons s u₁ ih =>
    cases h with
    | cons ht h' =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨_ ++ w₁, w₂, (List.append_assoc _ _ _).symm, .cons ht h₁, h₂⟩

private theorem DerivationForest.to_fin {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : DerivationForest g u w) :
    ∃ ch : Fin u.length → RTree ((ruleAlphabet g).withLeaves T),
      (∀ i : Fin u.length, IsDerivationTree g u[i] (ch i)) ∧
      (List.ofFn fun i => (ch i).yield).flatten = w := by
  induction h with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
  | cons ht _ ih =>
    obtain ⟨ch, hch, hflat⟩ := ih
    refine ⟨Fin.cases _ ch, Fin.cases ht hch, ?_⟩
    simp [List.ofFn_succ, hflat]

private theorem DerivationForest.of_derives {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    DerivationForest g u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .of_map_terminal w
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨w₁₂, w₃, rfl, h₁₂, hq_f⟩ := ih.append_inv
    obtain ⟨w₁, w₂, rfl, hp_f, hr_f⟩ := h₁₂.append_inv
    obtain ⟨ch, hch, hflat⟩ := hr_f.to_fin
    have ht : IsDerivationTree g (.nonterminal r.input) (.node (Sum.inl ⟨r, hr⟩) ch) :=
      .rule ⟨r, hr⟩ ch hch
    have hy : (RTree.node (A := (ruleAlphabet g).withLeaves T) (Sum.inl ⟨r, hr⟩) ch).yield = w₂ :=
      hflat
    rw [List.append_assoc, List.append_assoc, List.singleton_append, ← hy]
    exact hp_f.append (.cons ht hq_f)

/-- **Production-tree and CFG derivation bridge**: a symbol `s` derives a terminal word `w` in `g`
if and only if there exists a derivation tree for `s` whose yield is `w` (uniformly covering
terminal leaves, internal rules, unit rules, and `ε`-rules). -/
theorem derives_iff_exists_isDerivationTree {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (s : Symbol T g.NT) (w : List T) :
    g.Derives [s] (w.map .terminal) ↔
      ∃ t : RTree ((ruleAlphabet g).withLeaves T), IsDerivationTree g s t ∧ t.yield = w := by
  constructor
  · intro h
    cases DerivationForest.of_derives h with
    | cons ht hnil =>
      cases hnil
      exact ⟨_, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.derives

/-- The tree language of derivation trees of `g` rooted at `g.initial` [GecsegSteinby1997]. -/
@[expose] def derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Set (RTree ((ruleAlphabet g).withLeaves T)) :=
  { t | IsDerivationTree g (.nonterminal g.initial) t }

/-- The yield of `derivationTrees g` is `g.language` [GecsegSteinby1997]. -/
@[simp] theorem yieldLanguage_derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    yieldLanguage (derivationTrees g) = g.language := by
  ext w
  simp [ContextFreeGrammar.mem_language_iff, derives_iff_exists_isDerivationTree,
    derivationTrees]

private def activeSymbols {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] : Finset (Symbol T g.NT) :=
  insert (.nonterminal g.initial)
    ((Finset.univ.image Symbol.terminal) ∪
      g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)

private theorem mem_activeSymbols_initial {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Symbol.nonterminal g.initial ∈ activeSymbols g := by
  unfold activeSymbols
  exact Finset.mem_insert_self _ _

private theorem mem_activeSymbols_output {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) {s : Symbol T g.NT} (hs : s ∈ r.output) :
    s ∈ activeSymbols g := by
  unfold activeSymbols
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hs)⟩))

private noncomputable def activeEquiv {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    { s : Symbol T g.NT // s ∈ activeSymbols g } ≃
      Fin (Fintype.card { s : Symbol T g.NT // s ∈ activeSymbols g }) :=
  Fintype.equivFin _

/-- A deterministic top-down finite tree automaton (`TopDownDFTA`) recognizing `derivationTrees g`
([GecsegSteinby2015], Theorem 3.2.9). States index the active grammar symbols of `g` (without
requiring `g.NT` to be finite); a state `s` accepts a frontier leaf `a` iff `s = .terminal a`, and
accepts a rule node `r` iff `s = .nonterminal r.input`, dispatching child `i` to state
`r.output[i]`. -/
noncomputable def derivationTreesTopDownDFTA {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    TopDownDFTA ((ruleAlphabet g).withLeaves T) where
  State := Fin (Fintype.card { s : Symbol T g.NT // s ∈ activeSymbols g })
  init := activeEquiv g ⟨.nonterminal g.initial, mem_activeSymbols_initial g⟩
  delta q sym :=
    match sym with
    | .inr a =>
        if ((activeEquiv g).symm q).val = .terminal a then some Fin.elim0 else none
    | .inl r =>
        if ((activeEquiv g).symm q).val = .nonterminal r.val.input then
          some fun i : Fin r.val.output.length =>
            activeEquiv g ⟨r.val.output[i],
              mem_activeSymbols_output r.property (List.getElem_mem i.isLt)⟩
        else none

private theorem derivationTreesTopDownDFTA_init {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (derivationTreesTopDownDFTA g).init =
      activeEquiv g ⟨.nonterminal g.initial, mem_activeSymbols_initial g⟩ := rfl

private theorem derivationTreesTopDownDFTA_delta_inr {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (q : (derivationTreesTopDownDFTA g).State) (a : T) :
    (derivationTreesTopDownDFTA g).delta q (Sum.inr a) =
      if ((activeEquiv g).symm q).val = .terminal a then some Fin.elim0 else none := rfl

private theorem derivationTreesTopDownDFTA_delta_inl {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (q : (derivationTreesTopDownDFTA g).State) (r : { r // r ∈ g.rules }) :
    (derivationTreesTopDownDFTA g).delta q (Sum.inl r) =
      if ((activeEquiv g).symm q).val = .nonterminal r.val.input then
        some fun i : Fin r.val.output.length =>
          activeEquiv g ⟨r.val.output[i],
            mem_activeSymbols_output r.property (List.getElem_mem i.isLt)⟩
      else none := rfl

private theorem acceptsFrom_derivationTreesTopDownDFTA_iff {T : Type u} [Fintype T]
    [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (t : RTree ((ruleAlphabet g).withLeaves T))
    (q : (derivationTreesTopDownDFTA g).State) :
    (derivationTreesTopDownDFTA g).AcceptsFrom q t ↔
      IsDerivationTree g ((activeEquiv g).symm q).val t := by
  induction t generalizing q with
  | node sym children ih =>
    rw [TopDownDFTA.acceptsFrom_node]
    cases sym with
    | inr a =>
      rw [isDerivationTree_leaf_iff, derivationTreesTopDownDFTA_delta_inr]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => ⟨Fin.elim0, rfl, fun i => i.elim0⟩⟩
      · exact ⟨fun ⟨_, hsome, _⟩ => hsome.elim, fun h' => absurd h' h⟩
    | inl r =>
      rw [isDerivationTree_rule_iff, derivationTreesTopDownDFTA_delta_inl]
      split_ifs with h
      · constructor
        · rintro ⟨qs, hqs, hch⟩
          obtain rfl := Option.some.inj hqs
          refine ⟨h, fun i => ?_⟩
          have h' := (ih i _).mp (hch i)
          rw [Equiv.symm_apply_apply] at h'
          exact h'
        · rintro ⟨_, hch⟩
          refine ⟨_, rfl, fun i => (ih i _).mpr ?_⟩
          rw [Equiv.symm_apply_apply]
          exact hch i
      · exact ⟨fun ⟨_, hsome, _⟩ => hsome.elim, fun ⟨h', _⟩ => absurd h' h⟩

/-- The deterministic top-down finite tree automaton `derivationTreesTopDownDFTA g` recognizes
`derivationTrees g` ([GecsegSteinby2015], Theorem 3.2.9). -/
@[simp] theorem language_derivationTreesTopDownDFTA {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (derivationTreesTopDownDFTA g).language = derivationTrees g := by
  ext t
  rw [TopDownDFTA.mem_language_iff, acceptsFrom_derivationTreesTopDownDFTA_iff,
    derivationTreesTopDownDFTA_init, Equiv.symm_apply_apply]
  rfl

/-- **Recognizability of derivation trees** ([GecsegSteinby2015], Theorems 3.2.7 and 3.2.9):
the set of derivation trees of any context-free grammar `g` over a finite alphabet `T` is a
regular (recognizable) tree language, following directly from deterministic top-down
recognizability (`derivationTreesTopDownDFTA`, `TopDownDFTA.isRegular`). -/
theorem isRegular_derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsRegular (derivationTrees g) :=
  language_derivationTreesTopDownDFTA g ▸ (derivationTreesTopDownDFTA g).isRegular

/-- **Context-free languages are yields of recognizable tree languages** [GecsegSteinby1997]:
every context-free language over a finite alphabet `T` is the yield of a recognizable (regular)
tree language over `A.withLeaves T` for some finite ranked alphabet `A` (in fact recognized by the
deterministic top-down automaton `derivationTreesTopDownDFTA`). -/
theorem exists_isRegular_yieldLanguage_of_isContextFree {T : Type u} [Fintype T] [DecidableEq T]
    {L : Language T} (hL : L.IsContextFree) :
    ∃ (A : RankedAlphabet.{u}) (K : Set (RTree (A.withLeaves T))),
      IsRegular K ∧ yieldLanguage K = L := by
  classical
  rcases hL with ⟨g, rfl⟩
  exact ⟨ruleAlphabet g, derivationTrees g, isRegular_derivationTrees g,
    yieldLanguage_derivationTrees g⟩

/-! ### Recognizable Tree Languages Have Context-Free Yields -/

/-- Computable context-free grammar whose generated language is `yieldLanguage N.language`
[GecsegSteinby1997].
The nonterminals are `Option N.State` with fresh start symbol `none`, start rules
`none → [some q]` for `q ∈ N.accept`, leaf rules `some q → [a]` for `q ∈ N.delta (.inr a) _`, and
operator rules `some q → some (qs 0) ⋯ some (qs (k - 1))` for `q ∈ N.delta (.inl f) qs` (which
become `ε`-rules `some q → []` when `A.rank f = 0`). -/
abbrev NFTA.toCFG {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T]
    (N : NFTA (A.withLeaves T)) : ContextFreeGrammar T where
  NT := Option N.State
  initial := none
  rules :=
    (N.accept.image fun q => ⟨none, [.nonterminal (some q)]⟩) ∪
    (Finset.univ.biUnion fun a : T =>
      (N.delta (Sum.inr a) Fin.elim0).image fun q => ⟨some q, [.terminal a]⟩) ∪
    (Finset.univ.biUnion fun f : A.Symbol =>
      Finset.univ.biUnion fun qs : Fin (A.rank f) → N.State =>
        (N.delta (Sum.inl f) qs).image fun q =>
          ⟨some q, List.ofFn fun i => .nonterminal (some (qs i))⟩)

private theorem NFTA.mem_toCFG_rules_iff {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T))
    (r : ContextFreeRule T (Option N.State)) :
    r ∈ N.toCFG.rules ↔
      (∃ q ∈ N.accept, r = ⟨none, [.nonterminal (some q)]⟩) ∨
      (∃ (a : T) (q : N.State), q ∈ N.delta (Sum.inr a) Fin.elim0 ∧
        r = ⟨some q, [.terminal a]⟩) ∨
      (∃ (f : A.Symbol) (qs : Fin (A.rank f) → N.State) (q : N.State),
        q ∈ N.delta (Sum.inl f) qs ∧
        r = ⟨some q, List.ofFn fun i => .nonterminal (some (qs i))⟩) := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and, or_assoc]
  refine or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (or_congr (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm)
      (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun _ => eq_comm))

private theorem NFTA.derives_toCFG_of_reaches {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T)) {t : RTree (A.withLeaves T)}
    {q : N.State} (h : N.Reaches t q) :
    N.toCFG.Derives [.nonterminal (some q)] (t.yield.map .terminal) := by
  induction h with
  | node s children qs q _ hstep ih =>
    cases s with
    | inr a =>
      have hqs : qs = Fin.elim0 := funext fun i => i.elim0
      exact (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, (N.mem_toCFG_rules_iff _).mpr (.inr (.inl ⟨a, q, hqs ▸ hstep, rfl⟩)), rfl, rfl⟩).single
    | inl f =>
      exact (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, (N.mem_toCFG_rules_iff _).mpr (.inr (.inr ⟨f, qs, q, hstep, rfl⟩)), rfl, rfl⟩
        ).trans_derives (derives_ofFn_flatten _ (fun i => (children i).yield) ih)

private theorem NFTA.reaches_of_isDerivationTree {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T))
    (d : RTree ((ruleAlphabet N.toCFG).withLeaves T)) :
    ∀ q : N.State, IsDerivationTree N.toCFG (.nonterminal (some q)) d →
      ∃ t : RTree (A.withLeaves T), N.Reaches t q ∧ t.yield = d.yield := by
  induction d with
  | node sym children ih =>
    intro q hd
    rcases sym with ⟨r, hr⟩ | a
    · rcases isDerivationTree_rule_iff.mp hd with ⟨hq, hch⟩
      rcases (N.mem_toCFG_rules_iff r).mp hr with
        ⟨_, _, rfl⟩ | ⟨a, _, hstep, rfl⟩ | ⟨f, qs, _, hstep, rfl⟩
      · cases hq
      · cases hq
        have hy0 : ∀ c, IsDerivationTree N.toCFG (.terminal a) c → c.yield = [a] := fun _ h => by
          cases h
          rfl
        refine ⟨.node (Sum.inr a) Fin.elim0,
          .node (Sum.inr a) Fin.elim0 Fin.elim0 q (fun i => i.elim0) hstep, ?_⟩
        rw [RTree.yield_leaf, RTree.yield_node]
        simpa [List.ofFn_succ] using (hy0 _ (hch 0)).symm
      · cases hq
        choose ch hreach hy using fun i : Fin (A.rank f) =>
          ih (i.cast List.length_ofFn.symm) (qs i)
            (by simpa using hch (i.cast List.length_ofFn.symm))
        refine ⟨.node (Sum.inl f) ch,
          @NFTA.Reaches.node _ N (Sum.inl f) ch qs q hreach hstep, ?_⟩
        rw [RTree.yield_node, RTree.yield_node]
        congr 1
        refine List.ext_getElem (by simp) fun i h₁ _ => ?_
        simpa [Fin.cast] using hy ⟨i, by simpa using h₁⟩
    · cases isDerivationTree_leaf_iff.mp hd

/-- The context-free grammar `N.toCFG` generates the exact yield language of `N`
[GecsegSteinby1997]. -/
@[simp] theorem NFTA.language_toCFG {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T)) :
    N.toCFG.language = yieldLanguage N.language := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_yieldLanguage_iff]
  constructor
  · intro hder
    obtain ⟨d, hd, rfl⟩ :=
      (derives_iff_exists_isDerivationTree N.toCFG (.nonterminal none) w).mp hder
    rcases d with ⟨⟨r, hr⟩ | a, children⟩
    · rcases isDerivationTree_rule_iff.mp hd with ⟨hnone, hch⟩
      rcases (N.mem_toCFG_rules_iff r).mp hr with
        ⟨q, hq, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · obtain ⟨t, ht, hy⟩ := N.reaches_of_isDerivationTree _ q (hch 0)
        refine ⟨t, ⟨q, hq, ht⟩, ?_⟩
        rw [RTree.yield_node]
        simpa [List.ofFn_succ] using hy
      · cases hnone
      · cases hnone
    · cases isDerivationTree_leaf_iff.mp hd
  · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
    exact (ContextFreeGrammar.produces_nonterminal_iff.mpr
      ⟨_, (N.mem_toCFG_rules_iff _).mpr (.inl ⟨q, hq, rfl⟩), rfl, rfl⟩).trans_derives
      (N.derives_toCFG_of_reaches ht)

/-- The yield of every recognizable (regular) tree language over a finite ranked alphabet `A` and
finite frontier alphabet `T` is a context-free word language [GecsegSteinby1997]. -/
theorem IsRegular.isContextFree_yieldLanguage {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {K : Set (RTree (A.withLeaves T))} (hK : IsRegular K) :
    (yieldLanguage K).IsContextFree := by
  rcases (isRegular_iff_exists_nfta K).mp hK with ⟨N, rfl⟩
  exact ⟨N.toCFG, N.language_toCFG⟩

/-- **Context-free languages as yields of recognizable tree languages** [GecsegSteinby1997]:
a word language `L : Language T` over a finite alphabet `T` is context-free if and only if it is
the yield of some recognizable (regular) `ΣX`-tree language over `A.withLeaves T` for a finite
ranked alphabet `A`. -/
theorem isContextFree_iff_exists_isRegular_yield {T : Type u} [Fintype T] [DecidableEq T]
    (L : Language T) :
    L.IsContextFree ↔
      ∃ (A : RankedAlphabet.{u}) (K : Set (RTree (A.withLeaves T))),
        IsRegular K ∧ yieldLanguage K = L :=
  ⟨exists_isRegular_yieldLanguage_of_isContextFree,
    fun ⟨_, _, hK, hEq⟩ => hEq ▸ hK.isContextFree_yieldLanguage⟩

/-- **Context-free languages as yields of deterministic top-down recognizable tree languages**
([GecsegSteinby2015], Theorem 3.2.9, Corollary 3.2.10, Theorem 3.2.7): a word language
`L : Language T` over a finite alphabet `T` is context-free if and only if it is the yield of a
tree language recognized by a deterministic top-down finite tree automaton (`TopDownDFTA`) over
`A.withLeaves T` for some finite ranked alphabet `A`. -/
theorem isContextFree_iff_exists_topDownDFTA_yield {T : Type u} [Fintype T] [DecidableEq T]
    (L : Language T) :
    L.IsContextFree ↔
      ∃ (A : RankedAlphabet.{u}) (M : TopDownDFTA (A.withLeaves T)),
        yieldLanguage M.language = L := by
  constructor
  · classical
    rintro ⟨g, rfl⟩
    exact ⟨ruleAlphabet g, derivationTreesTopDownDFTA g,
      by rw [language_derivationTreesTopDownDFTA, yieldLanguage_derivationTrees]⟩
  · rintro ⟨_, M, rfl⟩
    exact M.isRegular.isContextFree_yieldLanguage

/-! ### Single-Hole Context Yields -/

private theorem ofFn_split {α : Type*} {n : ℕ} (f : Fin n → α) (idx : Fin n) :
    List.ofFn f =
      List.ofFn (fun i : Fin idx.val => f ⟨i.val, Nat.lt_trans i.isLt idx.isLt⟩) ++
        [f idx] ++
      List.ofFn (fun i : Fin (n - idx.val - 1) => f ⟨idx.val + 1 + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_singleton]
    omega
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn]
    rcases Nat.lt_trichotomy k idx.val with hlt | rfl | hgt
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      congr 1
      ext
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      omega

namespace Context

variable {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T]

/-- The frontier yield to the left of the unique hole in a single-hole `ΣX`-context `c`. -/
@[expose] def leftYield : Context (A.withLeaves T) → List T
  | .hole => []
  | .node _ idx hc oc =>
    (List.ofFn fun i : Fin idx.val =>
      (oc ⟨i.val, Nat.lt_trans i.isLt idx.isLt⟩
        (by simp [Fin.ext_iff, Nat.ne_of_lt i.isLt])).yield).flatten ++
      hc.leftYield

/-- The frontier yield to the right of the unique hole in a single-hole `ΣX`-context `c`. -/
@[expose] def rightYield : Context (A.withLeaves T) → List T
  | .hole => []
  | .node f idx hc oc =>
    hc.rightYield ++
      (List.ofFn fun i : Fin ((A.withLeaves T).rank f - idx.val - 1) =>
        (oc ⟨idx.val + 1 + i.val, by omega⟩
          (by simp only [ne_eq, Fin.ext_iff]; omega)).yield).flatten

@[simp] theorem leftYield_hole : (hole : Context (A.withLeaves T)).leftYield = [] := rfl

@[simp] theorem rightYield_hole : (hole : Context (A.withLeaves T)).rightYield = [] := rfl

/-- Substituting a `ΣX`-tree `t` into a single-hole context `c` inserts `t.yield` between
`c.leftYield` and `c.rightYield`. -/
theorem yield_subst (c : Context (A.withLeaves T)) (t : RTree (A.withLeaves T)) :
    (c.subst t).yield = c.leftYield ++ t.yield ++ c.rightYield := by
  fun_induction c.subst t with
  | case1 => simp
  | case2 s idx hc oc t ih =>
    cases s with
    | inr a => exact idx.elim0
    | inl f =>
      rw [RTree.yield_node]
      rw [ofFn_split (fun i => (if h : i = idx then hc.subst t else oc i h).yield) idx]
      simp only [List.flatten_append, List.flatten_singleton, ↓reduceDIte, ih, leftYield,
        rightYield, List.append_assoc]
      have hlt (i : Fin idx.val) (h : i.val < A.rank f) :
          (⟨i.val, h⟩ : Fin ((A.withLeaves T).rank (.inl f))) ≠ idx :=
        fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
      have hgt (i : Fin ((A.withLeaves T).rank (.inl f) - idx.val - 1))
          (h : idx.val + 1 + i.val < A.rank f) :
          (⟨idx.val + 1 + i.val, h⟩ : Fin ((A.withLeaves T).rank (.inl f))) ≠ idx := by
        intro heq
        have : idx.val + 1 + i.val = idx.val := congrArg Fin.val heq
        omega
      simp only [hlt, hgt, ↓reduceDIte]

/-- Left frontier yields concatenate in order under context composition. -/
theorem leftYield_comp (c₁ c₂ : Context (A.withLeaves T)) :
    (c₁.comp c₂).leftYield = c₁.leftYield ++ c₂.leftYield := by
  fun_induction c₁.comp c₂ <;> simp_all [leftYield, List.append_assoc]

/-- Right frontier yields concatenate in reverse order under context composition. -/
theorem rightYield_comp (c₁ c₂ : Context (A.withLeaves T)) :
    (c₁.comp c₂).rightYield = c₂.rightYield ++ c₁.rightYield := by
  fun_induction c₁.comp c₂ <;> simp_all [rightYield, List.append_assoc]

/-- Iterating a single-hole `ΣX`-context `n` times around `t` synchronously repeats `c.leftYield`
on the left and `c.rightYield` on the right of `t.yield`. -/
theorem yield_iter (c : Context (A.withLeaves T)) (n : ℕ) (t : RTree (A.withLeaves T)) :
    (c.iter n t).yield =
      (List.replicate n c.leftYield).flatten ++ t.yield ++
        (List.replicate n c.rightYield).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, yield_subst, ih, List.replicate_succ, List.flatten_cons,
      List.replicate_succ', List.flatten_append, List.flatten_singleton]
    simp only [List.append_assoc]

end Context

/-! ### Boundary Witnesses -/

-- Witness 1: nullary operator symbol vs frontier leaf, plus binary combination.
private example :
    let A : RankedAlphabet.{0} := { Symbol := Bool, rank := fun b => if b then 2 else 0 }
    let c : RTree (A.withLeaves Bool) := .node (Sum.inl false) Fin.elim0
    let a : RTree (A.withLeaves Bool) := .node (Sum.inr true) Fin.elim0
    let t : RTree (A.withLeaves Bool) := .node (Sum.inl true) ![a, c]
    c.yield = [] ∧ a.yield = [true] ∧ t.yield = [true] := by
  refine ⟨rfl, rfl, rfl⟩

-- Witness 2: `{[]}` over the empty terminal alphabet `Empty` IS the yield of a regular tree
-- language (via a nullary operator symbol), whereas nullary-free alphabets never yield `[]`.
private example :
    (∃ (A : RankedAlphabet.{0}) (K : Set (RTree (A.withLeaves Empty))),
      IsRegular K ∧ yieldLanguage K = ({[]} : Language Empty)) ∧
    (∀ (A : RankedAlphabet.{0}) (_ : ∀ f : A.Symbol, 0 < A.rank f)
      (K : Set (RTree (A.withLeaves Empty))), [] ∉ yieldLanguage K) := by
  refine ⟨?_, fun A hpos K ⟨t, _, ht⟩ => RTree.yield_ne_nil_of_pos_rank hpos t ht⟩
  exact (isContextFree_iff_exists_isRegular_yield ({[]} : Language Empty)).mp
    (Language.IsContextFree.of_finite (Set.finite_singleton []))

-- Witness 3: CFG with `S → a S b | ε` accepts `[]` and `[true, false]` via `derivationTrees`
-- and rejects `[false, true]`.
private example :
    let g : ContextFreeGrammar Bool :=
      { NT := Unit
        initial := ()
        rules := {⟨(), []⟩, ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩} }
    [] ∈ yieldLanguage (derivationTrees g) ∧
    [true, false] ∈ yieldLanguage (derivationTrees g) ∧
    [false, true] ∉ yieldLanguage (derivationTrees g) := by
  intro g
  rw [yieldLanguage_derivationTrees]
  refine ⟨?_, ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    exact .inr ⟨⟨(), []⟩, by simp [g], rfl, .refl _⟩
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    refine .inr ⟨⟨(), [.terminal true, .nonterminal (), .terminal false]⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl, ?_⟩
    have hε : g.Derives [.nonterminal ()] [] :=
      ((ContextFreeGrammar.produces_nonterminal_iff (g := g)).mpr
        ⟨⟨(), []⟩, Finset.mem_insert_self _ _, rfl, rfl⟩).single
    exact (hε.append_left [.terminal true]).append_right [.terminal false]
  · intro h
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff] at h
    rcases h with h | ⟨r, hr, _, hd⟩
    · simp at h
    · simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd
        simp at hnil
      · obtain ⟨x, y, hx, -, hxy⟩ :=
          (show g.Derives ([.terminal true] ++ [.nonterminal (), .terminal false]) _
            from hd).append_split
        have hx' := (ContextFreeGrammar.derives_map_terminal_iff (w := [true])).mp hx
        simp only [hx', List.map_cons, List.cons_append, List.cons.injEq,
          Symbol.terminal.injEq] at hxy
        exact Bool.false_ne_true hxy.1

-- Witness 4: concrete `NFTA` accepting a nullary symbol (yield `[]`) and leaf `true` (yield
-- `[true]`), verified through `NFTA.language_toCFG`.
private example :
    let A : RankedAlphabet.{0} := { Symbol := Unit, rank := fun _ => 0 }
    let N : NFTA (A.withLeaves Bool) :=
      { State := Unit
        delta := fun sym _ =>
          match sym with
          | .inl () => {()}
          | .inr true => {()}
          | .inr false => ∅
        accept := {()} }
    [] ∈ N.toCFG.language ∧ [true] ∈ N.toCFG.language ∧ [false] ∉ N.toCFG.language := by
  intro A N
  rw [NFTA.language_toCFG]
  refine ⟨⟨.node (Sum.inl ()) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ N (Sum.inl ()) Fin.elim0 Fin.elim0 () (fun i => i.elim0)
        (Finset.mem_singleton_self _)⟩, rfl⟩,
    ⟨.node (Sum.inr true) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ N (Sum.inr true) Fin.elim0 Fin.elim0 () (fun i => i.elim0)
        (Finset.mem_singleton_self _)⟩, rfl⟩, ?_⟩
  rintro ⟨t, ⟨q, _, hreach⟩, hy⟩
  cases hreach with
  | node s children qs _ _ hstep =>
    cases s with
    | inl u =>
      cases u
      simp at hy
    | inr b => cases b <;> simp_all [N]

-- Witness 5: deterministic top-down recognizer `derivationTreesTopDownDFTA` on `S → ε | a S b`,
-- accepting valid `ε` and `[true, false]` derivation trees while rejecting swapped terminals.
private example :
    let rε : ContextFreeRule Bool Unit := ⟨(), []⟩
    let rStep : ContextFreeRule Bool Unit :=
      ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩
    let g : ContextFreeGrammar Bool :=
      { NT := Unit
        initial := ()
        rules := {rε, rStep} }
    let rε' : { r // r ∈ g.rules } := ⟨rε, Finset.mem_insert_self _ _⟩
    let rStep' : { r // r ∈ g.rules } :=
      ⟨rStep, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let tε : RTree ((ruleAlphabet g).withLeaves Bool) := .node (Sum.inl rε') Fin.elim0
    let tPair : RTree ((ruleAlphabet g).withLeaves Bool) :=
      .node (Sum.inl rStep')
        ![.node (Sum.inr true) Fin.elim0, tε, .node (Sum.inr false) Fin.elim0]
    let tBad : RTree ((ruleAlphabet g).withLeaves Bool) :=
      .node (Sum.inl rStep')
        ![.node (Sum.inr false) Fin.elim0, tε, .node (Sum.inr true) Fin.elim0]
    tε ∈ (derivationTreesTopDownDFTA g).language ∧
    tPair ∈ (derivationTreesTopDownDFTA g).language ∧
    tBad ∉ (derivationTreesTopDownDFTA g).language ∧
    tε.yield = [] ∧
    tPair.yield = [true, false] ∧
    yieldLanguage (derivationTreesTopDownDFTA g).language = g.language := by
  intro rε rStep g rε' rStep' tε tPair tBad
  have htε : IsDerivationTree g (.nonterminal ()) tε := .rule rε' Fin.elim0 fun i => i.elim0
  have htPair : IsDerivationTree g (.nonterminal ()) tPair := by
    refine .rule rStep' _ fun i => ?_
    match i with
    | ⟨0, _⟩ => exact .terminal true Fin.elim0
    | ⟨1, _⟩ => exact htε
    | ⟨2, _⟩ => exact .terminal false Fin.elim0
  have htBad : ¬ IsDerivationTree g (.nonterminal ()) tBad := by
    intro h
    rcases (isDerivationTree_rule_iff (g := g)).mp h with ⟨_, hch⟩
    have h0 := (isDerivationTree_leaf_iff (g := g)).mp (hch ⟨0, by decide⟩)
    cases h0
  rw [language_derivationTreesTopDownDFTA]
  exact ⟨htε, htPair, htBad, rfl, rfl, yieldLanguage_derivationTrees g⟩

end Cslib.Automata.Tree
