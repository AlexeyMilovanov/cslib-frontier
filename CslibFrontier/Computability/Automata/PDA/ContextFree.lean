/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.PDA.Basic
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Automata.MPDA.Underapprox
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.List.ReduceOption

/-!
# Equivalence of context-free grammars and pushdown automata

This module proves both directions of the equivalence between Mathlib's `ContextFreeGrammar` and
nondeterministic pushdown automata (`Cslib.Automata.PDA`, `PDA.FinalState`, and `PDA.EmptyStack`),
formalizing [Autebert, Berstel, and Boasson, Section 5.1][AutebertBerstelBoasson1997] and
[Hopcroft, Motwani, and Ullman, Section 6.3][Hopcroft2006]:

* **Grammar to pushdown automaton (`ContextFreeGrammar.toPDA`):** compiles a `ContextFreeGrammar T`
  into a finite one-stack `PDA` over the finite subtype of active grammar symbols via the shared
  `PushdownRule.compileMPDA` and `MPDA.prependPush` infrastructure, simulating leftmost derivations
  top-down with ε-transitions for productions and terminal-matching pops for input letters.
* **Pushdown automaton to grammar (`PDA.toCFG`):** reuses `MPDA.WellNested` and
  `MPDA.wellNested_of_configLTS_mTr_one` to observe that every empty-to-empty run of a one-stack
  `MPDA` is well-nested, then constructs the standard state-pair grammar `Option (State × State)`
  generating the exact same language.
* **Characterization of context-free languages:** combines both translations with the
  acceptance-mode conversions in `CslibFrontier.Computability.Automata.PDA.Basic` to show that
  `L.IsContextFree` is equivalent to recognition by a finite `PDA`, a finite `PDA.FinalState`, or
  a finite `PDA.EmptyStack` (with `FiniteTransitions` over arbitrary alphabets, and without any
  transition finiteness side condition over finite alphabets).

## Main definitions

* `ContextFreeGrammar.ActiveSymbol`, `ContextFreeGrammar.toPDA`: translation from a context-free
  grammar to a finite one-stack `PDA`.
* `Cslib.Automata.PDA.toCFG`: translation from a finite-state, finite-transition `PDA` to a
  Mathlib `ContextFreeGrammar`.

## Main results

* `ContextFreeGrammar.language_toPDA`: exact language preservation for `CFG → PDA`.
* `Cslib.Automata.PDA.language_toCFG`: exact language preservation for `PDA → CFG`.
* `Language.isContextFree_iff_exists_pda`, `Language.isContextFree_iff_exists_pdaFinalState`,
  `Language.isContextFree_iff_exists_pdaEmptyStack`: equivalence over arbitrary alphabets.
* `Language.isContextFree_iff_exists_pda_of_finite`,
  `Language.isContextFree_iff_exists_pdaFinalState_of_finite`,
  `Language.isContextFree_iff_exists_pdaEmptyStack_of_finite`: equivalence over finite alphabets.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

public section

open Cslib Cslib.Automata

/-! ### Reindexing a one-stack PDA along equivalences -/

namespace Cslib.Automata.PDA

section Reindex

variable {State State' Symbol Γ Γ' : Type*}

private def mapOp (e : Γ → Γ') : MPDA.Op 1 Γ → MPDA.Op 1 Γ'
  | .nop => .nop
  | .push i γ => .push i (e γ)
  | .pop i γ => .pop i (e γ)

private theorem mapOp_symm_apply (e : Γ ≃ Γ') (op : MPDA.Op 1 Γ') :
    mapOp e (mapOp e.symm op) = op := by
  cases op <;> simp [mapOp]

private theorem mapOp_apply_symm (e : Γ ≃ Γ') (op : MPDA.Op 1 Γ) :
    mapOp e.symm (mapOp e op) = op := by
  cases op <;> simp [mapOp]

private def mapStacks (e : Γ → Γ') (σ : MPDA.Stacks 1 Γ) : MPDA.Stacks 1 Γ' :=
  fun i => (σ i).map e

private theorem mapStacks_injective {e : Γ ≃ Γ'} : Function.Injective (mapStacks e) :=
  fun _ _ h => funext fun i => List.map_injective_iff.mpr e.injective (congrFun h i)

private theorem mapStacks_update (e : Γ → Γ') (σ : MPDA.Stacks 1 Γ) (i : Fin 1) (s : List Γ) :
    mapStacks e (Function.update σ i s) = Function.update (mapStacks e σ) i (s.map e) := by
  funext j
  by_cases h : j = i <;> simp [mapStacks, h]

private theorem mapOp_apply_iff (e : Γ ≃ Γ') {op : MPDA.Op 1 Γ} {σ σ' : MPDA.Stacks 1 Γ} :
    (mapOp e op).Apply (mapStacks e σ) (mapStacks e σ') ↔ op.Apply σ σ' := by
  cases op with
  | nop =>
    simp only [mapOp, MPDA.Op.apply_nop]
    exact mapStacks_injective.eq_iff
  | push i γ =>
    rw [mapOp, MPDA.Op.apply_push, MPDA.Op.apply_push,
      show e γ :: mapStacks e σ i = (γ :: σ i).map e from rfl, ← mapStacks_update]
    exact mapStacks_injective.eq_iff
  | pop i γ =>
    rw [mapOp, MPDA.Op.apply_pop, MPDA.Op.apply_pop,
      show e γ :: mapStacks e σ' i = (γ :: σ' i).map e from rfl, ← mapStacks_update]
    exact mapStacks_injective.eq_iff

/-- Reindex the control states and stack alphabet of a `PDA` along equivalences. -/
private def reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    PDA State' Symbol Γ' where
  Tr q μ q' := M.Tr (eS.symm q) (μ.1, mapOp eΓ.symm μ.2) (eS.symm q')
  start := eS '' M.start
  accept := eS '' M.accept

private theorem reindex_reindex_symm (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') : (M.reindex eS eΓ).reindex eS.symm eΓ.symm = M := by
  rcases M with ⟨⟨⟨Tr⟩, start, accept⟩⟩
  dsimp only [reindex]
  congr 1
  congr 1
  · congr 1
    funext q μ q'
    simp [mapOp_apply_symm]
  · simp [Set.image_image]
  · simp [Set.image_image]

private theorem language_subset_reindex (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') : Acceptor.language M ≤ Acceptor.language (M.reindex eS eΓ) := by
  have hlift : ∀ {c c' : MPDA.Config 1 State Γ} {μs}, M.configLTS.MTr c μs c' →
      (M.reindex eS eΓ).configLTS.MTr ⟨eS c.state, mapStacks eΓ c.contents⟩
        (μs.map fun μ => (μ.1, mapOp eΓ μ.2)) ⟨eS c'.state, mapStacks eΓ c'.contents⟩ := by
    intro c c' μs h
    induction h with
    | refl => exact .refl
    | stepL htr _ ih =>
      obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
      exact .stepL (MPDA.configLTS_tr.mpr ⟨by simpa [reindex, mapOp_apply_symm] using hctr,
        (mapOp_apply_iff eΓ).mpr happ⟩) ih
  intro xs hacc
  obtain ⟨s, hs, s', hs', μs, hred, hrun⟩ := (PDA.accepts_iff M xs).mp hacc
  have hempty : mapStacks eΓ (MPDA.Stacks.empty : MPDA.Stacks 1 Γ) = MPDA.Stacks.empty :=
    funext fun _ => rfl
  exact (PDA.accepts_iff _ xs).mpr ⟨eS s, ⟨s, hs, rfl⟩, eS s', ⟨s', hs', rfl⟩,
    μs.map fun μ => (μ.1, mapOp eΓ μ.2), by simpa [Function.comp_def] using hred,
    by simpa [hempty] using hlift hrun⟩

private theorem language_reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    Acceptor.language (M.reindex eS eΓ) = Acceptor.language M := by
  have h := language_subset_reindex (M.reindex eS eΓ) eS.symm eΓ.symm
  rw [reindex_reindex_symm] at h
  exact le_antisymm h (language_subset_reindex M eS eΓ)

private theorem reindex_finiteTransitions (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') (hfin : M.FiniteTransitions) : (M.reindex eS eΓ).FiniteTransitions := by
  refine (hfin.image fun t =>
    ⟨eS t.src, t.symbol, mapOp eΓ t.op, eS t.dst⟩).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  refine ⟨⟨eS.symm src, sym, mapOp eΓ.symm op, eS.symm dst⟩, ht, ?_⟩
  simp [mapOp_symm_apply]

end Reindex

end Cslib.Automata.PDA

/-! ### Part 1: Context-free grammar to pushdown automaton -/

namespace ContextFreeGrammar

variable {T : Type*}

/-- The grammar symbols (terminals and nonterminals) appearing as the start symbol or in some rule
of `g`. Because `g.rules` is a `Finset`, this type is always finite even when `T` or `g.NT` is
infinite. -/
abbrev ActiveSymbol (g : ContextFreeGrammar T) : Type _ :=
  {s : Symbol T g.NT // s = .nonterminal g.initial ∨
    ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}

/-- `g.ActiveSymbol` is always finite. -/
instance (g : ContextFreeGrammar T) : Finite g.ActiveSymbol := by
  classical
  let syms : Finset (Symbol T g.NT) :=
    insert (.nonterminal g.initial)
      (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)
  have hfin : ({s : Symbol T g.NT | s = .nonterminal g.initial ∨
      ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}).Finite := by
    refine syms.finite_toSet.subset ?_
    intro s hs
    rcases hs with rfl | ⟨r, hr, rfl | hmem⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hmem)⟩)
  exact hfin.to_subtype

/-- Lift the right-hand side of a rule `r ∈ g.rules` into `g.ActiveSymbol`. -/
private def liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : List g.ActiveSymbol :=
  r.output.attach.map fun ⟨s, hs⟩ => ⟨s, Or.inr ⟨r, hr, Or.inr hs⟩⟩

private theorem map_val_liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : (g.liftOutput r hr).map Subtype.val = r.output := by
  refine List.ext_getElem (by simp [liftOutput]) fun i hi _ => ?_
  simp [liftOutput]

/-- The stack-replacement rules simulating `g` top-down on a single-state stack:
* For each production `r ∈ g.rules`, pop `.nonterminal r.input` on ε and push `r.output`.
* For each active terminal `a`, pop `.terminal a` while reading `some a` and push `[]`. -/
def toPushdownRules (g : ContextFreeGrammar T) :
    Set (PushdownRule Unit T g.ActiveSymbol) :=
  {p | (∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
      p = ⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (), g.liftOutput r hr⟩) ∨
    (∃ (a : T) (ha : ∃ r ∈ g.rules, Symbol.terminal a ∈ r.output),
      p = ⟨(), some a, ⟨.terminal a, Or.inr (let ⟨r, hr, h⟩ := ha; ⟨r, hr, Or.inr h⟩)⟩, (), []⟩)}

/-- Characterization of membership in `g.toPushdownRules`: a rule is either an ε-expansion of a
production `r ∈ g.rules` or a terminal-matching pop of an active terminal `a`. -/
theorem mem_toPushdownRules {g : ContextFreeGrammar T} {p : PushdownRule Unit T g.ActiveSymbol} :
    p ∈ g.toPushdownRules ↔
      (∃ r ∈ g.rules, p.label = none ∧ p.pop.val = .nonterminal r.input ∧
        p.push.map Subtype.val = r.output) ∨
      (∃ a : T, p.label = some a ∧ p.pop.val = .terminal a ∧ p.push = []) := by
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨a, -, rfl⟩)
    · exact Or.inl ⟨r, hr, rfl, rfl, map_val_liftOutput g r hr⟩
    · exact Or.inr ⟨a, rfl, rfl, rfl⟩
  · rintro (⟨r, hr, hlab, hpop, hpush⟩ | ⟨a, hlab, hpop, hpush⟩)
    · refine Or.inl ⟨r, hr, PushdownRule.ext rfl hlab (Subtype.ext hpop) rfl ?_⟩
      exact List.map_injective_iff.mpr Subtype.val_injective
        (hpush.trans (map_val_liftOutput g r hr).symm)
    · have ha : ∃ r ∈ g.rules, Symbol.terminal a ∈ r.output := by
        rcases p.pop.property with h | ⟨r, hr, h | h⟩
        · cases hpop.symm.trans h
        · cases hpop.symm.trans h
        · exact ⟨r, hr, hpop ▸ h⟩
      exact Or.inr ⟨a, ha, PushdownRule.ext rfl hlab (Subtype.ext hpop) rfl hpush⟩

private theorem toPushdownRules_finite (g : ContextFreeGrammar T) : g.toPushdownRules.Finite := by
  let f₁ : g.rules → PushdownRule Unit T g.ActiveSymbol :=
    fun ⟨r, hr⟩ =>
      ⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (), g.liftOutput r hr⟩
  let f₂ : g.ActiveSymbol → Option (PushdownRule Unit T g.ActiveSymbol) :=
    fun ⟨s, hs⟩ => match s, hs with
      | .terminal a, ha => some ⟨(), some a, ⟨.terminal a, ha⟩, (), []⟩
      | .nonterminal _, _ => none
  have h₁ : (Set.range f₁).Finite := Set.finite_range f₁
  have h₂ : {p | some p ∈ Set.range f₂}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_range f₂).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp))
      (fun _ _ _ _ h => Option.some.inj h)
  refine (h₁.union h₂).subset ?_
  intro p hp
  rcases hp with ⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inl ⟨⟨r, hr⟩, rfl⟩
  · exact Or.inr ⟨⟨.terminal a, Or.inr (let ⟨r, hr, h⟩ := ha; ⟨r, hr, Or.inr h⟩)⟩, rfl⟩

/-- The subtype of pushdown rules of a context-free grammar is always finite. -/
instance (g : ContextFreeGrammar T) : Finite g.toPushdownRules :=
  g.toPushdownRules_finite.to_subtype

/-- The finite one-stack `PDA` simulating a context-free grammar `g` by top-down leftmost
expansion. -/
def toPDA (g : ContextFreeGrammar T) :
    PDA (Option (PushdownRule.SimState g.toPushdownRules)) T g.ActiveSymbol :=
  ⟨(PushdownRule.compileMPDA g.toPushdownRules {()} {()}).prependPush
    ⟨.nonterminal g.initial, Or.inl rfl⟩⟩

/-- `g.toPDA` always has finitely many transitions. -/
theorem toPDA_finiteTransitions (g : ContextFreeGrammar T) : g.toPDA.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions
    (by rw [PushdownRule.compileMPDA_start]; exact (Set.finite_singleton ()).image _)
    (PushdownRule.compileMPDA_finiteTransitions {()} {()} g.toPushdownRules_finite)

private theorem replaceLTS_append_right {g : ContextFreeGrammar T} {τ : List g.ActiveSymbol}
    {c₁ c₂ : MPDA.Config 1 Unit g.ActiveSymbol} {νs : List (Option T)}
    (h : (PushdownRule.replaceLTS g.toPushdownRules).MTr c₁ νs c₂) :
    (PushdownRule.replaceLTS g.toPushdownRules).MTr
      ⟨(), MPDA.Stacks.single (c₁.contents 0 ++ τ)⟩ νs
      ⟨(), MPDA.Stacks.single (c₂.contents 0 ++ τ)⟩ := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    obtain ⟨r, hr, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    exact .stepL (PushdownRule.replaceLTS_tr.mpr ⟨r, hr, rfl, rfl, rfl, tail ++ τ,
      by simp [MPDA.Stacks.single, htop], by simp [MPDA.Stacks.single, hnext]⟩) ih

private theorem replaceLTS_append_split {g : ContextFreeGrammar T} :
    ∀ {νs : List (Option T)} {α β : List g.ActiveSymbol},
      (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single (α ++ β)⟩ νs ⟨(), MPDA.Stacks.single []⟩ →
      ∃ νs₁ νs₂, νs = νs₁ ++ νs₂ ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single α⟩ νs₁ ⟨(), MPDA.Stacks.single []⟩ ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single β⟩ νs₂ ⟨(), MPDA.Stacks.single []⟩
  | νs, [], β, h => ⟨[], νs, rfl, .refl, h⟩
  | [], x :: α, β, h => by
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ h)) 0
    simp [MPDA.Stacks.single] at hEq
  | a :: νs, x :: α, β, h => by
    obtain ⟨c₂, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    obtain ⟨r, hr, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    simp only [MPDA.Stacks.single, List.cons_append, List.cons.injEq] at htop
    obtain ⟨rfl, rfl⟩ := htop
    have hc₂ : c₂ = ⟨(), MPDA.Stacks.single ((r.push ++ α) ++ β)⟩ :=
      MPDA.Config.ext rfl (MPDA.Stacks.eq_single_iff.mpr (by simpa [List.append_assoc] using hnext))
    obtain ⟨νs₁, νs₂, rfl, h₁, h₂⟩ := replaceLTS_append_split (hc₂ ▸ hrest)
    exact ⟨r.label :: νs₁, νs₂, rfl,
      .stepL (PushdownRule.replaceLTS_tr.mpr ⟨r, hr, rfl, rfl, rfl, α, rfl, rfl⟩) h₁, h₂⟩

private theorem replaceLTS_of_terminals {g : ContextFreeGrammar T} :
    ∀ {σ : List g.ActiveSymbol} {w : List T},
      σ.map Subtype.val = w.map Symbol.terminal →
      (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single σ⟩ (w.map some) ⟨(), MPDA.Stacks.single []⟩
  | [], [], _ => .refl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | s :: σ, a :: w, h => by
    obtain ⟨hs, htail⟩ := List.cons.inj h
    exact .stepL (PushdownRule.replaceLTS_tr.mpr ⟨⟨(), some a, s, (), []⟩,
      mem_toPushdownRules.mpr (Or.inr ⟨a, rfl, hs, rfl⟩), rfl, rfl, rfl, σ, rfl, rfl⟩)
      (replaceLTS_of_terminals htail)

private theorem derives_of_replaceLTS_mTr {g : ContextFreeGrammar T}
    {c₁ c₂ : MPDA.Config 1 Unit g.ActiveSymbol} {νs : List (Option T)}
    (h : (PushdownRule.replaceLTS g.toPushdownRules).MTr c₁ νs c₂) :
    g.Derives ((c₁.contents 0).map Subtype.val)
      (νs.reduceOption.map Symbol.terminal ++ (c₂.contents 0).map Subtype.val) := by
  induction h with
  | refl => exact .refl _
  | stepL htr _ ih =>
    obtain ⟨p, hp, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    rw [htop, List.map_cons]
    rw [hnext, List.map_append] at ih
    rcases mem_toPushdownRules.mp hp with ⟨r, hr, hlab, hpop, hout⟩ | ⟨b, hlab, hpop, hpush⟩
    · rw [hlab, hpop]
      exact (show g.Produces (.nonterminal r.input :: tail.map Subtype.val)
        (r.output ++ tail.map Subtype.val) from ⟨r, hr, .head _⟩).trans_derives (hout ▸ ih)
    · simpa [hlab, hpop, hpush, List.reduceOption] using ih.append_left [.terminal b]

private theorem replaceLTS_mTr_of_derives {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    ∀ {σ : List g.ActiveSymbol} {w : List T}, σ.map Subtype.val = u →
      (∀ τ : List g.ActiveSymbol, τ.map Subtype.val = v →
        ∃ νs : List (Option T), νs.reduceOption = w ∧
          (PushdownRule.replaceLTS g.toPushdownRules).MTr
            ⟨(), MPDA.Stacks.single τ⟩ νs ⟨(), MPDA.Stacks.single []⟩) →
      ∃ νs : List (Option T), νs.reduceOption = w ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single σ⟩ νs ⟨(), MPDA.Stacks.single []⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hσ hbase => hbase _ hσ
  | @head u₁ u₂ hprod _ ih =>
    intro σ w hσ hbase
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.map_eq_append_iff.mp (hpq ▸ hσ)
    obtain ⟨σ_p, σ_mid, rfl, hσp, hσmid⟩ := List.map_eq_append_iff.mp hσ₁
    obtain ⟨s_r, rfl, hs_r⟩ := List.map_eq_singleton_iff.mp hσmid
    obtain ⟨νs, hred, hrun⟩ := ih (σ := σ_p ++ g.liftOutput r hr ++ σ₂)
      (by simp [hσp, map_val_liftOutput, hσ₂]) hbase
    obtain ⟨νs₁, νs₂, rfl, hrun₁, hrun₂⟩ :=
      replaceLTS_append_split (by rwa [List.append_assoc] at hrun)
    have hstep : (PushdownRule.replaceLTS g.toPushdownRules).Tr
        ⟨(), MPDA.Stacks.single (s_r :: σ₂)⟩ none
        ⟨(), MPDA.Stacks.single (g.liftOutput r hr ++ σ₂)⟩ :=
      PushdownRule.replaceLTS_tr.mpr ⟨⟨(), none, s_r, (), g.liftOutput r hr⟩,
        mem_toPushdownRules.mpr (Or.inl ⟨r, hr, rfl, hs_r, map_val_liftOutput g r hr⟩),
        rfl, rfl, rfl, σ₂, rfl, rfl⟩
    refine ⟨νs₁ ++ none :: νs₂,
      by simpa [List.reduceOption_append, List.reduceOption] using hred, ?_⟩
    rw [List.append_assoc, List.singleton_append]
    exact (replaceLTS_append_right hrun₁).comp _ (.stepL hstep hrun₂)

/-- `ContextFreeGrammar.toPDA` generates the exact same language as `g`. -/
theorem language_toPDA (g : ContextFreeGrammar T) : Acceptor.language g.toPDA = g.language := by
  ext w
  rw [Acceptor.mem_language, ContextFreeGrammar.mem_language_iff]
  simp only [Acceptor.Accepts, toPDA, MPDA.prependPush_start, MPDA.prependPush_accept,
    PushdownRule.compileMPDA_accept, Set.mem_singleton_iff, Set.mem_image]
  let s₀ : g.ActiveSymbol := ⟨.nonterminal g.initial, Or.inl rfl⟩
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨_, -, rfl⟩, rfl⟩, hrun⟩
    obtain ⟨_, hs₀, hrun'⟩ := MPDA.prependPush_inputLTS_sMTr_iff.mp hrun
    obtain ⟨⟨⟩, -, rfl⟩ := by simpa using hs₀
    obtain ⟨νs, hred, hmtr⟩ := LTS.sMTr_map_some_iff.mp
      ((PushdownRule.compileMPDA_sMTr_iff g.toPushdownRules {()} {()}).mp hrun')
    simpa [s₀, hred, MPDA.Stacks.single, MPDA.Stacks.empty] using derives_of_replaceLTS_mTr hmtr
  · intro hder
    obtain ⟨νs, hred, hmtr⟩ := replaceLTS_mTr_of_derives hder (σ := [s₀]) (w := w) rfl
      fun τ hτ => ⟨w.map some, by simp [List.reduceOption], replaceLTS_of_terminals hτ⟩
    exact ⟨none, rfl, some (.ready ()), ⟨.ready (), ⟨(), trivial, rfl⟩, rfl⟩,
      MPDA.prependPush_inputLTS_sMTr_iff.mpr ⟨.ready (),
        by rw [PushdownRule.compileMPDA_start]; exact ⟨(), rfl, rfl⟩,
        (PushdownRule.compileMPDA_sMTr_iff g.toPushdownRules {()} {()}).mpr
          (LTS.sMTr_map_some_iff.mpr ⟨νs, hred, by rwa [← MPDA.Stacks.empty_eq_single] at hmtr⟩)⟩⟩

end ContextFreeGrammar

/-! ### Part 2: Pushdown automaton to context-free grammar -/

namespace Cslib.Automata

namespace PDA

section ToCFG

variable {State : Type} {T Γ : Type*}

private def optTerm {N : Type*} (a : Option T) : List (Symbol T N) :=
  match a with
  | none => []
  | some b => [.terminal b]

private theorem optTerm_eq_map {N : Type*} (a : Option T) :
    optTerm (N := N) a = (Option.toList a).map Symbol.terminal := by
  cases a <;> rfl

open Classical in
/-- The finite rule set of `M.toCFG hfin`. -/
private noncomputable def toCFGRules (M : PDA State T Γ) [Finite State]
    (hfin : M.FiniteTransitions) : Finset (ContextFreeRule T (Option (State × State))) :=
  let Tfin := hfin.toFinset
  let Fstart : Finset (ContextFreeRule T (Option (State × State))) :=
    ((Set.toFinite M.start).prod (Set.toFinite M.accept)).toFinset.image
      fun ⟨s, t⟩ => ⟨none, [.nonterminal (some (s, t))]⟩
  let Frefl : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set State)).toFinset.image
      fun p => ⟨some (p, p), []⟩
  let Fcomp : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set (State × State × State))).toFinset.image
      fun ⟨p, q, r⟩ =>
        ⟨some (p, r), [.nonterminal (some (p, q)), .nonterminal (some (q, r))]⟩
  let Fnop : Finset (ContextFreeRule T (Option (State × State))) :=
    Tfin.biUnion fun t =>
      match t.op with
      | .nop => {⟨some (t.src, t.dst), optTerm t.symbol⟩}
      | _ => ∅
  let FpushPop : Finset (ContextFreeRule T (Option (State × State))) :=
    (Tfin ×ˢ Tfin).biUnion fun ⟨t₁, t₂⟩ =>
      match t₁.op, t₂.op with
      | .push 0 γ₁, .pop 0 γ₂ =>
        if γ₁ = γ₂ then
          {⟨some (t₁.src, t₂.dst),
            optTerm t₁.symbol ++ [.nonterminal (some (t₁.dst, t₂.src))] ++ optTerm t₂.symbol⟩}
        else ∅
      | _, _ => ∅
  Fstart ∪ Frefl ∪ Fcomp ∪ Fnop ∪ FpushPop

/-- The context-free grammar associated with a finite-state, finite-transition one-stack `PDA`.
Nonterminals are `none` (the start symbol) and `some (p, q)` (representing balanced runs from
control state `p` to control state `q`). -/
noncomputable def toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    ContextFreeGrammar T where
  NT := Option (State × State)
  initial := none
  rules := toCFGRules M hfin

private theorem mem_toCFG_rules {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {r : ContextFreeRule T (Option (State × State))} :
    r ∈ (M.toCFG hfin).rules ↔
      (∃ s ∈ M.start, ∃ t ∈ M.accept, r = ⟨none, [.nonterminal (some (s, t))]⟩) ∨
      (∃ p : State, r = ⟨some (p, p), []⟩) ∨
      (∃ p q r' : State,
        r = ⟨some (p, r'), [.nonterminal (some (p, q)), .nonterminal (some (q, r'))]⟩) ∨
      (∃ p q a, M.Tr p (a, .nop) q ∧ r = ⟨some (p, q), optTerm a⟩) ∨
      (∃ p₁ p₂ p₃ p₄ a b γ, M.Tr p₁ (a, .push 0 γ) p₂ ∧ M.Tr p₃ (b, .pop 0 γ) p₄ ∧
        r = ⟨some (p₁, p₄), optTerm a ++ [.nonterminal (some (p₂, p₃))] ++ optTerm b⟩) := by
  classical
  change r ∈ toCFGRules M hfin ↔ _
  dsimp only [toCFGRules]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Set.Finite.mem_toFinset]
  constructor
  · rintro ((((⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ | ⟨p, -, rfl⟩) | ⟨⟨p, q, r'⟩, -, rfl⟩) |
        ⟨t, ht, hmem⟩) | ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hmem⟩)
    · exact Or.inl ⟨s, hs, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, q, r', rfl⟩))
    · cases hop : t.op with
      | push _ _ | pop _ _ => simp [hop] at hmem
      | nop =>
        have ht' : M.Tr t.src (t.symbol, t.op) t.dst := (Set.Finite.mem_toFinset _).mp ht
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.src, t.dst, t.symbol, hop ▸ ht',
          by simpa [hop] using hmem⟩)))
    · cases hop₁ : t₁.op with
      | nop | pop _ _ => simp [hop₁] at hmem
      | push i₁ γ₁ =>
        obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
        cases hop₂ : t₂.op with
        | nop | push _ _ => simp [hop₁, hop₂] at hmem
        | pop i₂ γ₂ =>
          obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
          simp only [hop₁, hop₂] at hmem
          split_ifs at hmem with hγ
          · subst hγ
            have h₁ : M.Tr t₁.src (t₁.symbol, t₁.op) t₁.dst := (Set.Finite.mem_toFinset _).mp ht₁
            have h₂ : M.Tr t₂.src (t₂.symbol, t₂.op) t₂.dst := (Set.Finite.mem_toFinset _).mp ht₂
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨t₁.src, t₁.dst, t₂.src, t₂.dst, t₁.symbol, t₂.symbol, γ₁, hop₁ ▸ h₁, hop₂ ▸ h₂,
                Finset.mem_singleton.mp hmem⟩)))
          · simp at hmem
  · rintro (⟨s, hs, t, ht, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, r', rfl⟩ | ⟨p, q, a, htr, rfl⟩ |
        ⟨p₁, p₂, p₃, p₄, a, b, γ, h₁, h₂, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(s, t), ⟨hs, ht⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, trivial, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨(p, q, r'), trivial, rfl⟩))
    · exact Or.inl (Or.inr ⟨⟨p, a, .nop, q⟩, (Set.Finite.mem_toFinset _).mpr htr,
        Finset.mem_singleton_self _⟩)
    · exact Or.inr ⟨(⟨p₁, a, .push 0 γ, p₂⟩, ⟨p₃, b, .pop 0 γ, p₄⟩),
        ⟨(Set.Finite.mem_toFinset _).mpr h₁, (Set.Finite.mem_toFinset _).mpr h₂⟩, by simp⟩

private theorem toCFG_produces_of_mem {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {A : Option (State × State)}
    {out : List (Symbol T (Option (State × State)))} (h : ⟨A, out⟩ ∈ (M.toCFG hfin).rules) :
    (M.toCFG hfin).Produces [.nonterminal A] out :=
  ⟨⟨A, out⟩, h, ContextFreeRule.Rewrites.input_output⟩

private theorem toCFG_produces_comp {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) (p q r : State) :
    (M.toCFG hfin).Produces [.nonterminal (some (p, r))]
      [.nonterminal (some (p, q)), .nonterminal (some (q, r))] :=
  toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr (Or.inr (Or.inr (Or.inl ⟨p, q, r, rfl⟩))))

private theorem derives_of_wellNested {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {w : List (Option T × MPDA.Op 1 Γ)} (hw : MPDA.WellNested w) :
    ∀ {p q : State}, M.MTr p w q →
      (M.toCFG hfin).Derives [.nonterminal (some (p, q))]
        ((w.map Prod.fst).reduceOption.map Symbol.terminal) := by
  induction hw with
  | nil =>
    intro p q hm
    obtain rfl := LTS.MTr.nil_eq _ hm
    exact (toCFG_produces_of_mem hfin
      ((mem_toCFG_rules hfin).mpr (Or.inr (Or.inl ⟨p, rfl⟩)))).single
  | @nop a w _ ih =>
    intro p q hm
    obtain ⟨p₁, htr, hrest⟩ := LTS.MTr.cons_iff.mp hm
    have hfirst : (M.toCFG hfin).Derives [.nonterminal (some (p, p₁))] (optTerm a) :=
      (toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₁, a, htr, rfl⟩)))))).single
    have hcomb := (toCFG_produces_comp hfin p p₁ q).trans_derives
      (ContextFreeGrammar.Derives.append hfirst (ih hrest))
    cases a <;> simpa [optTerm] using hcomb
  | @pushPop a b i γ w₁ w₂ _ _ ih₁ ih₂ =>
    intro p q hm
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨p₁, hpush, hrest⟩ := LTS.MTr.cons_iff.mp hm
    obtain ⟨p₂, hm₁, hrest⟩ := LTS.MTr.split hrest
    obtain ⟨p₃, hpop, hm₂⟩ := LTS.MTr.cons_iff.mp hrest
    have hpp := toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, p₁, p₂, p₃, a, b, γ, hpush, hpop, rfl⟩)))))
    have hleft := hpp.trans_derives (((ih₁ hm₁).append_left (optTerm a)).append_right (optTerm b))
    have hcomb := (toCFG_produces_comp hfin p p₃ q).trans_derives
      (ContextFreeGrammar.Derives.append hleft (ih₂ hm₂))
    have hred : (((a, MPDA.Op.push 0 γ) :: (w₁ ++ (b, MPDA.Op.pop 0 γ) :: w₂)).map
        Prod.fst).reduceOption = Option.toList a ++ (w₁.map Prod.fst).reduceOption ++
          Option.toList b ++ (w₂.map Prod.fst).reduceOption := by
      cases a <;> cases b <;> simp [List.reduceOption, List.append_assoc]
    rw [hred]
    simpa [optTerm_eq_map, List.map_append, List.append_assoc] using hcomb

/-- Semantic interpretation of a single symbol of `M.toCFG`. -/
private def EvalSym (M : PDA State T Γ) : Symbol T (Option (State × State)) → List T → Prop
  | .terminal a, xs => xs = [a]
  | .nonterminal none, xs => Acceptor.Accepts M xs
  | .nonterminal (some (p, q)), xs =>
      M.inputLTS.SMTr ⟨p, MPDA.Stacks.empty⟩ (xs.map some) ⟨q, MPDA.Stacks.empty⟩

/-- Semantic interpretation of a sentential form of `M.toCFG`: concatenates the accepted /
balanced-run words of its symbols. -/
private def Eval (M : PDA State T Γ) :
    List (Symbol T (Option (State × State))) → List T → Prop
  | [], xs => xs = []
  | s :: u, xs => ∃ x y, xs = x ++ y ∧ EvalSym M s x ∧ Eval M u y

private theorem eval_map_terminal (M : PDA State T Γ) :
    ∀ xs : List T, Eval M (xs.map Symbol.terminal) xs
  | [] => rfl
  | a :: xs => ⟨[a], xs, rfl, rfl, eval_map_terminal M xs⟩

private theorem eval_append {M : PDA State T Γ} :
    ∀ {u v : List (Symbol T (Option (State × State)))} {xs : List T},
      Eval M (u ++ v) xs ↔ ∃ x y, xs = x ++ y ∧ Eval M u x ∧ Eval M v y
  | [], v, xs => ⟨fun h => ⟨[], xs, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩
  | s :: u, v, xs => by
    constructor
    · rintro ⟨x₁, ys, rfl, hs, h⟩
      obtain ⟨x₂, y, rfl, hx₂, hy⟩ := eval_append.mp h
      exact ⟨x₁ ++ x₂, y, by simp [List.append_assoc], ⟨x₁, x₂, rfl, hs, hx₂⟩, hy⟩
    · rintro ⟨_, y, rfl, ⟨x₁, x₂, rfl, hs, hx₂⟩, hy⟩
      exact ⟨x₁, x₂ ++ y, by simp [List.append_assoc], hs, eval_append.mpr ⟨x₂, y, rfl, hx₂, hy⟩⟩

private theorem eval_optTerm_iff {M : PDA State T Γ} {a : Option T} {xs : List T} :
    Eval M (optTerm a) xs ↔ xs = Option.toList a := by
  cases a <;> simp [optTerm, Eval, EvalSym]

private theorem eval_of_rule {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {r : ContextFreeRule T (Option (State × State))} (hr : r ∈ (M.toCFG hfin).rules)
    {xs : List T} (h : Eval M r.output xs) : Eval M [.nonterminal r.input] xs := by
  rcases (mem_toCFG_rules hfin).mp hr with
    ⟨s, hs, t, ht, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, r', rfl⟩ | ⟨p, q, a, htr, rfl⟩ |
      ⟨p₁, p₂, p₃, p₄, a, b, γ, h₁, h₂, rfl⟩
  · obtain ⟨x, y, rfl, hrun, rfl⟩ := h
    exact ⟨x, [], by simp, ⟨s, hs, t, ht, hrun⟩, rfl⟩
  · subst h
    exact ⟨[], [], rfl, LTS.SMTr.refl _ _, rfl⟩
  · obtain ⟨x₁, ys, rfl, hrun₁, x₂, y, rfl, hrun₂, rfl⟩ := h
    refine ⟨x₁ ++ x₂, [], by simp, ?_, rfl⟩
    dsimp only [EvalSym]
    rw [List.map_append]
    exact hrun₁.comp hrun₂
  · obtain rfl : xs = Option.toList a := eval_optTerm_iff.mp h
    refine ⟨Option.toList a, [], by simp, MPDA.inputLTS_sMTr_iff.mpr ⟨[(a, .nop)], ?_,
      LTS.MTr.single _ (MPDA.configLTS_tr.mpr ⟨htr, MPDA.Op.apply_nop.mpr rfl⟩)⟩, rfl⟩
    cases a <;> rfl
  · obtain ⟨xy, z, rfl, hxy, hz⟩ := eval_append.mp h
    obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp hxy
    obtain rfl : x = Option.toList a := eval_optTerm_iff.mp hx
    obtain rfl : z = Option.toList b := eval_optTerm_iff.mp hz
    obtain ⟨ym, yn, rfl, hmid, rfl⟩ := hy
    obtain ⟨μs, hred, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp hmid
    have hfull_wn : MPDA.WellNested ((a, MPDA.Op.push 0 γ) :: (μs ++ [(b, MPDA.Op.pop 0 γ)])) :=
      .pushPop (MPDA.wellNested_of_configLTS_mTr_one hrun) .nil
    have hfull_ctrl : M.MTr p₁ ((a, MPDA.Op.push 0 γ) :: (μs ++ [(b, MPDA.Op.pop 0 γ)])) p₄ :=
      .stepL h₁ ((MPDA.configLTS_mTr_state hrun).comp _ (LTS.MTr.single _ h₂))
    refine ⟨Option.toList a ++ ym ++ Option.toList b, [], by simp,
      MPDA.inputLTS_sMTr_iff.mpr ⟨_, ?_, hfull_wn.configLTS_mTr hfull_ctrl MPDA.Stacks.empty⟩, rfl⟩
    cases a <;> cases b <;> simp [List.reduceOption_append, hred]

private theorem eval_of_produces {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {u v : List (Symbol T (Option (State × State)))} (hp : (M.toCFG hfin).Produces u v)
    {xs : List T} (h : Eval M v xs) : Eval M u xs := by
  obtain ⟨r, hr, hrw⟩ := hp
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨xy, z, rfl, hxy, hz⟩ := eval_append.mp h
  obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp hxy
  exact eval_append.mpr ⟨x ++ y, z, rfl,
    eval_append.mpr ⟨x, y, rfl, hx, eval_of_rule hfin hr hy⟩, hz⟩

/-- `PDA.toCFG` generates the exact same language as `M`. -/
theorem language_toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    (M.toCFG hfin).language = Acceptor.language M := by
  ext xs
  rw [ContextFreeGrammar.mem_language_iff, Acceptor.mem_language]
  constructor
  · intro hder
    have heval : Eval M [.nonterminal none] xs := by
      suffices ∀ u : List (Symbol T (Option (State × State))),
          (M.toCFG hfin).Derives u (xs.map Symbol.terminal) → Eval M u xs from
        this [.nonterminal none] hder
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact eval_map_terminal M xs
      | head hp _ ih => exact eval_of_produces hfin hp ih
    simp only [Eval, EvalSym] at heval
    obtain ⟨x, y, rfl, hacc, rfl⟩ := heval
    simpa using hacc
  · intro hacc
    obtain ⟨s, hs, t, ht, μs, hred, hrun⟩ := (PDA.accepts_iff M xs).mp hacc
    have hstart := toCFG_produces_of_mem hfin
      ((mem_toCFG_rules hfin).mpr (Or.inl ⟨s, hs, t, ht, rfl⟩))
    change (M.toCFG hfin).Derives [.nonterminal none] (xs.map Symbol.terminal)
    simpa [hred] using hstart.trans_derives
      (derives_of_wellNested hfin (MPDA.wellNested_of_configLTS_mTr_one hrun)
        (MPDA.configLTS_mTr_state hrun))

end ToCFG

/-- Every language accepted by a finite-state, finite-transition `PDA` (with states in any
universe) is context-free. -/
theorem isContextFree_language {State T Γ : Type*} [Finite State] (M : PDA State T Γ)
    (hfin : M.FiniteTransitions) : (Acceptor.language M).IsContextFree := by
  obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin State
  refine ⟨(M.reindex eS (Equiv.refl Γ)).toCFG
    (M.reindex_finiteTransitions eS (Equiv.refl Γ) hfin), ?_⟩
  rw [language_toCFG, language_reindex]

end PDA

end Cslib.Automata

/-! ### Equivalence theorems for context-free languages -/

section Equivalences

variable {T : Type*} {L : Language T}

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pda :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin (Option (PushdownRule.SimState g.toPushdownRules))
    obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin g.ActiveSymbol
    refine ⟨Fin nS, Fin nΓ, inferInstance, inferInstance, g.toPDA.reindex eS eΓ,
      g.toPDA.reindex_finiteTransitions eS eΓ g.toPDA_finiteTransitions, ?_⟩
    rw [PDA.language_reindex, ContextFreeGrammar.language_toPDA]
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨M.toCFG hfin, M.language_toCFG hfin⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pdaFinalState :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  constructor
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option (Option State), Option Γ, inferInstance, inferInstance, M.toFinalState,
      M.toFinalState_finiteTransitions (Set.toFinite _) (Set.toFinite _) hfin,
      M.language_toFinalState⟩
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Γ, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, M.language_toPDA⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol) with finitely many
transitions. -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  constructor
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Option Γ, inferInstance, inferInstance, M.toEmptyStack,
      M.toEmptyStack_finiteTransitions (Set.toFinite _) hfin, M.language_toEmptyStack⟩
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Γ, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, M.language_toPDA⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack), as in [AutebertBerstelBoasson1997, Section 5.1] and
[Hopcroft2006, Sections 6.2–6.3]. -/
theorem Language.isContextFree_iff_exists_pda_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack). -/
theorem Language.isContextFree_iff_exists_pdaFinalState_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaFinalState]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol). -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaEmptyStack]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ =>
      ⟨S, Γ, hS, hΓ, M, PDA.EmptyStack.FiniteTransitions.of_finite M, hL⟩⟩

end Equivalences
