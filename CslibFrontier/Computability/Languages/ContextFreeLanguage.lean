/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Cslib, `Cslib/Computability/Languages/ContextFreeLanguage.lean`)

public import Mathlib.Computability.ContextFreeGrammar
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.LanguageHom
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Closure properties of context-free languages

Context-free languages are closed under images by word homomorphisms (`Language.Hom`) and under
intersection with regular languages (the Bar-Hillel–Perles–Shamir triple construction), over an
arbitrary alphabet and without requiring normal forms or eliminating `ε`-productions.

These two closure properties establish the converse ("if") direction of the
Chomsky–Schützenberger representation theorem [Autebert, Berstel and Boasson, Section 4.2,
Theorem 4.2][AutebertBerstelBoasson1997].

## Main results

* `Cslib.Language.IsContextFree.image`: the image of a context-free language under a
  `Language.Hom` (including erasing and lengthening homomorphisms) is context-free.
* `Cslib.Language.IsContextFree.inf_isRegular`: the intersection of a context-free language with a
  regular language is context-free.
* `Cslib.Language.IsContextFree.top`: the universal language over a finite alphabet is context-free.
* `Cslib.Language.IsRegular.isContextFree`: every regular language over a finite alphabet is
  context-free.
* `Language.IsContextFree.add`, `Language.IsContextFree.mul`, `Language.IsContextFree.kstar`,
  `Language.IsContextFree.map`: closure of context-free languages under union, concatenation,
  Kleene star, and letter maps [MateescuSalomaa1997Intro, §3.2].

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a
  Synopsis*][MateescuSalomaa1997Intro]
-/

public section

namespace Cslib.Language

open Automata Acceptor

/-! ### Closure under language homomorphisms -/

section HomImage

variable {α β N : Type*}

private def substSym (φ : _root_.Language.Hom α β) : Symbol α N → List (Symbol β N)
  | .terminal a => (φ [a]).map .terminal
  | .nonterminal A => [.nonterminal A]

private def substForm (φ : _root_.Language.Hom α β) (s : List (Symbol α N)) : List (Symbol β N) :=
  s.flatMap (substSym φ)

private theorem substForm_append (φ : _root_.Language.Hom α β) (u v : List (Symbol α N)) :
    substForm φ (u ++ v) = substForm φ u ++ substForm φ v :=
  List.flatMap_append

private theorem substForm_cons (φ : _root_.Language.Hom α β) (s : Symbol α N)
    (v : List (Symbol α N)) :
    substForm φ (s :: v) = substSym φ s ++ substForm φ v :=
  List.flatMap_cons

private theorem substForm_singleton_nonterminal (φ : _root_.Language.Hom α β) (A : N) :
    substForm φ [.nonterminal A] = [.nonterminal A] := rfl

private theorem substForm_map_terminal (φ : _root_.Language.Hom α β) (w : List α) :
    substForm (N := N) φ (w.map .terminal) = (φ w).map .terminal := by
  induction w with
  | nil => simp [substForm]
  | cons a w ih =>
    rw [List.map_cons, substForm_cons, substSym, ih, ← List.map_append,
      ← _root_.Language.Hom.map_cons]

private theorem substForm_eq_append_nonterminal {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {p' q' : List (Symbol β N)} {A : N}
    (h : substForm φ v = p' ++ [.nonterminal A] ++ q') :
    ∃ p q, v = p ++ [.nonterminal A] ++ q ∧ substForm φ p = p' ∧ substForm φ q = q' := by
  induction v generalizing p' with
  | nil => simp [substForm] at h
  | cons s rest ih =>
    cases s with
    | terminal a =>
      rw [substForm_cons, substSym, List.append_assoc, List.singleton_append] at h
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, hpc, hc⟩
      · obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih (by simpa using hc)
        exact ⟨.terminal a :: p₁, q, rfl, by rw [substForm_cons, substSym, hp₁], hq⟩
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hpc hc
          obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih (p' := []) (by simpa using hc.symm)
          exact ⟨.terminal a :: p₁, q, rfl,
            by rw [substForm_cons, substSym, hp₁, hpc, List.append_nil], hq⟩
        | cons x c' =>
          have hmem : x ∈ (φ [a]).map (Symbol.terminal (N := N)) := by
            rw [hpc]
            simp
          have hx : x = .nonterminal A := (List.cons.inj (by simpa using hc)).1.symm
          subst hx
          simp at hmem
    | nonterminal B =>
      rw [substForm_cons, substSym, List.singleton_append] at h
      cases p' with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at h
        obtain ⟨rfl, hq⟩ := h
        exact ⟨[], rest, rfl, rfl, hq⟩
      | cons x p'' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih hrest
        exact ⟨.nonterminal B :: p₁, q, rfl, by rw [substForm_cons, substSym, hp₁]; rfl, hq⟩

private theorem exists_map_terminal_of_substForm_eq_map_terminal {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {w : List β} (h : substForm φ v = w.map .terminal) :
    ∃ u : List α, v = u.map .terminal ∧ φ u = w := by
  induction v generalizing w with
  | nil =>
    have hw : w = [] := List.map_eq_nil_iff.mp h.symm
    exact ⟨[], rfl, by simp [hw]⟩
  | cons s rest ih =>
    cases s with
    | nonterminal B =>
      have hmem : Symbol.nonterminal B ∈ w.map (Symbol.terminal (N := N)) := by
        rw [← h, substForm_cons, substSym]
        simp
      simp at hmem
    | terminal a =>
      rw [substForm_cons, substSym] at h
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h.symm
      have h1 : w₁ = φ [a] :=
        List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
      obtain ⟨u₂, rfl, hu₂⟩ := ih hw₂.symm
      exact ⟨a :: u₂, rfl, by rw [_root_.Language.Hom.map_cons, ← h1, hu₂]⟩

open Classical in
private noncomputable abbrev mapHomGrammar (φ : _root_.Language.Hom α β)
    (g : ContextFreeGrammar α) : ContextFreeGrammar β where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image fun r => ⟨r.input, substForm φ r.output⟩

private theorem derives_mapHomGrammar {φ : _root_.Language.Hom α β} {g : ContextFreeGrammar α}
    {u v : List (Symbol α g.NT)} (h : g.Derives u v) :
    (mapHomGrammar φ g).Derives (substForm φ u) (substForm φ v) := by
  classical
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine ih.trans_produces ⟨⟨r.input, substForm φ r.output⟩, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ hr
    · rw [substForm_append, substForm_append, substForm_singleton_nonterminal,
        substForm_append, substForm_append]
      exact ContextFreeRule.rewrites_of_exists_parts _ (substForm φ p) (substForm φ q)

private theorem exists_derives_of_mapHomGrammar {φ : _root_.Language.Hom α β}
    {g : ContextFreeGrammar α} {u : List (Symbol α g.NT)} {w' : List (Symbol β g.NT)}
    (h : (mapHomGrammar φ g).Derives (substForm φ u) w') :
    ∃ v : List (Symbol α g.NT), g.Derives u v ∧ substForm φ v = w' := by
  classical
  generalize hsrc : substForm φ u = s at h
  induction h with
  | refl => exact ⟨u, .refl _, hsrc⟩
  | tail _ hp ih =>
    obtain ⟨v₁, hv₁, rfl⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨p', q', hpq, rfl⟩ := hrw.exists_parts
    obtain ⟨p, q, rfl, rfl, rfl⟩ := substForm_eq_append_nonterminal hpq
    refine ⟨p ++ r.output ++ q, hv₁.trans_produces ⟨r, hr, ?_⟩, ?_⟩
    · exact ContextFreeRule.rewrites_of_exists_parts r p q
    · rw [substForm_append, substForm_append]

/-- The image of a context-free language under a language homomorphism is context-free.
This holds for arbitrary homomorphisms, including erasing (`φ [a] = []`) and lengthening ones. -/
theorem IsContextFree.image {α β : Type*} {L : _root_.Language α}
    (hL : L.IsContextFree) (φ : _root_.Language.Hom α β) :
    (L.image φ).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  refine ⟨mapHomGrammar φ g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, _root_.Language.mem_image]
  constructor
  · intro h
    have h' : (mapHomGrammar φ g).Derives (substForm φ [.nonterminal g.initial])
        (w.map .terminal) := h
    obtain ⟨v, hv, hvw⟩ := exists_derives_of_mapHomGrammar h'
    obtain ⟨u, rfl, rfl⟩ := exists_map_terminal_of_substForm_eq_map_terminal hvw
    exact ⟨u, hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have h := derives_mapHomGrammar (φ := φ) hu
    rw [substForm_singleton_nonterminal, substForm_map_terminal] at h
    exact h

end HomImage

/-! ### Closure under intersection with a regular language -/

section InterRegular

variable {α Q : Type*}

private def forgetSym (g : ContextFreeGrammar α) :
    Symbol α (Option (Q × g.NT × Q)) → Symbol α g.NT
  | .terminal a => .terminal a
  | .nonterminal (some (_, A, _)) => .nonterminal A
  | .nonterminal none => .nonterminal g.initial

private def ValidChain (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α} :
    Q → Q → List (Symbol α (Option (Q × g.NT × Q))) → Prop
  | p, q, [] => p = q
  | p, q, .terminal a :: rest => ValidChain dfa (dfa.tr p a) q rest
  | p, q, .nonterminal (some (p', _, q')) :: rest => p = p' ∧ ValidChain dfa q' q rest
  | _, _, .nonterminal none :: _ => False

private theorem validChain_map_terminal (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    (p q : Q) (w : List α) :
    ValidChain dfa (g := g) p q (w.map .terminal) ↔ dfa.mtr p w = q := by
  induction w generalizing p with
  | nil => simp [ValidChain, FLTS.mtr]
  | cons a w ih => simpa [ValidChain, FLTS.mtr] using ih (dfa.tr p a)

private theorem validChain_append (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {x y : List (Symbol α (Option (Q × g.NT × Q)))} :
    ValidChain dfa p q (x ++ y) ↔ ∃ r, ValidChain dfa p r x ∧ ValidChain dfa r q y := by
  induction x generalizing p with
  | nil => simp [ValidChain]
  | cons s rest ih =>
    cases s with
    | terminal a => exact ih
    | nonterminal o =>
      cases o with
      | none => simp [ValidChain]
      | some t =>
        rcases t with ⟨p', A, q'⟩
        simp only [List.cons_append, ValidChain, ih, exists_and_left, and_assoc]

open Classical in
private noncomputable def liftRHSs [Fintype Q] (dfa : DA.FinAcc Q α)
    {g : ContextFreeGrammar α} :
    Q → List (Symbol α g.NT) → Finset (Q × List (Symbol α (Option (Q × g.NT × Q))))
  | p, [] => {(p, [])}
  | p, .terminal a :: rest =>
      (liftRHSs dfa (dfa.tr p a) rest).image fun ⟨q, u'⟩ => (q, .terminal a :: u')
  | p, .nonterminal B :: rest =>
      Finset.univ.biUnion fun q' : Q =>
        (liftRHSs dfa q' rest).image fun ⟨q, u'⟩ =>
          (q, .nonterminal (some (p, B, q')) :: u')

private theorem mem_liftRHSs [Fintype Q] (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {rhs : List (Symbol α g.NT)} {u' : List (Symbol α (Option (Q × g.NT × Q)))} :
    (q, u') ∈ liftRHSs dfa p rhs ↔ ValidChain dfa p q u' ∧ u'.map (forgetSym g) = rhs := by
  classical
  induction rhs generalizing p q u' with
  | nil =>
    cases u' with
    | nil => simp only [liftRHSs, Finset.mem_singleton, Prod.mk.injEq, and_true, ValidChain,
        List.map_nil]; exact eq_comm
    | cons _ _ => simp [liftRHSs]
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [liftRHSs, Finset.mem_image, Prod.exists, Prod.mk.injEq, ih]
      refine ⟨fun ⟨_, _, ⟨hv, hm⟩, hq, hu⟩ => hq ▸ hu ▸ ⟨hv, by simp [forgetSym, hm]⟩,
        fun ⟨hv, hm⟩ => ?_⟩
      rcases u' with _ | ⟨b | _ | _, t⟩
      · simp at hm
      · simp only [List.map_cons, forgetSym, List.cons.injEq, Symbol.terminal.injEq] at hm
        exact ⟨q, t, ⟨hm.1 ▸ hv, hm.2⟩, rfl, hm.1 ▸ rfl⟩
      · simp [forgetSym] at hm
      · simp [forgetSym] at hm
    | nonterminal B =>
      simp only [liftRHSs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.mk.injEq, ih]
      refine ⟨fun ⟨q', _, _, ⟨hv, hm⟩, hq, hu⟩ => hq ▸ hu ▸ ⟨⟨rfl, hv⟩, by simp [forgetSym, hm]⟩,
        fun ⟨hv, hm⟩ => ?_⟩
      rcases u' with _ | ⟨_ | _ | ⟨p', C, q'⟩, t⟩
      · simp at hm
      · simp [forgetSym] at hm
      · simp [ValidChain] at hv
      · simp only [ValidChain, List.map_cons, forgetSym, List.cons.injEq,
          Symbol.nonterminal.injEq] at hv hm
        exact ⟨q', q, t, ⟨hv.2, hm.2⟩, rfl, hv.1 ▸ hm.1 ▸ rfl⟩

open Classical in
private noncomputable abbrev prodGrammar {Q : Type} [Fintype Q] (dfa : DA.FinAcc Q α)
    (g : ContextFreeGrammar α) : ContextFreeGrammar α where
  NT := Option (Q × g.NT × Q)
  initial := none
  rules :=
    ((Finset.univ.filter fun q : Q => q ∈ dfa.accept).image fun q =>
      ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∪
    (g.rules.biUnion fun r => Finset.univ.biUnion fun p : Q =>
      (liftRHSs dfa p r.output).image fun ⟨q, u'⟩ => ⟨some (p, r.input, q), u'⟩)

private theorem mem_prodGrammar_rules {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {r' : ContextFreeRule α (Option (Q × g.NT × Q))} :
    r' ∈ (prodGrammar dfa g).rules ↔
      (∃ q ∈ dfa.accept, r' = ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∨
      (∃ r ∈ g.rules, ∃ p q u', ValidChain dfa p q u' ∧ u'.map (forgetSym g) = r.output ∧
        r' = ⟨some (p, r.input, q), u'⟩) := by
  classical
  simp only [prodGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Prod.exists, mem_liftRHSs, and_assoc, eq_comm]

private theorem validChain_and_derives_of_prodGrammar {Q : Type} [Fintype Q]
    {dfa : DA.FinAcc Q α} {g : ContextFreeGrammar α} {p q : Q}
    {u v : List (Symbol α (Option (Q × g.NT × Q)))}
    (h : (prodGrammar dfa g).Derives u v) (hu : ValidChain dfa p q u) :
    ValidChain dfa p q v ∧ g.Derives (u.map (forgetSym g)) (v.map (forgetSym g)) := by
  induction h with
  | refl => exact ⟨hu, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨hv, hder⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨x, y, hxy, rfl⟩ := hrw.exists_parts
    rw [hxy] at hv hder
    obtain ⟨r₁, hx, hmid⟩ := (validChain_append dfa).mp (by simpa [List.append_assoc] using hv)
    rcases mem_prodGrammar_rules.mp hr' with ⟨_, _, rfl⟩ | ⟨r, hr, p₁, q₁, u', hvc, hmap, rfl⟩
    · simp [ValidChain] at hmid
    · obtain ⟨rfl, hy⟩ := hmid
      refine ⟨?_, hder.trans_produces ⟨r, hr, ?_⟩⟩
      · rw [List.append_assoc]
        exact (validChain_append dfa).mpr ⟨r₁, hx, (validChain_append dfa).mpr ⟨q₁, hvc, hy⟩⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, forgetSym, hmap]
        exact ContextFreeRule.rewrites_of_exists_parts r (x.map (forgetSym g))
          (y.map (forgetSym g))

private theorem exists_lift_of_derives {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {p q : Q} {u : List (Symbol α g.NT)} {w : List α}
    (h : g.Derives u (w.map .terminal)) (hmtr : dfa.mtr p w = q) :
    ∃ u' : List (Symbol α (Option (Q × g.NT × Q))),
      ValidChain dfa p q u' ∧ u'.map (forgetSym g) = u ∧
      (prodGrammar dfa g).Derives u' (w.map .terminal) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨w.map .terminal, (validChain_map_terminal dfa p q w).mpr hmtr, by simp [forgetSym],
      .refl _⟩
  | head hp _ ih =>
    obtain ⟨u₁', hv₁, hmap₁, hder₁⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨x, y, rfl, hmid⟩ := hrw.exists_parts
    obtain ⟨x', rest', rfl, hx', hrest'⟩ :=
      List.map_eq_append_iff.mp (hmap₁.trans (by simpa [List.append_assoc] using hmid))
    obtain ⟨mid', y', rfl, hmid', hy'⟩ := List.map_eq_append_iff.mp hrest'
    obtain ⟨p₁, hx, htail⟩ := (validChain_append dfa).mp hv₁
    obtain ⟨q₁, hmid_vc, hy⟩ := (validChain_append dfa).mp htail
    have hrule : ContextFreeRule.mk (some (p₁, r.input, q₁)) mid' ∈ (prodGrammar dfa g).rules :=
      mem_prodGrammar_rules.mpr <| Or.inr ⟨r, hr, p₁, q₁, mid', hmid_vc, hmid', rfl⟩
    refine ⟨x' ++ [.nonterminal (some (p₁, r.input, q₁))] ++ y', ?_,
      by simp [forgetSym, hx', hy'], ?_⟩
    · rw [List.append_assoc]
      exact (validChain_append dfa).mpr ⟨p₁, hx, (validChain_append dfa).mpr ⟨q₁, ⟨rfl, rfl⟩, hy⟩⟩
    · refine ContextFreeGrammar.Produces.trans_derives ⟨_, hrule, ?_⟩
        (by simpa [List.append_assoc] using hder₁)
      simpa [List.append_assoc] using
        ContextFreeRule.rewrites_of_exists_parts
          (⟨some (p₁, r.input, q₁), mid'⟩ : ContextFreeRule α (Option (Q × g.NT × Q))) x' y'

/-- The intersection of a context-free language and a regular language is context-free
(Bar-Hillel–Perles–Shamir triple construction). Works over any alphabet without requiring
normal forms or eliminating `ε`-productions. -/
theorem IsContextFree.inf_isRegular {α : Type*} {L R : _root_.Language α}
    (hL : L.IsContextFree) (hR : R.IsRegular) :
    (L ⊓ R).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  obtain ⟨Q, hfin, dfa, rfl⟩ := IsRegular.iff_dfa.mp hR
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨prodGrammar dfa g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  change (_ ∨ _) ↔ w ∈ g.language ∧ dfa.mtr dfa.start w ∈ dfa.accept
  constructor
  · rintro (heq | ⟨r, hr, hinput, hder⟩)
    · cases w <;> simp at heq
    · rcases mem_prodGrammar_rules.mp hr with ⟨qf, hqf, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
      · have ⟨hvc, hgd⟩ := validChain_and_derives_of_prodGrammar hder
          (show ValidChain dfa dfa.start qf [.nonterminal (some (dfa.start, g.initial, qf))] from
            ⟨rfl, rfl⟩)
        have hmtr : dfa.mtr dfa.start w = qf := (validChain_map_terminal dfa dfa.start qf w).mp hvc
        exact ⟨by simpa [forgetSym, Function.comp_def] using hgd, hmtr ▸ hqf⟩
      · simp at hinput
  · rintro ⟨hg, hacc⟩
    obtain ⟨u', hvc, hmap, hder⟩ := exists_lift_of_derives (dfa := dfa) (p := dfa.start) hg rfl
    rcases u' with _ | ⟨s, _ | _⟩
    · simp at hmap
    · rcases s with _ | _ | ⟨p', A, q'⟩
      · simp [forgetSym] at hmap
      · simp [ValidChain] at hvc
      · simp only [ValidChain, List.map_cons, List.map_nil, forgetSym, List.cons.injEq,
          Symbol.nonterminal.injEq, and_true] at hvc hmap
        obtain ⟨rfl, rfl⟩ := hvc
        subst hmap
        exact Or.inr ⟨⟨none, [.nonterminal (some (dfa.start, g.initial, dfa.mtr dfa.start w))]⟩,
          mem_prodGrammar_rules.mpr (Or.inl ⟨dfa.mtr dfa.start w, hacc, rfl⟩), rfl, hder⟩
    · simp at hmap

end InterRegular

/-! ### Universal language and inclusion of regular languages -/

/-- The universal language over a finite alphabet is context-free. -/
theorem IsContextFree.top {α : Type*} [Finite α] : (⊤ : _root_.Language α).IsContextFree := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let g : ContextFreeGrammar α :=
    ⟨Unit, (), insert ⟨(), []⟩ (Finset.univ.image fun a => ⟨(), [.terminal a, .nonterminal ()]⟩)⟩
  refine ⟨g, _root_.Language.ext fun w => ⟨fun _ => trivial, fun _ => ?_⟩⟩
  rw [ContextFreeGrammar.mem_language_iff]
  clear ‹_›
  induction w with
  | nil =>
    exact ContextFreeGrammar.Produces.single
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, Finset.mem_insert_self _ _, rfl, rfl⟩)
  | cons a u ih =>
    refine (ContextFreeGrammar.Produces.single
      (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
          rfl, rfl⟩)).trans ?_
    exact ih.append_left [.terminal a]

/-- Every regular language over a finite alphabet is context-free. -/
theorem IsRegular.isContextFree {α : Type*} [Finite α] {L : _root_.Language α}
    (h : L.IsRegular) : L.IsContextFree := by
  simpa only [top_inf_eq] using IsContextFree.inf_isRegular IsContextFree.top h

end Cslib.Language

/-! ### Closure under union, concatenation, Kleene star, and letter maps -/

namespace Language

open scoped Computability

variable {T T' : Type*}

open Classical in
private noncomputable abbrev combineCFG (g₁ g₂ : ContextFreeGrammar T)
    (initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))) :
    ContextFreeGrammar T where
  NT := Option (g₁.NT ⊕ g₂.NT)
  initial := none
  rules := initRules ∪ (g₁.rules.image (ContextFreeRule.map id fun a => some (.inl a)) ∪
    g₂.rules.image (ContextFreeRule.map id fun b => some (.inr b)))

open Classical in
private theorem mem_combineCFG_rules {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    {r : ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))} :
    r ∈ (combineCFG g₁ g₂ initRules).rules ↔
      r ∈ initRules ∨
      (∃ r₁ ∈ g₁.rules, r₁.map id (fun a => some (.inl a)) = r) ∨
      (∃ r₂ ∈ g₂.rules, r₂.map id (fun b => some (.inr b)) = r) := by
  simp only [combineCFG, Finset.mem_union, Finset.mem_image]

private theorem combineCFG_derives_left {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    (hinit : ∀ r ∈ initRules, r.input = none) (w : List T) :
    (combineCFG g₁ g₂ initRules).Derives [.nonterminal (some (.inl g₁.initial))]
        (w.map .terminal) ↔ w ∈ g₁.language := by
  refine ContextFreeGrammar.derives_map_terminal_iff_of_closed
    (g₁ := g₁) (g₂ := combineCFG g₁ g₂ initRules) (h := fun a => some (.inl a))
    (u := [.nonterminal g₁.initial])
    (fun _ _ h => Sum.inl.inj (Option.some.inj h))
    (fun r hr => mem_combineCFG_rules.mpr (Or.inr (Or.inl ⟨r, hr, rfl⟩))) ?_
  intro r hr A hA
  rcases mem_combineCFG_rules.mp hr with hr | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, _, rfl⟩
  · exact absurd (hinit r hr ▸ hA) (by simp)
  · exact ⟨r₁, hr₁, rfl⟩
  · cases hA

private theorem combineCFG_derives_right {g₁ g₂ : ContextFreeGrammar T}
    {initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)))}
    (hinit : ∀ r ∈ initRules, r.input = none) (w : List T) :
    (combineCFG g₁ g₂ initRules).Derives [.nonterminal (some (.inr g₂.initial))]
        (w.map .terminal) ↔ w ∈ g₂.language := by
  refine ContextFreeGrammar.derives_map_terminal_iff_of_closed
    (g₁ := g₂) (g₂ := combineCFG g₁ g₂ initRules) (h := fun b => some (.inr b))
    (u := [.nonterminal g₂.initial])
    (fun _ _ h => Sum.inr.inj (Option.some.inj h))
    (fun r hr => mem_combineCFG_rules.mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩))) ?_
  intro r hr B hB
  rcases mem_combineCFG_rules.mp hr with hr | ⟨r₁, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩
  · exact absurd (hinit r hr ▸ hB) (by simp)
  · cases hB
  · exact ⟨r₂, hr₂, rfl⟩

open Classical in
/-- Context-free languages are closed under union [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.add {L₁ L₂ : Language T} (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) :
    (L₁ + L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  let initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))) :=
    {⟨none, [.nonterminal (some (.inl g₁.initial))]⟩,
      ⟨none, [.nonterminal (some (.inr g₂.initial))]⟩}
  have hinit : ∀ r ∈ initRules, r.input = none := by
    intro r hr; simp only [initRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> rfl
  refine ⟨combineCFG g₁ g₂ initRules, ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff, mem_add]
  constructor
  · rintro (h | ⟨r, hr, hnone, hder⟩)
    · cases w <;> simp at h
    rcases mem_combineCFG_rules.mp hr with hr | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [initRules, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Or.inl ((combineCFG_derives_left hinit w).mp hder)
      · exact Or.inr ((combineCFG_derives_right hinit w).mp hder)
    · cases hnone
    · cases hnone
  · rintro (hw₁ | hw₂)
    · exact Or.inr ⟨⟨none, [.nonterminal (some (.inl g₁.initial))]⟩,
        mem_combineCFG_rules.mpr (Or.inl (Finset.mem_insert_self _ _)), rfl,
        (combineCFG_derives_left hinit w).mpr hw₁⟩
    · exact Or.inr ⟨⟨none, [.nonterminal (some (.inr g₂.initial))]⟩,
        mem_combineCFG_rules.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
        rfl, (combineCFG_derives_right hinit w).mpr hw₂⟩

open Classical in
/-- Context-free languages are closed under concatenation [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.mul {L₁ L₂ : Language T} (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) :
    (L₁ * L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  let initRules : Finset (ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT))) :=
    {⟨none, [.nonterminal (some (.inl g₁.initial)), .nonterminal (some (.inr g₂.initial))]⟩}
  have hinit : ∀ r ∈ initRules, r.input = none := by
    intro r hr; simp only [initRules, Finset.mem_singleton] at hr; rw [hr]
  refine ⟨combineCFG g₁ g₂ initRules, ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff, mem_mul]
  constructor
  · rintro (h | ⟨r, hr, hnone, hder⟩)
    · cases w <;> simp at h
    rcases mem_combineCFG_rules.mp hr with hr | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [initRules, Finset.mem_singleton] at hr
      subst hr
      obtain ⟨x, y, hx, hy, hxy⟩ :=
        (show (combineCFG g₁ g₂ initRules).Derives
            ([.nonterminal (some (.inl g₁.initial))] ++ [.nonterminal (some (.inr g₂.initial))])
            (w.map .terminal) from hder).append_split
      obtain ⟨w₁, w₂, rfl, hx', hy'⟩ := List.map_eq_append_iff.mp hxy
      exact ⟨w₁, (combineCFG_derives_left hinit w₁).mp (hx' ▸ hx),
        w₂, (combineCFG_derives_right hinit w₂).mp (hy' ▸ hy), rfl⟩
    · cases hnone
    · cases hnone
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    refine Or.inr ⟨⟨none, [.nonterminal (some (.inl g₁.initial)),
        .nonterminal (some (.inr g₂.initial))]⟩,
      mem_combineCFG_rules.mpr (Or.inl (Finset.mem_singleton_self _)), rfl, ?_⟩
    simpa [List.map_append] using
      ((combineCFG_derives_left hinit w₁).mpr hw₁).append
        ((combineCFG_derives_right hinit w₂).mpr hw₂)

open Classical in
private noncomputable abbrev starCFG (g₀ : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := Option g₀.NT
  initial := none
  rules := {⟨none, []⟩, ⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩} ∪
    g₀.rules.image (ContextFreeRule.map id some)

open Classical in
private theorem mem_starCFG_rules {g₀ : ContextFreeGrammar T}
    {r : ContextFreeRule T (Option g₀.NT)} :
    r ∈ (starCFG g₀).rules ↔
      r = ⟨none, []⟩ ∨
      r = ⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩ ∨
      ∃ r₀ ∈ g₀.rules, r₀.map id some = r := by
  simp only [starCFG, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    or_assoc]

/-- Context-free languages are closed under Kleene star [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.kstar {L : Language T} (h : L.IsContextFree) : L∗.IsContextFree := by
  obtain ⟨g₀, rfl⟩ := h
  have hcomp (w : List T) :
      (starCFG g₀).Derives [.nonterminal (some g₀.initial)] (w.map .terminal) ↔
        w ∈ g₀.language := by
    refine ContextFreeGrammar.derives_map_terminal_iff_of_closed
      (g₁ := g₀) (g₂ := starCFG g₀) (h := some) (u := [.nonterminal g₀.initial])
      (fun _ _ => Option.some.inj)
      (fun r hr => mem_starCFG_rules.mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩))) ?_
    intro r hr A hA
    rcases mem_starCFG_rules.mp hr with rfl | rfl | ⟨r₀, hr₀, rfl⟩
    · cases hA
    · cases hA
    · exact ⟨r₀, hr₀, rfl⟩
  refine ⟨starCFG g₀, ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, mem_kstar]
  constructor
  · intro hder
    obtain ⟨k, hk⟩ := hder.relatesInSteps
    clear hder
    induction k using Nat.strong_induction_on generalizing w with
    | _ k ih =>
      rcases k with _ | k'
      · have h0 := Relation.RelatesInSteps.zero hk
        cases w <;> simp [starCFG] at h0
      obtain ⟨y, hstep, hrest⟩ := hk.succ'
      obtain ⟨r, hr, hinit, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hstep
      rcases mem_starCFG_rules.mp hr with rfl | rfl | ⟨_, _, rfl⟩
      · have hnil := ContextFreeGrammar.derives_map_terminal_iff (w := []).mp hrest.reflTransGen
        exact ⟨[], List.map_eq_nil_iff.mp hnil, fun _ h => by cases h⟩
      · obtain ⟨t₁, t₂, n₁, n₂, ht₁, ht₂, hsum, heq⟩ :=
          ContextFreeGrammar.relatesInSteps_append_split (g := starCFG g₀)
            (u := [.nonterminal (some g₀.initial)]) (v := [.nonterminal none]) hrest
        obtain ⟨u₁, u₂, hw_eq, ht₁eq, ht₂eq⟩ := List.map_eq_append_iff.mp heq
        obtain ⟨S, hu₂, hS⟩ := ih n₂ (by omega) u₂ (ht₂eq ▸ ht₂)
        exact ⟨u₁ :: S, by simp [hw_eq, hu₂], fun y hy =>
          (List.mem_cons.mp hy).elim (fun h => h ▸ (hcomp u₁).mp (ht₁eq ▸ ht₁.reflTransGen))
            (hS y)⟩
      · cases hinit
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil =>
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨⟨none, []⟩, mem_starCFG_rules.mpr (Or.inl rfl), rfl, rfl⟩)
    | cons u S ih =>
      have hstep : (starCFG g₀).Derives [.nonterminal none]
          ([.nonterminal (some g₀.initial)] ++ [.nonterminal none]) :=
        ContextFreeGrammar.Produces.single
          (ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩,
              mem_starCFG_rules.mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩)
      have hrest := ih fun y hy => hS y (List.mem_cons_of_mem _ hy)
      simpa [List.flatten_cons, List.map_append] using
        hstep.trans (((hcomp u).mpr (hS u List.mem_cons_self)).append hrest)

/-- Context-free languages are closed under letter maps [MateescuSalomaa1997Intro, §3.2]. -/
theorem IsContextFree.map (f : T → T') {L : Language T} (h : L.IsContextFree) :
    (L.map f).IsContextFree :=
  map_eq_image_lift f L ▸ Cslib.Language.IsContextFree.image h (Hom.lift fun a => [f a])

end Language
