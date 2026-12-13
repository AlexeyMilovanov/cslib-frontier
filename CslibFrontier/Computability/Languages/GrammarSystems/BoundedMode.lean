/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ContextFreePumping
public import CslibFrontier.Computability.Languages.GrammarSystems.Basic
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# Bounded-step derivation modes (`=k` and `≥k`) of cooperating distributed grammar systems

This module proves the context-free vs. two-component part of [DassowPaunRozenberg1997, §3.3] for
exact (`=k`) and lower-bounded (`≥k`) derivation modes of cooperating distributed (`CD`) grammar
systems:

$$\mathrm{CF} = \mathrm{CD}_1({=k}) \subsetneq \mathrm{CD}_2({=k}), \qquad
  \mathrm{CF} = \mathrm{CD}_1({\ge k}) \subsetneq \mathrm{CD}_2({\ge k}) \qquad (k \ge 2).$$

For degree `1`, `CD_1(=k) = CF` (`k ≥ 1`) and `CD_1(≥k) = CF` (all `k : ℕ`, with `k = 0` via
single-step collapse) are proved using a unified finite-monoid step-counting grammar transformation
(`Fin k` modular addition for `=k` and `Fin (k + 1)` capped addition for `≥k`). The reverse
inclusions `CF ⊆ CD_1(=k)` and `CF ⊆ CD_1(≥k)` pad derivations via a fresh start symbol with a
self-loop `S' → S'`.

For `k ≥ 2`, the strict separations `CD_1(=k) ⊂ CD_2(=k)` and `CD_1(≥k) ⊂ CD_2(≥k)` hold over
every nontrivial terminal alphabet (`[Nontrivial T]`), witnessed simultaneously in both modes by a
single 2-component system generating `Cslib.Language.aba a b = {a^n b^n a^n | n ≥ 1}`. The matrix
grammar upper bounds `CD_∞(f) ⊆ L(M, CF)` (`f ≠ t`) and `CD_∞(t) = ET0L ⊆ L(M, CF, ac)` are proved
in `CslibFrontier.Computability.Languages.GrammarSystems.MatrixBound`.

## Main results

* `Cslib.cdLanguageClass_one_exact`: `CD_1(=k) = CF` for all `k ≥ 1`.
* `Cslib.cdLanguageClass_one_atLeast`: `CD_1(≥k) = CF` for all `k : ℕ`.
* `Cslib.aba_mem_cdLanguageClass_two_exact`, `Cslib.aba_mem_cdLanguageClass_two_atLeast`:
  `{a^n b^n a^n | n ≥ 1}` lies in both `CD_2(=k)` and `CD_2(≥k)` for all `k ≥ 2`.
* `Cslib.cdLanguageClass_one_exact_ssubset_two`, `Cslib.cdLanguageClass_one_atLeast_ssubset_two`:
  strict separations `CD_1(=k) ⊂ CD_2(=k)` and `CD_1(≥k) ⊂ CD_2(≥k)` for `k ≥ 2` over any
  nontrivial alphabet `T`.

## References

* [E. Csuhaj-Varjú and J. Dassow, *On Cooperating/Distributed Grammar
  Systems*][CsuhajVarjuDassow1990]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
-/

public section

namespace Cslib

variable {T : Type*}

/-! ### Degree-1 collapse `CD_1(=k) = CF` (`k ≥ 1`) and `CD_1(≥k) = CF` -/

section DegreeOneBounded

open Classical in
/-- Add a fresh start symbol `none` with a self-loop `none → none` and `none → some g.initial`. -/
private noncomputable abbrev startLoopCFG (g : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := Option g.NT
  initial := none
  rules :=
    insert ⟨none, [.nonterminal none]⟩
      (insert ⟨none, [.nonterminal (some g.initial)]⟩
        (g.rules.image (ContextFreeRule.map id Option.some)))

private theorem startLoopCFG_relatesInSteps_lift {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} {n : ℕ} (h : Relation.RelatesInSteps g.Produces u v n) :
    Relation.RelatesInSteps (startLoopCFG g).Produces
      (u.map (Symbol.map id Option.some)) (v.map (Symbol.map id Option.some)) n := by
  classical
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine .tail _ _ _ _ ih ⟨r.map id Option.some,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)), ?_⟩
    simpa [ContextFreeRule.map, Symbol.map, List.map_append] using
      ContextFreeRule.rewrites_of_exists_parts (r.map id Option.some)
        (p.map (Symbol.map id Option.some)) (q.map (Symbol.map id Option.some))

private theorem startLoopCFG_self_loop (g : ContextFreeGrammar T) :
    ∀ d : ℕ, Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal none] [.nonterminal none] d
  | 0 => .refl _
  | d + 1 => by
    classical
    refine .tail _ _ _ _ (startLoopCFG_self_loop g d)
      ⟨⟨none, [.nonterminal none]⟩, Finset.mem_insert_self _ _,
        ContextFreeRule.Rewrites.input_output⟩

private theorem startLoopCFG_pad_derives {g : ContextFreeGrammar T} {w : List T} {m : ℕ}
    (hm : Relation.RelatesInSteps g.Produces [.nonterminal g.initial] (w.map Symbol.terminal) m)
    (d : ℕ) :
    Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal none] (w.map Symbol.terminal) (d + 1 + m) := by
  classical
  have hstep1 : Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal none] [.nonterminal (some g.initial)] 1 :=
    Relation.RelatesInSteps.single ⟨⟨none, [.nonterminal (some g.initial)]⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      ContextFreeRule.Rewrites.input_output⟩
  have hlift : Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal (some g.initial)] (w.map Symbol.terminal) m := by
    simpa [Symbol.map, Function.comp_def] using startLoopCFG_relatesInSteps_lift hm
  exact ((startLoopCFG_self_loop g d).trans hstep1).trans hlift

private theorem startLoopCFG_language_le (g : ContextFreeGrammar T) :
    (startLoopCFG g).language ≤ g.language := by
  classical
  intro w hw
  have hinv : ∀ {u}, (startLoopCFG g).Derives u (w.map Symbol.terminal) →
      u = [.nonterminal none] →
      (startLoopCFG g).Derives [.nonterminal (some g.initial)] (w.map Symbol.terminal) := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro heq
      cases w <;> simp at heq
    | head hprod hrest ih =>
      rintro rfl
      obtain ⟨r', hr', hri, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
      simp only [startLoopCFG, Finset.mem_insert, Finset.mem_image] at hr'
      rcases hr' with rfl | rfl | ⟨r₀, _, rfl⟩
      · exact ih rfl
      · exact hrest
      · cases hri
  exact (ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := g) (g₂ := startLoopCFG g)
    (Option.some_injective _)
    (fun r₁ hr₁ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hr₁)))
    (fun r₂ hr₂ _ hA => by
      simp only [startLoopCFG, Finset.mem_insert, Finset.mem_image] at hr₂
      rcases hr₂ with rfl | rfl | ⟨r₁, hr₁, rfl⟩
      · cases hA
      · cases hA
      · exact ⟨r₁, hr₁, rfl⟩)).mp (hinv hw rfl)

private theorem relatesInSteps_mul_phases {α : Type*} {r : α → α → Prop} {k : ℕ} :
    ∀ (q : ℕ) {a b : α}, Relation.RelatesInSteps r a b (q * k) →
      Relation.ReflTransGen (fun x y => Relation.RelatesInSteps r x y k) a b
  | 0, a, b, h => by
    simp only [Nat.zero_mul] at h
    exact h.zero ▸ .refl
  | q + 1, a, b, h => by
    rw [Nat.succ_mul, Relation.RelatesInSteps.add_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    exact (relatesInSteps_mul_phases q h1).tail h2

private theorem ofCFG_startLoop_le (g : ContextFreeGrammar T) (mode : DerivationMode) :
    (CDGrammarSystem.ofCFG (startLoopCFG g)).language mode ≤ g.language := by
  intro w hw
  have hsub := (CDGrammarSystem.ofCFG (startLoopCFG g)).language_le_unionCFG mode hw
  rw [CDGrammarSystem.ofCFG_unionCFG] at hsub
  exact startLoopCFG_language_le g hsub

private theorem ofCFG_startLoop_exact (g : ContextFreeGrammar T) {k : ℕ} (hk : 1 ≤ k) :
    (CDGrammarSystem.ofCFG (startLoopCFG g)).language (.exact k) = g.language := by
  apply le_antisymm (ofCFG_startLoop_le g (.exact k))
  intro w hw
  obtain ⟨m, hm⟩ := hw.relatesInSteps
  have htot := startLoopCFG_pad_derives hm ((k - 1) * (m + 1))
  have hcnt : (k - 1) * (m + 1) + 1 + m = (m + 1) * k := by
    have h1 : (k - 1) + 1 = k := by omega
    calc (k - 1) * (m + 1) + 1 + m
        = (k - 1) * (m + 1) + 1 * (m + 1) := by omega
      _ = ((k - 1) + 1) * (m + 1) := (Nat.add_mul _ _ _).symm
      _ = k * (m + 1) := by rw [h1]
      _ = (m + 1) * k := Nat.mul_comm _ _
  rw [hcnt] at htot
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨(0 : Fin 1), h⟩) _ _
    (relatesInSteps_mul_phases (m + 1) htot)

private theorem ofCFG_startLoop_atLeast (g : ContextFreeGrammar T) (k : ℕ) :
    (CDGrammarSystem.ofCFG (startLoopCFG g)).language (.atLeast k) = g.language := by
  apply le_antisymm (ofCFG_startLoop_le g (.atLeast k))
  intro w hw
  obtain ⟨m, hm⟩ := hw.relatesInSteps
  exact Relation.ReflTransGen.single
    ⟨(0 : Fin 1), k + 1 + m, by omega, startLoopCFG_pad_derives hm k⟩

/-- A finite monoid target for tracking derivation step counts in a CFG. -/
private structure StepMonoid where
  M : Type
  fintypeM : Fintype M
  zero : M
  one : M
  add : M → M → M
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

private def StepMonoid.ofNat (S : StepMonoid) : ℕ → S.M
  | 0 => S.zero
  | n + 1 => S.add S.one (S.ofNat n)

private theorem StepMonoid.ofNat_add (S : StepMonoid) (m n : ℕ) :
    S.ofNat (m + n) = S.add (S.ofNat m) (S.ofNat n) := by
  induction m with
  | zero => simp [ofNat, S.zero_add]
  | succ m ih => rw [Nat.succ_add, ofNat, ih, ofNat, S.add_assoc]

/-- Enumerate all assignments of `S.M`-charges to the nonterminals of `rhs`, pairing each tagged
list with the sum of its charges. -/
private noncomputable def assignCharges (S : StepMonoid) {N : Type} :
    List (Symbol T N) → List (S.M × List (Symbol T (N × S.M)))
  | [] => [(S.zero, [])]
  | .terminal a :: rest =>
    (assignCharges S rest).map fun (x, l) => (x, .terminal a :: l)
  | .nonterminal A :: rest =>
    have := S.fintypeM
    (Finset.univ : Finset S.M).toList.flatMap fun x₁ =>
      (assignCharges S rest).map fun (x₂, l) => (S.add x₁ x₂, .nonterminal (A, x₁) :: l)

private theorem mem_assignCharges_iff (S : StepMonoid) {N : Type}
    (u : List (Symbol T N)) (x : S.M) (v : List (Symbol T (N × S.M))) :
    (x, v) ∈ assignCharges S u ↔
      match u with
      | [] => x = S.zero ∧ v = []
      | .terminal a :: rest =>
        ∃ v', (x, v') ∈ assignCharges S rest ∧ v = .terminal a :: v'
      | .nonterminal A :: rest =>
        ∃ x₁ x₂ v', (x₂, v') ∈ assignCharges S rest ∧
          x = S.add x₁ x₂ ∧ v = .nonterminal (A, x₁) :: v' := by
  have := S.fintypeM
  cases u with
  | nil => simp [assignCharges]
  | cons s rest =>
    cases s with
    | terminal a =>
      simp only [assignCharges, List.mem_map, Prod.mk.injEq]
      exact ⟨by rintro ⟨⟨x', v'⟩, h, rfl, rfl⟩; exact ⟨v', h, rfl⟩,
        by rintro ⟨v', h, rfl⟩; exact ⟨(x, v'), h, rfl, rfl⟩⟩
    | nonterminal A =>
      simp only [assignCharges, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_map, Prod.mk.injEq]
      exact ⟨by rintro ⟨x₁, ⟨x₂, v'⟩, h, rfl, rfl⟩; exact ⟨x₁, x₂, v', h, rfl, rfl⟩,
        by rintro ⟨x₁, x₂, v', h, rfl, rfl⟩; exact ⟨x₁, (x₂, v'), h, rfl, rfl⟩⟩

open Classical in
/-- Context-free grammar tracking derivation step counts of `g` in the finite monoid `S`. -/
private noncomputable abbrev stepTaggedCFG (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) : ContextFreeGrammar T where
  NT := g.NT × S.M
  initial := (g.initial, target)
  rules :=
    g.rules.biUnion fun r =>
      ((assignCharges S r.output).map fun (x, rhs) =>
        ⟨(r.input, S.add S.one x), rhs⟩).toFinset

private theorem mem_stepTaggedCFG_rules_iff (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) (r : ContextFreeRule T (g.NT × S.M)) :
    r ∈ (stepTaggedCFG g S target).rules ↔
      ∃ (r₀ : ContextFreeRule T g.NT), r₀ ∈ g.rules ∧
      ∃ (x : S.M) (rhs : List (Symbol T (g.NT × S.M))),
        (x, rhs) ∈ assignCharges S r₀.output ∧ r = ⟨(r₀.input, S.add S.one x), rhs⟩ := by
  classical
  simp only [stepTaggedCFG, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, Prod.exists]
  exact ⟨by rintro ⟨r₀, hr₀, x, rhs, h, rfl⟩; exact ⟨r₀, hr₀, x, rhs, h, rfl⟩,
    by rintro ⟨r₀, hr₀, x, rhs, h, rfl⟩; exact ⟨r₀, hr₀, x, rhs, h, rfl⟩⟩

private theorem stepTaggedCFG_derives_sound (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) :
    ∀ n : ℕ, ∀ (A : g.NT) (x : S.M) (w : List T),
      Relation.RelatesInSteps (stepTaggedCFG g S target).Produces
        [.nonterminal (A, x)] (w.map Symbol.terminal) n →
      ∃ m : ℕ, S.ofNat m = x ∧
        Relation.RelatesInSteps g.Produces [.nonterminal A] (w.map Symbol.terminal) m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A x w h
    cases n with
    | zero =>
      have h0 := h.zero
      cases w <;> simp at h0
    | succ n' =>
      obtain ⟨v, hv, hvn⟩ := h.succ'
      obtain ⟨r, hr, hri, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
      obtain ⟨r₀, hr₀, xsum, rhs, hmem, rfl⟩ :=
        (mem_stepTaggedCFG_rules_iff g S target r).mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hri
      have hlist : ∀ (u : List (Symbol T g.NT)) (xm : S.M) (u' : List (Symbol T (g.NT × S.M)))
          (k : ℕ) (w' : List T),
          k ≤ n' → (xm, u') ∈ assignCharges S u →
          Relation.RelatesInSteps (stepTaggedCFG g S target).Produces u'
            (w'.map Symbol.terminal) k →
          ∃ m : ℕ, S.ofNat m = xm ∧
            Relation.RelatesInSteps g.Produces u (w'.map Symbol.terminal) m := by
        intro u
        induction u with
        | nil =>
          intro xm u' k w' _ hch hk
          rw [mem_assignCharges_iff] at hch
          obtain ⟨rfl, rfl⟩ := hch
          obtain ⟨hw', -⟩ := (ContextFreeGrammar.relatesInSteps_map_terminal_iff
            (g := stepTaggedCFG g S target) (w := [])).mp hk
          have hnil : w' = [] := by simpa using hw'
          subst hnil
          exact ⟨0, rfl, .refl _⟩
        | cons s rest ihu =>
          intro xm u' k w' hkle hch hk
          cases s with
          | terminal a =>
            rw [mem_assignCharges_iff] at hch
            obtain ⟨v', hv', rfl⟩ := hch
            obtain ⟨p, q, k₁, k₂, hp, hq, hksum, hpq⟩ :=
              ContextFreeGrammar.relatesInSteps_append_split
                (u := [.terminal a]) (v := v') (by simpa only [List.singleton_append] using hk)
            obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hpq
            obtain ⟨ha, -⟩ := (ContextFreeGrammar.relatesInSteps_map_terminal_iff
              (g := stepTaggedCFG g S target) (w := [a])).mp hp
            have hw₁ : w₁ = [a] := List.map_injective_iff.mpr
              (fun _ _ e => Symbol.terminal.inj e) ha
            subst hw₁
            obtain ⟨m₂, hm₂, hder₂⟩ := ihu xm v' k₂ w₂ (by omega) hv' hq
            exact ⟨m₂, hm₂, by
              simpa using hder₂.map (Symbol.terminal a :: ·) (fun _ _ hp => hp.append_left [_])⟩
          | nonterminal B =>
            rw [mem_assignCharges_iff] at hch
            obtain ⟨x₁, x₂, v', hv', rfl, rfl⟩ := hch
            obtain ⟨p, q, k₁, k₂, hp, hq, hksum, hpq⟩ :=
              ContextFreeGrammar.relatesInSteps_append_split
                (u := [.nonterminal (B, x₁)]) (v := v')
                (by simpa only [List.singleton_append] using hk)
            obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hpq
            obtain ⟨m₁, hm₁, hder₁⟩ := ih k₁ (by omega) B x₁ w₁ hp
            obtain ⟨m₂, hm₂, hder₂⟩ := ihu x₂ v' k₂ w₂ (by omega) hv' hq
            refine ⟨m₁ + m₂, by rw [S.ofNat_add, hm₁, hm₂], ?_⟩
            rw [List.map_append]
            have h1 := hder₁.map (· ++ rest) (fun _ _ hp => hp.append_right rest)
            have h2 := hder₂.map (w₁.map Symbol.terminal ++ ·) (fun _ _ hp => hp.append_left _)
            exact h1.trans h2
      obtain ⟨m, hm, hder⟩ := hlist r₀.output xsum rhs n' w le_rfl hmem hvn
      exact ⟨m + 1, by rw [StepMonoid.ofNat, hm],
        hder.head _ _ _ _ ⟨r₀, hr₀, ContextFreeRule.Rewrites.input_output⟩⟩

private theorem stepTaggedCFG_derives_complete (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) :
    ∀ m : ℕ, ∀ (u : List (Symbol T g.NT)) (w : List T),
      Relation.RelatesInSteps g.Produces u (w.map Symbol.terminal) m →
      ∃ u', (S.ofNat m, u') ∈ assignCharges S u ∧
        (stepTaggedCFG g S target).Derives u' (w.map Symbol.terminal) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u
    induction u generalizing m with
    | nil =>
      intro w h
      obtain ⟨h0, rfl⟩ :=
        (ContextFreeGrammar.relatesInSteps_map_terminal_iff (g := g) (w := [])).mp h
      have hw : w = [] := by simpa using h0
      subst hw
      exact ⟨[], (mem_assignCharges_iff S [] _ []).mpr ⟨rfl, rfl⟩, .refl _⟩
    | cons s rest ihu =>
      intro w h
      obtain ⟨p, q, m₁, m₂, hp, hq, hmsum, hpq⟩ :=
        ContextFreeGrammar.relatesInSteps_append_split (u := [s]) (v := rest) h
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hpq
      obtain ⟨v₂, hv₂_ch, hv₂_der⟩ := ihu m₂ (fun k hk => ih k (by omega)) w₂ hq
      cases s with
      | terminal a =>
        obtain ⟨ha, rfl⟩ :=
          (ContextFreeGrammar.relatesInSteps_map_terminal_iff (g := g) (w := [a])).mp hp
        have hw₁ : w₁ = [a] := List.map_injective_iff.mpr
          (fun _ _ e => Symbol.terminal.inj e) ha
        subst hw₁
        have hmeq : m = m₂ := by omega
        subst hmeq
        refine ⟨.terminal a :: v₂,
          (mem_assignCharges_iff S (.terminal a :: rest) _ _).mpr ⟨v₂, hv₂_ch, rfl⟩, ?_⟩
        simpa using ContextFreeGrammar.Derives.append (u := [.terminal a]) (.refl _) hv₂_der
      | nonterminal A =>
        cases m₁ with
        | zero =>
          have h0 := hp.zero
          cases w₁ <;> simp at h0
        | succ m₁' =>
          obtain ⟨v, hv, hvm⟩ := hp.succ'
          obtain ⟨r₀, hr₀, rfl, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
          obtain ⟨rhs, hrhs_ch, hrhs_der⟩ := ih m₁' (by omega) r₀.output w₁ hvm
          have hrule : ⟨(r₀.input, S.ofNat (m₁' + 1)), rhs⟩ ∈
              (stepTaggedCFG g S target).rules :=
            (mem_stepTaggedCFG_rules_iff g S target _).mpr
              ⟨r₀, hr₀, S.ofNat m₁', rhs, hrhs_ch, rfl⟩
          have hstep : (stepTaggedCFG g S target).Derives
              [.nonterminal (r₀.input, S.ofNat (m₁' + 1))] (w₁.map Symbol.terminal) :=
            (ContextFreeGrammar.Produces.single
              ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩).trans hrhs_der
          have hmadd : S.ofNat m = S.add (S.ofNat (m₁' + 1)) (S.ofNat m₂) := by
            rw [← hmsum, S.ofNat_add]
          refine ⟨.nonterminal (r₀.input, S.ofNat (m₁' + 1)) :: v₂,
            (mem_assignCharges_iff S (.nonterminal r₀.input :: rest) _ _).mpr
              ⟨S.ofNat (m₁' + 1), S.ofNat m₂, v₂, hv₂_ch, hmadd, rfl⟩, ?_⟩
          rw [List.map_append]
          exact ContextFreeGrammar.Derives.append (u := [_]) hstep hv₂_der

private theorem stepTaggedCFG_language_eq (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) :
    (stepTaggedCFG g S target).language =
      { w | ∃ m : ℕ, S.ofNat m = target ∧
        Relation.RelatesInSteps g.Produces [.nonterminal g.initial]
          (w.map Symbol.terminal) m } := by
  ext w
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := hw.relatesInSteps
    exact stepTaggedCFG_derives_sound g S target n g.initial target w hn
  · rintro ⟨m, htarget, hm⟩
    obtain ⟨u', hu'_ch, hu'_der⟩ := stepTaggedCFG_derives_complete g S target m
      [.nonterminal g.initial] w hm
    rw [mem_assignCharges_iff] at hu'_ch
    obtain ⟨x₁, x₂, v', hv', hx, rfl⟩ := hu'_ch
    rw [mem_assignCharges_iff] at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    rw [S.add_zero] at hx
    have hx₁ : x₁ = target := hx.symm.trans htarget
    subst hx₁
    exact hu'_der

private abbrev modStepMonoid (k : ℕ) (hk : 1 ≤ k) : StepMonoid where
  M := Fin k
  fintypeM := inferInstance
  zero := ⟨0, hk⟩
  one := ⟨1 % k, Nat.mod_lt _ hk⟩
  add a b := ⟨(a.val + b.val) % k, Nat.mod_lt _ hk⟩
  zero_add a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_zero a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_assoc a b c := Fin.ext (by simp [Nat.add_assoc])

private theorem modStepMonoid_ofNat (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (modStepMonoid k hk).ofNat n = ⟨n % k, Nat.mod_lt _ hk⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [StepMonoid.ofNat, ih]
    apply Fin.ext
    dsimp only [modStepMonoid]
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

private abbrev capStepMonoid (k : ℕ) (hk : 1 ≤ k) : StepMonoid where
  M := Fin (k + 1)
  fintypeM := inferInstance
  zero := ⟨0, Nat.succ_pos k⟩
  one := ⟨1, Nat.lt_succ_of_le hk⟩
  add a b := ⟨min k (a.val + b.val), Nat.lt_succ_of_le (min_le_left _ _)⟩
  zero_add a := Fin.ext (by dsimp; omega)
  add_zero a := Fin.ext (by dsimp; omega)
  add_assoc a b c := Fin.ext (by dsimp; omega)

private theorem capStepMonoid_ofNat (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (capStepMonoid k hk).ofNat n = ⟨min k n, Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
  induction n with
  | zero => simp [StepMonoid.ofNat, capStepMonoid]
  | succ n ih =>
    rw [StepMonoid.ofNat, ih]
    apply Fin.ext
    dsimp only [capStepMonoid]
    omega

/-- **Degree-1 `=k`-mode equals `CF`** (`k ≥ 1`, [DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClass_one_exact {k : ℕ} (hk : 1 ≤ k) :
    CDLanguageClass T 1 (.exact k) = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  constructor
  · rintro ⟨Γ, hdeg, rfl⟩
    let i0 : Fin Γ.degree := ⟨0, by omega⟩
    let g := Γ.component i0
    refine ⟨stepTaggedCFG g (modStepMonoid k hk) ⟨0, hk⟩, ?_⟩
    rw [stepTaggedCFG_language_eq]
    ext w
    simp only [CDGrammarSystem.mem_language_iff, modStepMonoid_ofNat, Fin.mk.injEq]
    constructor
    · rintro ⟨m, hmod, hm⟩
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      rw [hq, Nat.mul_comm] at hm
      exact Relation.ReflTransGen.mono (fun _ _ h => ⟨i0, h⟩) _ _ (relatesInSteps_mul_phases q hm)
    · intro hder
      have hsteps : ∀ {v}, Γ.Derives (.exact k) [.nonterminal Γ.initial] v →
          ∃ q : ℕ, Relation.RelatesInSteps g.Produces [.nonterminal Γ.initial] v (q * k) := by
        intro v hv
        induction hv with
        | refl => exact ⟨0, by simp⟩
        | tail _ hstep ih =>
          obtain ⟨q, hq⟩ := ih
          obtain ⟨i, hi⟩ := hstep
          have hi0 : i = i0 := Fin.ext (by have := i.isLt; omega)
          subst hi0
          exact ⟨q + 1, by rw [Nat.succ_mul]; exact hq.trans hi⟩
      obtain ⟨q, hq⟩ := hsteps hder
      exact ⟨q * k, Nat.mul_mod_left q k, hq⟩
  · rintro ⟨g, rfl⟩
    exact ⟨CDGrammarSystem.ofCFG (startLoopCFG g), rfl, ofCFG_startLoop_exact g hk⟩

/-- **Degree-1 `≥k`-mode equals `CF`** (for all `k : ℕ`, [DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClass_one_atLeast (k : ℕ) :
    CDLanguageClass T 1 (.atLeast k) = { L : _root_.Language T | L.IsContextFree } := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact cdLanguageClass_eq_contextFree_of_allowsSingleStep le_rfl (Nat.zero_le 1)
  ext L
  constructor
  · rintro ⟨Γ, hdeg, rfl⟩
    let i0 : Fin Γ.degree := ⟨0, by omega⟩
    let g := Γ.component i0
    refine ⟨stepTaggedCFG g (capStepMonoid k hk) ⟨k, Nat.lt_succ_self k⟩, ?_⟩
    rw [stepTaggedCFG_language_eq]
    ext w
    simp only [CDGrammarSystem.mem_language_iff, capStepMonoid_ofNat, Fin.mk.injEq]
    constructor
    · rintro ⟨m, hmin, hm⟩
      exact Relation.ReflTransGen.single ⟨i0, m, by omega, hm⟩
    · intro hder
      have hsteps : ∀ {v}, Γ.Derives (.atLeast k) [.nonterminal Γ.initial] v →
          v = [.nonterminal Γ.initial] ∨
          ∃ m : ℕ, k ≤ m ∧ Relation.RelatesInSteps g.Produces [.nonterminal Γ.initial] v m := by
        intro v hv
        induction hv with
        | refl => exact Or.inl rfl
        | tail _ hstep ih =>
          obtain ⟨i, m, hkm, hm⟩ := hstep
          have hi0 : i = i0 := Fin.ext (by have := i.isLt; omega)
          subst hi0
          rcases ih with rfl | ⟨m₀, hkm₀, hm₀⟩
          · exact Or.inr ⟨m, hkm, hm⟩
          · exact Or.inr ⟨m₀ + m, by omega, hm₀.trans hm⟩
      rcases hsteps hder with heq | ⟨m, hkm, hm⟩
      · cases w <;> simp at heq
      · exact ⟨m, min_eq_left hkm, hm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨CDGrammarSystem.ofCFG (startLoopCFG g), rfl, ofCFG_startLoop_atLeast g k⟩

end DegreeOneBounded

/-! ### Strict separation `CF = CD_1(f) ⊂ CD_2(f)` for `f ∈ {=k, ≥k}` (`k ≥ 2`) -/

section DegreeTwoSeparation

/-- Nonterminals of the 2-component system generating `{a^n b^n a^n | n ≥ 1}` in both `=k` and
`≥k` modes (`k ≥ 2`). -/
private inductive AbaNT (k : ℕ) : Type
  | sChain (j : Fin k)
  | aChain (j : Fin (k - 1))
  | bSym
  | a'Chain (j : Fin (k - 1))
  | b'Sym
deriving DecidableEq

open Classical in
private noncomputable def abaRules0 (k : ℕ) (hk : 2 ≤ k) :
    Finset (ContextFreeRule T (AbaNT k)) :=
  let sRules : Finset (ContextFreeRule T (AbaNT k)) :=
    (Finset.univ : Finset (Fin k)).image fun j =>
      if h : j.val + 1 < k then
        ⟨.sChain j, [.nonterminal (.sChain ⟨j.val + 1, h⟩)]⟩
      else
        ⟨.sChain j, [.nonterminal (.aChain ⟨0, by omega⟩), .nonterminal .bSym]⟩
  let a'Rules : Finset (ContextFreeRule T (AbaNT k)) :=
    (Finset.univ : Finset (Fin (k - 1))).image fun j =>
      if h : j.val + 1 < k - 1 then
        ⟨.a'Chain j, [.nonterminal (.a'Chain ⟨j.val + 1, h⟩)]⟩
      else
        ⟨.a'Chain j, [.nonterminal (.aChain ⟨0, by omega⟩)]⟩
  insert ⟨.b'Sym, [.nonterminal .bSym]⟩ (sRules ∪ a'Rules)

open Classical in
private noncomputable def abaRules1 (a b : T) (k : ℕ) :
    Finset (ContextFreeRule T (AbaNT k)) :=
  let aStep : Finset (ContextFreeRule T (AbaNT k)) :=
    (Finset.univ : Finset (Fin (k - 1))).biUnion fun j =>
      if h : j.val + 1 < k - 1 then
        {⟨.aChain j, [.nonterminal (.aChain ⟨j.val + 1, h⟩)]⟩}
      else
        {⟨.aChain j, [.terminal a, .nonterminal (.a'Chain ⟨0, by omega⟩), .terminal b]⟩,
         ⟨.aChain j, [.terminal a, .terminal b]⟩}
  insert ⟨.bSym, [.terminal a, .nonterminal .b'Sym]⟩
    (insert ⟨.bSym, [.terminal a]⟩ aStep)

private noncomputable abbrev abaCD (a b : T) (k : ℕ) (hk : 2 ≤ k) : CDGrammarSystem T where
  NT := AbaNT k
  initial := .sChain ⟨0, by omega⟩
  degree := 2
  components i := if i.val = 0 then abaRules0 k hk else abaRules1 a b k

private theorem mem_abaRules0_iff {k : ℕ} (hk : 2 ≤ k) (r : ContextFreeRule T (AbaNT k)) :
    r ∈ (abaRules0 (T := T) k hk) ↔
      r = ⟨.b'Sym, [.nonterminal .bSym]⟩ ∨
      (∃ (j : Fin k) (h : j.val + 1 < k),
        r = ⟨.sChain j, [.nonterminal (.sChain ⟨j.val + 1, h⟩)]⟩) ∨
      (∃ (j : Fin k), ¬ j.val + 1 < k ∧
        r = ⟨.sChain j, [.nonterminal (.aChain ⟨0, by omega⟩), .nonterminal .bSym]⟩) ∨
      (∃ (j : Fin (k - 1)) (h : j.val + 1 < k - 1),
        r = ⟨.a'Chain j, [.nonterminal (.a'Chain ⟨j.val + 1, h⟩)]⟩) ∨
      (∃ (j : Fin (k - 1)), ¬ j.val + 1 < k - 1 ∧
        r = ⟨.a'Chain j, [.nonterminal (.aChain ⟨0, by omega⟩)]⟩) := by
  classical
  simp only [abaRules0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · split_ifs with h
      · exact Or.inr (Or.inl ⟨j, h, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, h, rfl⟩))
    · split_ifs with h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h, rfl⟩)))
  · rintro (rfl | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, by simp [h]⟩)
    · exact Or.inr (Or.inl ⟨j, by simp [h]⟩)
    · exact Or.inr (Or.inr ⟨j, by simp [h]⟩)
    · exact Or.inr (Or.inr ⟨j, by simp [h]⟩)

private theorem mem_abaRules1_iff {a b : T} {k : ℕ} (r : ContextFreeRule T (AbaNT k)) :
    r ∈ abaRules1 a b k ↔
      r = ⟨.bSym, [.terminal a, .nonterminal .b'Sym]⟩ ∨
      r = ⟨.bSym, [.terminal a]⟩ ∨
      (∃ (j : Fin (k - 1)) (h : j.val + 1 < k - 1),
        r = ⟨.aChain j, [.nonterminal (.aChain ⟨j.val + 1, h⟩)]⟩) ∨
      (∃ (j : Fin (k - 1)), ¬ j.val + 1 < k - 1 ∧
        (r = ⟨.aChain j,
            [.terminal a, .nonterminal (.a'Chain ⟨0, Nat.zero_lt_of_lt j.isLt⟩), .terminal b]⟩ ∨
         r = ⟨.aChain j, [.terminal a, .terminal b]⟩)) := by
  classical
  simp only [abaRules1, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨j, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · split_ifs at hj with h
      · simp only [Finset.mem_singleton] at hj
        exact Or.inr (Or.inr (Or.inl ⟨j, h, hj⟩))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact Or.inr (Or.inr (Or.inr ⟨j, h, hj⟩))
  · rintro (rfl | rfl | ⟨j, h, rfl⟩ | ⟨j, h, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, by simp [h]⟩)
    · exact Or.inr (Or.inr ⟨j, by simp [h]⟩)
    · exact Or.inr (Or.inr ⟨j, by simp [h]⟩)

private def pot0 {k : ℕ} : Symbol T (AbaNT k) → ℕ
  | .nonterminal (.sChain j) => k - j.val
  | .nonterminal (.a'Chain j) => (k - 1) - j.val
  | .nonterminal .b'Sym => 1
  | _ => 0

private def pot1 {k : ℕ} : Symbol T (AbaNT k) → ℕ
  | .nonterminal (.aChain j) => (k - 1) - j.val
  | .nonterminal .bSym => 1
  | _ => 0

private def wordPot {k : ℕ} (f : Symbol T (AbaNT k) → ℕ) (u : List (Symbol T (AbaNT k))) : ℕ :=
  (u.map f).sum

private theorem wordPot_append {k : ℕ} (f : Symbol T (AbaNT k) → ℕ)
    (u v : List (Symbol T (AbaNT k))) :
    wordPot f (u ++ v) = wordPot f u + wordPot f v := by
  simp [wordPot]

private theorem pot0_step {a b : T} {k : ℕ} (hk : 2 ≤ k) {u v : List (Symbol T (AbaNT k))}
    (h : ((abaCD a b k hk).component (0 : Fin 2)).Produces u v) :
    wordPot pot0 v + 1 = wordPot pot0 u := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  simp only [wordPot_append]
  have hrule : wordPot pot0 r.output + 1 =
      wordPot pot0 ([.nonterminal r.input] : List (Symbol T (AbaNT k))) := by
    change r ∈ abaRules0 k hk at hr
    rcases (mem_abaRules0_iff hk r).mp hr with
      rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [wordPot, pot0] <;> omega
  omega

private theorem pot1_step {a b : T} {k : ℕ} (hk : 2 ≤ k) {u v : List (Symbol T (AbaNT k))}
    (h : ((abaCD a b k hk).component (1 : Fin 2)).Produces u v) :
    wordPot pot1 v + 1 = wordPot pot1 u := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  simp only [wordPot_append]
  have hrule : wordPot pot1 r.output + 1 =
      wordPot pot1 ([.nonterminal r.input] : List (Symbol T (AbaNT k))) := by
    change r ∈ abaRules1 a b k at hr
    rcases (mem_abaRules1_iff r).mp hr with
      rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩ <;>
      simp [wordPot, pot1] <;> omega
  omega

private theorem pot_relatesInSteps {g : ContextFreeGrammar T} {f : Symbol T g.NT → ℕ}
    (hstep : ∀ {u v}, g.Produces u v → (v.map f).sum + 1 = (u.map f).sum)
    {u v : List (Symbol T g.NT)} {m : ℕ} (h : Relation.RelatesInSteps g.Produces u v m) :
    (v.map f).sum + m = (u.map f).sum := by
  induction h with
  | refl => simp
  | tail _ _ _ _ hp ih =>
    have := hstep hp
    omega

private theorem wordPot_map_terminal {N : Type} {f : Symbol T N → ℕ}
    (hterm : ∀ a : T, f (.terminal a) = 0) (l : List T) :
    ((l.map Symbol.terminal).map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, hterm, Nat.zero_add, ih]

private theorem not_relatesInSteps_of_pot_lt {g : ContextFreeGrammar T} {f : Symbol T g.NT → ℕ}
    (hstep : ∀ {u v}, g.Produces u v → (v.map f).sum + 1 = (u.map f).sum)
    {u v : List (Symbol T g.NT)} {k m : ℕ} (hkm : k ≤ m)
    (h : Relation.RelatesInSteps g.Produces u v m) (hlt : (u.map f).sum < k) : False := by
  have := pot_relatesInSteps hstep h
  omega

/-- Split a `≥ (p₁ + p₂)`-step derivation on `t₁ ++ [A] ++ t₂ ++ [B]` when every step drops
potential `f` by `1`, `f` vanishes on terminals, `f A = p₁`, and `f B = p₂`. -/
private theorem relatesInSteps_split_two_nonterminals {g : ContextFreeGrammar T}
    {f : Symbol T g.NT → ℕ}
    (hstep : ∀ {u v}, g.Produces u v → (v.map f).sum + 1 = (u.map f).sum)
    (hterm : ∀ a : T, f (.terminal a) = 0)
    {t₁ t₂ : List T} {A B : g.NT} {p₁ p₂ m : ℕ}
    (hA : f (.nonterminal A) = p₁) (hB : f (.nonterminal B) = p₂) (hm : p₁ + p₂ ≤ m)
    {v : List (Symbol T g.NT)}
    (h : Relation.RelatesInSteps g.Produces
      (t₁.map Symbol.terminal ++ [.nonterminal A] ++ t₂.map Symbol.terminal ++ [.nonterminal B])
      v m) :
    ∃ vA vB,
      Relation.RelatesInSteps g.Produces [.nonterminal A] vA p₁ ∧
      Relation.RelatesInSteps g.Produces [.nonterminal B] vB p₂ ∧
      v = t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ vB := by
  have htot := pot_relatesInSteps hstep h
  simp only [List.map_append, List.sum_append, wordPot_map_terminal hterm, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hA, hB] at htot
  have hmeq : m = p₁ + p₂ := by omega
  subst hmeq
  obtain ⟨p, q, m₁, m₂, hp, hq, hsum, rfl⟩ := ContextFreeGrammar.relatesInSteps_append_split h
  have hpot_p := pot_relatesInSteps hstep hp
  have hpot_q := pot_relatesInSteps hstep hq
  simp only [List.map_append, List.sum_append, wordPot_map_terminal hterm, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, hA, hB] at hpot_p hpot_q
  have hm₁ : m₁ = p₁ := by omega
  have hm₂ : m₂ = p₂ := by omega
  subst m₁ m₂
  obtain ⟨pa, pb, ma, mb, hpa, hpb, hsuma, rfl⟩ :=
    ContextFreeGrammar.relatesInSteps_append_split
      (u := t₁.map Symbol.terminal) (v := [.nonterminal A] ++ t₂.map Symbol.terminal)
      (by simpa [List.append_assoc] using hp)
  obtain ⟨hpa_eq, rfl⟩ := ContextFreeGrammar.relatesInSteps_map_terminal_iff.mp hpa
  obtain ⟨pc, pd, mc, md, hpc, hpd, hsumc, rfl⟩ :=
    ContextFreeGrammar.relatesInSteps_append_split
      (u := [.nonterminal A]) (v := t₂.map Symbol.terminal) hpb
  obtain ⟨hpd_eq, rfl⟩ := ContextFreeGrammar.relatesInSteps_map_terminal_iff.mp hpd
  have hmc : mc = p₁ := by omega
  subst mc
  exact ⟨pc, q, hpc, hq, by simp [hpa_eq, hpd_eq, List.append_assoc]⟩

/-- Combine two independent derivations from `A` and `B` inside `t₁ ++ [A] ++ t₂ ++ [B]`. -/
private theorem relatesInSteps_build_two_nonterminals {g : ContextFreeGrammar T}
    {t₁ t₂ : List T} {A B : g.NT} {vA vB : List (Symbol T g.NT)} {m₁ m₂ : ℕ}
    (hA : Relation.RelatesInSteps g.Produces [.nonterminal A] vA m₁)
    (hB : Relation.RelatesInSteps g.Produces [.nonterminal B] vB m₂) :
    Relation.RelatesInSteps g.Produces
      (t₁.map Symbol.terminal ++ [.nonterminal A] ++ t₂.map Symbol.terminal ++ [.nonterminal B])
      (t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ vB) (m₁ + m₂) := by
  have h1 := hA.map (t₁.map Symbol.terminal ++ · ++ t₂.map Symbol.terminal ++ [.nonterminal B])
    (fun _ _ hp => ((hp.append_left _).append_right _).append_right _)
  have h2 := hB.map (t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ ·)
    (fun _ _ hp => hp.append_left _)
  exact h1.trans h2

/-- Stepping through a deterministic linear nonterminal chain
`chain 0 → chain 1 → ... → chain (n - 1)` followed by an exit predicate `P` at the last index
takes exactly `n - j` steps from `chain j`. -/
private theorem relatesInSteps_linear_chain {g : ContextFreeGrammar T} {n : ℕ}
    (chain : Fin n → g.NT) (P : List (Symbol T g.NT) → Prop)
    (hprod : ∀ (j : Fin n) (v : List (Symbol T g.NT)),
      g.Produces [.nonterminal (chain j)] v ↔
        if h : j.val + 1 < n then v = [.nonterminal (chain ⟨j.val + 1, h⟩)] else P v) :
    ∀ (j : Fin n) {v : List (Symbol T g.NT)},
      Relation.RelatesInSteps g.Produces [.nonterminal (chain j)] v (n - j.val) ↔ P v := by
  suffices ∀ (d : ℕ) (j : Fin n), n - j.val = d → ∀ v,
      Relation.RelatesInSteps g.Produces [.nonterminal (chain j)] v d ↔ P v from
    fun j {_} => this (n - j.val) j rfl _
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    intro j hj v
    rw [Relation.RelatesInSteps.succ'_iff]
    by_cases hlt : j.val + 1 < n
    · simp only [hprod j, hlt, ↓reduceDIte, exists_eq_left]
      exact ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega) v
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [hprod j, hlt, ↓reduceDIte, Relation.RelatesInSteps.zero_iff, exists_eq_right]

private theorem abaCD_comp0_sChain {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    ∀ (j : Fin k) {v : List (Symbol T (AbaNT k))},
      Relation.RelatesInSteps ((abaCD a b k hk).component (0 : Fin 2)).Produces
        [.nonterminal (.sChain j)] v (k - j.val) ↔
      v = [.nonterminal (.aChain ⟨0, by omega⟩), .nonterminal .bSym] :=
  relatesInSteps_linear_chain (g := (abaCD a b k hk).component (0 : Fin 2)) AbaNT.sChain
    (· = [.nonterminal (.aChain ⟨0, by omega⟩), .nonterminal .bSym]) fun j v => by
    rw [ContextFreeGrammar.produces_nonterminal_iff]
    constructor
    · rintro ⟨r, hr, hri, rfl⟩
      rcases (mem_abaRules0_iff hk r).mp hr with
        rfl | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · cases hri
      · cases hri; simp [hj']
      · cases hri; simp [hj']
      · cases hri
      · cases hri
    · intro hv
      split_ifs at hv with hj
      · subst hv
        exact ⟨_, (mem_abaRules0_iff hk _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩)), rfl, rfl⟩
      · subst hv
        exact ⟨_, (mem_abaRules0_iff hk _).mpr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))), rfl, rfl⟩

private theorem abaCD_comp0_a'Chain {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    ∀ (j : Fin (k - 1)) {v : List (Symbol T (AbaNT k))},
      Relation.RelatesInSteps ((abaCD a b k hk).component (0 : Fin 2)).Produces
        [.nonterminal (.a'Chain j)] v ((k - 1) - j.val) ↔
      v = [.nonterminal (.aChain ⟨0, by omega⟩)] :=
  relatesInSteps_linear_chain (g := (abaCD a b k hk).component (0 : Fin 2)) AbaNT.a'Chain
    (· = [.nonterminal (.aChain ⟨0, by omega⟩)]) fun j v => by
    rw [ContextFreeGrammar.produces_nonterminal_iff]
    constructor
    · rintro ⟨r, hr, hri, rfl⟩
      rcases (mem_abaRules0_iff hk r).mp hr with
        rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
      · cases hri
      · cases hri
      · cases hri
      · cases hri; simp [hj']
      · cases hri; simp [hj']
    · intro hv
      split_ifs at hv with hj
      · subst hv
        exact ⟨_, (mem_abaRules0_iff hk _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))), rfl, rfl⟩
      · subst hv
        exact ⟨_, (mem_abaRules0_iff hk _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))), rfl, rfl⟩

private theorem abaCD_comp0_b'Sym {a b : T} {k : ℕ} (hk : 2 ≤ k) {v : List (Symbol T (AbaNT k))} :
    Relation.RelatesInSteps ((abaCD a b k hk).component (0 : Fin 2)).Produces
      [.nonterminal .b'Sym] v 1 ↔ v = [.nonterminal .bSym] := by
  rw [Relation.RelatesInSteps.succ'_iff]
  simp only [Relation.RelatesInSteps.zero_iff, exists_eq_right]
  rw [ContextFreeGrammar.produces_nonterminal_iff]
  constructor
  · rintro ⟨r, hr, hri, rfl⟩
    change r ∈ abaRules0 k hk at hr
    rcases (mem_abaRules0_iff hk r).mp hr with
      rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rfl
    · cases hri
    · cases hri
    · cases hri
    · cases hri
  · rintro rfl
    exact ⟨⟨.b'Sym, [.nonterminal .bSym]⟩, (mem_abaRules0_iff hk _).mpr (Or.inl rfl), rfl, rfl⟩

private theorem abaCD_comp1_aChain {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    ∀ (j : Fin (k - 1)) {v : List (Symbol T (AbaNT k))},
      Relation.RelatesInSteps ((abaCD a b k hk).component (1 : Fin 2)).Produces
        [.nonterminal (.aChain j)] v ((k - 1) - j.val) ↔
      v = [.terminal a, .nonterminal (.a'Chain ⟨0, by omega⟩), .terminal b] ∨
      v = [.terminal a, .terminal b] :=
  relatesInSteps_linear_chain (g := (abaCD a b k hk).component (1 : Fin 2)) AbaNT.aChain
    (fun v => v = [.terminal a, .nonterminal (.a'Chain ⟨0, by omega⟩), .terminal b] ∨
      v = [.terminal a, .terminal b]) fun j v => by
    rw [ContextFreeGrammar.produces_nonterminal_iff]
    constructor
    · rintro ⟨r, hr, hri, rfl⟩
      rcases (mem_abaRules1_iff r).mp hr with
        rfl | rfl | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl | rfl⟩
      · cases hri
      · cases hri
      · cases hri; simp [hj']
      · cases hri; simp [hj']
      · cases hri; simp [hj']
    · intro hv
      split_ifs at hv with hj
      · subst hv
        exact ⟨_, (mem_abaRules1_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))), rfl, rfl⟩
      · rcases hv with rfl | rfl
        · exact ⟨_, (mem_abaRules1_iff _).mpr
            (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩))), rfl, rfl⟩
        · exact ⟨_, (mem_abaRules1_iff _).mpr
            (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr rfl⟩))), rfl, rfl⟩

private theorem abaCD_comp1_bSym {a b : T} {k : ℕ} (hk : 2 ≤ k) {v : List (Symbol T (AbaNT k))} :
    Relation.RelatesInSteps ((abaCD a b k hk).component (1 : Fin 2)).Produces
      [.nonterminal .bSym] v 1 ↔
    v = [.terminal a, .nonterminal .b'Sym] ∨ v = [.terminal a] := by
  rw [Relation.RelatesInSteps.succ'_iff]
  simp only [Relation.RelatesInSteps.zero_iff, exists_eq_right]
  rw [ContextFreeGrammar.produces_nonterminal_iff]
  constructor
  · rintro ⟨r, hr, hri, rfl⟩
    change r ∈ abaRules1 a b k at hr
    rcases (mem_abaRules1_iff r).mp hr with
      rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases hri
    · cases hri
    · cases hri
  · rintro (rfl | rfl)
    · exact ⟨⟨.bSym, [.terminal a, .nonterminal .b'Sym]⟩,
        (mem_abaRules1_iff _).mpr (Or.inl rfl), rfl, rfl⟩
    · exact ⟨⟨.bSym, [.terminal a]⟩,
        (mem_abaRules1_iff _).mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩

private def abaForm1 (a b : T) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : List (Symbol T (AbaNT k)) :=
  (List.replicate n a).map Symbol.terminal ++ [.nonterminal (.aChain ⟨0, by omega⟩)] ++
    (List.replicate n b ++ List.replicate n a).map Symbol.terminal ++ [.nonterminal .bSym]

private def abaForm0 (a b : T) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : List (Symbol T (AbaNT k)) :=
  (List.replicate n a).map Symbol.terminal ++ [.nonterminal (.a'Chain ⟨0, by omega⟩)] ++
    (List.replicate n b ++ List.replicate n a).map Symbol.terminal ++ [.nonterminal .b'Sym]

private def abaTerm (a b : T) (k : ℕ) (n : ℕ) : List (Symbol T (AbaNT k)) :=
  (List.replicate n a ++ List.replicate n b ++ List.replicate n a).map Symbol.terminal

private theorem abaCD_atLeast_sound {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    (abaCD a b k hk).language (.atLeast k) ≤ Language.aba a b := by
  intro w hw
  have hinv : ∀ {v : List (Symbol T (AbaNT k))},
      (abaCD a b k hk).Derives (.atLeast k) [.nonterminal (.sChain ⟨0, by omega⟩)] v →
      v = [.nonterminal (.sChain ⟨0, by omega⟩)] ∨
      (∃ n : ℕ, v = abaForm1 a b k hk n) ∨
      (∃ n : ℕ, 1 ≤ n ∧ v = abaForm0 a b k hk n) ∨
      (∃ n : ℕ, 1 ≤ n ∧ v = abaTerm a b k n) ∨
      (wordPot pot0 v < k ∧ wordPot pot1 v < k ∧
        ∃ A : AbaNT k, Symbol.nonterminal A ∈ v) := by
    intro v hv
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨i, m, hkm, hm⟩ := hstep
      rcases ih with rfl | ⟨n, rfl⟩ | ⟨n, hn1, rfl⟩ | ⟨n, hn1, rfl⟩ | ⟨h0, h1, _⟩
      · match i with
        | ⟨0, _⟩ =>
          have hp := pot_relatesInSteps (f := pot0) (pot0_step hk) hm
          have hmeq : m = k := by simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, pot0] at hp; omega
          subst hmeq
          rw [(abaCD_comp0_sChain hk ⟨0, by omega⟩).mp hm]
          exact Or.inr (Or.inl ⟨0, by simp [abaForm1]⟩)
        | ⟨1, _⟩ =>
          exact False.elim (not_relatesInSteps_of_pot_lt (pot1_step hk) hkm hm
            (by simp [pot1]; omega))
      · match i with
        | ⟨0, _⟩ =>
          exact False.elim (not_relatesInSteps_of_pot_lt (pot0_step hk) hkm hm
            (by simp [abaForm1, pot0]; omega))
        | ⟨1, _⟩ =>
          obtain ⟨vA, vB, hA, hB, rfl⟩ := relatesInSteps_split_two_nonterminals
            (p₁ := k - 1) (p₂ := 1)
            (pot1_step hk) (fun _ => rfl) (by simp [pot1]) (by simp [pot1]) (by omega) hm
          have hvA := (abaCD_comp1_aChain hk ⟨0, by omega⟩).mp (by simpa using hA)
          have hvB := (abaCD_comp1_bSym hk).mp hB
          have hrep_a : List.replicate (n + 1) a = List.replicate n a ++ [a] := List.replicate_succ'
          have hrep_b : List.replicate (n + 1) b = b :: List.replicate n b := List.replicate_succ
          rcases hvA with rfl | rfl <;> rcases hvB with rfl | rfl
          · refine Or.inr (Or.inr (Or.inl ⟨n + 1, Nat.succ_pos n, ?_⟩))
            simp only [abaForm0, hrep_a, hrep_b, List.map_append, List.map_cons, List.map_nil,
              List.append_assoc, List.cons_append, List.nil_append]
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by simp [wordPot, pot0]; omega,
               by simp [wordPot, pot1]; omega, .a'Chain ⟨0, by omega⟩, by simp⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by simp [wordPot, pot0]; omega,
               by simp [wordPot, pot1]; omega, .b'Sym, by simp⟩)))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨n + 1, Nat.succ_pos n, ?_⟩)))
            simp only [abaTerm, hrep_a, hrep_b, List.map_append, List.map_cons, List.map_nil,
              List.append_assoc, List.cons_append, List.nil_append]
      · match i with
        | ⟨0, _⟩ =>
          obtain ⟨vA, vB, hA, hB, rfl⟩ := relatesInSteps_split_two_nonterminals
            (p₁ := k - 1) (p₂ := 1)
            (pot0_step hk) (fun _ => rfl) (by simp [pot0]) (by simp [pot0]) (by omega) hm
          rw [(abaCD_comp0_a'Chain hk ⟨0, by omega⟩).mp hA, (abaCD_comp0_b'Sym hk).mp hB]
          exact Or.inr (Or.inl ⟨n, rfl⟩)
        | ⟨1, _⟩ =>
          exact False.elim (not_relatesInSteps_of_pot_lt (pot1_step hk) hkm hm
            (by simp [abaForm0, pot1]; omega))
      · match i with
        | ⟨0, _⟩ =>
          exact False.elim (not_relatesInSteps_of_pot_lt (pot0_step hk) hkm hm
            (by simp [abaTerm, pot0]; omega))
        | ⟨1, _⟩ =>
          exact False.elim (not_relatesInSteps_of_pot_lt (pot1_step hk) hkm hm
            (by simp [abaTerm, pot1]; omega))
      · match i with
        | ⟨0, _⟩ => exact False.elim (not_relatesInSteps_of_pot_lt (pot0_step hk) hkm hm h0)
        | ⟨1, _⟩ => exact False.elim (not_relatesInSteps_of_pot_lt (pot1_step hk) hkm hm h1)
  rcases hinv hw with hst | ⟨n, h1⟩ | ⟨n, _, h0⟩ | ⟨n, hn1, ht⟩ | ⟨_, _, _, hA⟩
  · cases w <;> simp at hst
  · exact absurd
      (h1 ▸ (by simp [abaForm1] : Symbol.nonterminal (AbaNT.bSym : AbaNT k) ∈ abaForm1 a b k hk n))
      (by simp)
  · exact absurd
      (h0 ▸ (by simp [abaForm0] : Symbol.nonterminal (AbaNT.b'Sym : AbaNT k) ∈ abaForm0 a b k hk n))
      (by simp)
  · exact ⟨n, hn1, List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) ht⟩
  · simp at hA

private theorem abaCD_exact_complete {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    Language.aba a b ≤ (abaCD a b k hk).language (.exact k) := by
  rintro w ⟨n, hn1, rfl⟩
  have hlen : k - 1 + 1 = k := by omega
  have hinit : (abaCD a b k hk).Derives (.exact k)
      [.nonterminal (.sChain ⟨0, by omega⟩)] (abaForm1 a b k hk 0) :=
    Relation.ReflTransGen.single ⟨(0 : Fin 2), by
      change Relation.RelatesInSteps _ _ _ k
      simpa [abaForm1] using (abaCD_comp0_sChain (a := a) (b := b) hk ⟨0, by omega⟩).mpr rfl⟩
  have hstep_cycle : ∀ m : ℕ,
      (abaCD a b k hk).Derives (.exact k) (abaForm1 a b k hk m) (abaForm1 a b k hk (m + 1)) := by
    intro m
    have hrep_a : List.replicate (m + 1) a = List.replicate m a ++ [a] := List.replicate_succ'
    have hrep_b : List.replicate (m + 1) b = b :: List.replicate m b := List.replicate_succ
    have hp1 : (abaCD a b k hk).PhaseStep (.exact k) (1 : Fin 2)
        (abaForm1 a b k hk m) (abaForm0 a b k hk (m + 1)) := by
      have h := relatesInSteps_build_two_nonterminals
        (t₁ := List.replicate m a) (t₂ := List.replicate m b ++ List.replicate m a)
        (by simpa using (abaCD_comp1_aChain (a := a) (b := b) hk ⟨0, by omega⟩).mpr (Or.inl rfl))
        ((abaCD_comp1_bSym hk).mpr (Or.inl rfl))
      rw [hlen] at h
      change Relation.RelatesInSteps _ _ _ k
      simpa only [abaForm1, abaForm0, hrep_a, hrep_b, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using h
    have hp0 : (abaCD a b k hk).PhaseStep (.exact k) (0 : Fin 2)
        (abaForm0 a b k hk (m + 1)) (abaForm1 a b k hk (m + 1)) := by
      have h := relatesInSteps_build_two_nonterminals
        (t₁ := List.replicate (m + 1) a)
        (t₂ := List.replicate (m + 1) b ++ List.replicate (m + 1) a)
        (by simpa using (abaCD_comp0_a'Chain (a := a) (b := b) hk ⟨0, by omega⟩).mpr rfl)
        ((abaCD_comp0_b'Sym hk).mpr rfl)
      rw [hlen] at h
      change Relation.RelatesInSteps _ _ _ k
      exact h
    exact (Relation.ReflTransGen.single ⟨(1 : Fin 2), hp1⟩).tail ⟨(0 : Fin 2), hp0⟩
  have hreach : ∀ m : ℕ,
      (abaCD a b k hk).Derives (.exact k)
        [.nonterminal (.sChain ⟨0, by omega⟩)] (abaForm1 a b k hk m) := by
    intro m
    induction m with
    | zero => exact hinit
    | succ m ih => exact ih.trans (hstep_cycle m)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hfin : (abaCD a b k hk).PhaseStep (.exact k) (1 : Fin 2)
      (abaForm1 a b k hk m) (abaTerm a b k (m + 1)) := by
    have hrep_a : List.replicate (m + 1) a = List.replicate m a ++ [a] := List.replicate_succ'
    have hrep_b : List.replicate (m + 1) b = b :: List.replicate m b := List.replicate_succ
    have h := relatesInSteps_build_two_nonterminals
      (t₁ := List.replicate m a) (t₂ := List.replicate m b ++ List.replicate m a)
      (by simpa using (abaCD_comp1_aChain (a := a) (b := b) hk ⟨0, by omega⟩).mpr (Or.inr rfl))
      ((abaCD_comp1_bSym hk).mpr (Or.inr rfl))
    rw [hlen] at h
    change Relation.RelatesInSteps _ _ _ k
    simpa only [abaForm1, abaTerm, hrep_a, hrep_b, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] using h
  exact (hreach m).tail ⟨(1 : Fin 2), hfin⟩

private theorem abaCD_exact_le_atLeast {a b : T} {k : ℕ} (hk : 2 ≤ k) :
    (abaCD a b k hk).language (.exact k) ≤ (abaCD a b k hk).language (.atLeast k) :=
  fun _ hw => Relation.ReflTransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨i, k, le_rfl, hi⟩) _ _ hw

/-- For every `k ≥ 2`, `{a^n b^n a^n | n ≥ 1}` lies in `CD_2(=k)`. -/
theorem aba_mem_cdLanguageClass_two_exact (a b : T) {k : ℕ} (hk : 2 ≤ k) :
    Language.aba a b ∈ CDLanguageClass T 2 (.exact k) :=
  ⟨abaCD a b k hk, rfl, le_antisymm ((abaCD_exact_le_atLeast hk).trans (abaCD_atLeast_sound hk))
    (abaCD_exact_complete hk)⟩

/-- For every `k ≥ 2`, `{a^n b^n a^n | n ≥ 1}` lies in `CD_2(≥k)`. -/
theorem aba_mem_cdLanguageClass_two_atLeast (a b : T) {k : ℕ} (hk : 2 ≤ k) :
    Language.aba a b ∈ CDLanguageClass T 2 (.atLeast k) :=
  ⟨abaCD a b k hk, rfl, le_antisymm (abaCD_atLeast_sound hk)
    ((abaCD_exact_complete hk).trans (abaCD_exact_le_atLeast hk))⟩

/-- **Strict separation in `=k`-mode (`k ≥ 2`)** [DassowPaunRozenberg1997, §3.3]: over any
nontrivial terminal alphabet `T`, `CD_1(=k) ⊂ CD_2(=k)`. -/
theorem cdLanguageClass_one_exact_ssubset_two [Nontrivial T] {k : ℕ} (hk : 2 ≤ k) :
    CDLanguageClass T 1 (.exact k) ⊂ CDLanguageClass T 2 (.exact k) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) _, fun heq => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : Language.aba a b ∈ CDLanguageClass T 1 (.exact k) :=
    heq ▸ aba_mem_cdLanguageClass_two_exact a b hk
  rw [cdLanguageClass_one_exact (by omega)] at hmem
  exact Language.not_isContextFree_aba hab hmem

/-- **Strict separation in `≥k`-mode (`k ≥ 2`)** [DassowPaunRozenberg1997, §3.3]: over any
nontrivial terminal alphabet `T`, `CD_1(≥k) ⊂ CD_2(≥k)`. -/
theorem cdLanguageClass_one_atLeast_ssubset_two [Nontrivial T] {k : ℕ} (hk : 2 ≤ k) :
    CDLanguageClass T 1 (.atLeast k) ⊂ CDLanguageClass T 2 (.atLeast k) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) _, fun heq => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : Language.aba a b ∈ CDLanguageClass T 1 (.atLeast k) :=
    heq ▸ aba_mem_cdLanguageClass_two_atLeast a b hk
  rw [cdLanguageClass_one_atLeast] at hmem
  exact Language.not_isContextFree_aba hab hmem

end DegreeTwoSeparation

end Cslib
