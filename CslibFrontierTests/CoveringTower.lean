/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

import CslibFrontier.Foundations.Combinatorics.CoveringTower.Defs
import CslibFrontier.Foundations.GroupTheory.SLTower.Tower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Tests of the covering-tower interface: a one-level tower with two chambers joined by one
typed edge and its routes, plus non-vacuous multi-level, multi-type `SLTower` instances exercising
all covering, near-pair, host, and route fields. -/

namespace CslibFrontierTests.CoveringTower

open Cslib.CoveringTower

/-- One level (`J = 0`), one type (`h = 1`), two chambers `0, 1` joined by one edge `()`, `b = 2`
places at the single vertex, no near pairs, degree `r = 1`, and `D = 1`. -/
abbrev twoChambers : Tower 1 2 1 0 1 where
  X _ := Fin 2
  Ed _ := Unit
  V _ _ := Unit
  Fl := Fin 2
  Nr := Empty
  e0 _ := 0
  e1 _ := 1
  e_ne _ := by decide
  ty _ := 0
  card_ed _ _ i := by fin_cases i; decide
  deg _ _ c i := by fin_cases i; fin_cases c <;> decide
  vx _ _ := ()
  co _ c := c
  vx_co _ _ := ⟨fun c c' h => (Prod.ext_iff.1 h).2, fun ⟨(), c⟩ => ⟨c, rfl⟩⟩
  card_fl := rfl
  cN := Empty.elim
  dN := Empty.elim
  n_ne := fun ν => ν.elim
  nr _ i := {
    toFun := fun e => absurd (Subsingleton.elim (α := Fin 1) _ i) e.property
    invFun := fun p => p.2.elim
    left_inv := fun e => absurd (Subsingleton.elim (α := Fin 1) _ i) e.property
    right_inv := fun p => p.2.elim }
  nr_vx0 _ i e := absurd (Subsingleton.elim (α := Fin 1) _ i) e.property
  nr_vx1 _ i e := absurd (Subsingleton.elim (α := Fin 1) _ i) e.property
  nr_co _ i e := absurd (Subsingleton.elim (α := Fin 1) _ i) e.property
  π c := c
  πE e := e
  πV v := v
  π_ends h := absurd h (Nat.not_lt_zero _)
  π_ty h := absurd h (Nat.not_lt_zero _)
  card_X _ h := absurd h (Nat.not_lt_zero _)
  fibre h := absurd h (Nat.not_lt_zero _)
  π_vx h := absurd h (Nat.not_lt_zero _)
  π_co h := absurd h (Nat.not_lt_zero _)
  host _ _ := 0
  host_inj h := absurd h (Nat.not_lt_zero _)
  host_vx h := absurd h (Nat.not_lt_zero _)

/-- Routes of length at most `1`: the edge for distinct chambers, nothing otherwise. The edge is
used once from `0` to `1` and once from `1` to `0`. -/
def twoChambersRoutes : Routes twoChambers 1 2 where
  rt c c' := if c = c' then [] else [()]
  walk c c' := by
    fin_cases c <;> fin_cases c' <;>
      simp [Tower.Walk, Tower.step, twoChambers]
  len c c' := by split_ifs <;> simp
  use e := by cases e; decide

/-- A route between distinct chambers has positive length. -/
example : 0 < (twoChambersRoutes.rt (0 : Fin 2) 1).length := by decide

/-- `use` counts both directions: no routes use the edge at most once. -/
example : IsEmpty (Routes twoChambers 1 1) := by
  refine ⟨fun R => ?_⟩
  have hne : ∀ c c' : Fin 2, c ≠ c' → R.rt c c' ≠ [] := fun c c' h e => by
    have := R.walk c c'
    rw [e] at this
    exact h this
  have h01 := hne 0 1 (by decide)
  have h10 := hne 1 0 (by decide)
  have hcount : ∀ l : List Unit, l ≠ [] → 1 ≤ l.count () := fun l hl => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    simp
  have := R.use ()
  simp only [Fin.sum_univ_two] at this
  have := hcount _ h01
  have := hcount _ h10
  omega

/-! ### The route API of `CoveringTower.Defs` -/

/-- Reversing a route gives a walk back. -/
example : twoChambers.Walk (1 : Fin 2) (twoChambersRoutes.rt 0 1).reverse 0 :=
  Tower.walk_reverse (twoChambersRoutes.walk 0 1)

/-- The path from `0` back to `0` by way of `1` is a walk of length at most `2 m = 2`. -/
example : twoChambers.Walk (0 : Fin 2) (twoChambersRoutes.path 0 0 1) 0 ∧
    (twoChambersRoutes.path 0 0 1).length ≤ 2 :=
  ⟨twoChambersRoutes.path_walk 0 0 1, twoChambersRoutes.length_path 0 0 1⟩

/-- The path from `0` to `1` by way of `0` reaches `1` at its first visit `pl`, and every step
before is the edge between successive chambers. -/
example : twoChambersRoutes.pn 0 1 0 (twoChambersRoutes.pl 0 1 0) = 1 ∧
    ∀ s < twoChambersRoutes.pl 0 1 0, ∃ e, (twoChambersRoutes.path 0 1 0)[s]? = some e ∧
      s(twoChambers.e0 e, twoChambers.e1 e) =
        s(twoChambersRoutes.pn 0 1 0 s, twoChambersRoutes.pn 0 1 0 (s + 1)) := by
  refine ⟨twoChambersRoutes.pn_pl 0 1 0, fun s hs => ?_⟩
  obtain ⟨e, h1, h2, -⟩ := twoChambersRoutes.exists_edge 0 1 0 hs
  exact ⟨e, h1, h2⟩

/-! ### Multi-level, multi-type non-vacuity (`Cslib.SLTower.tower`) -/

/-- `Cslib.SLTower.tower 2 1` is a genuine multi-type (`h = 2`), multi-level (`J = 3`),
degree-`D = 2` covering tower whose near-pair (`Nr`, `n_ne`, `nr`, `nr_vx0`, `nr_vx1`, `nr_co`),
covering-step (`π_ends`, `π_ty`, `card_X`, `fibre`, `π_vx`, `π_co`), and host (`host_inj`,
`host_vx`) fields are all non-vacuously inhabited. -/
example :
    let T := Cslib.SLTower.tower 2 1 (by decide)
    Cslib.SLTower.ee 2 = 1 ∧ 2 ^ Cslib.SLTower.ee 2 = 2 ∧ Cslib.SLTower.JJ 2 1 = 3 ∧
      (∃ ν : T.Nr, T.cN ν ≠ T.dN ν) ∧
      (∃ (e : {e : T.Ed 0 // T.ty e ≠ (0 : Fin 2)}),
        let hj : 0 ≤ Cslib.SLTower.JJ 2 1 := by decide
        let p := T.nr hj 0 e
        T.vx 0 (T.e0 e.val) = p.1 ∧ T.vx 0 (T.e1 e.val) = p.1 ∧
          s(T.co 0 (T.e0 e.val), T.co 0 (T.e1 e.val)) = s(T.cN p.2, T.dN p.2) ∧
          s(T.e0 (T.πE e.val), T.e1 (T.πE e.val)) = s(T.π (T.e0 e.val), T.π (T.e1 e.val)) ∧
          T.ty (T.πE e.val) = T.ty e.val ∧
          1 ≤ (Finset.univ.filter fun e' : T.Ed 0 => T.πE e' = T.πE e.val).card ∧
          (Finset.univ.filter fun e' : T.Ed 0 => T.πE e' = T.πE e.val).card ≤ 2) ∧
      (0 < Fintype.card (T.X 1) ∧ Fintype.card (T.X 0) = 2 * Fintype.card (T.X 1)) ∧
      (∃ c : T.X 0, T.vx 0 (T.π c) = T.πV (T.vx 0 c) ∧ T.co 0 (T.π c) = T.co 0 c) ∧
      (∃ v₁ v₂ : T.V 0 0, v₁ ≠ v₂ ∧ T.host 0 v₁ ≠ T.host 0 v₂ ∧
        T.vx 0 (T.host 0 v₁) = T.πV v₁) := by
  intro T
  have hj : 0 ≤ Cslib.SLTower.JJ 2 1 := by decide
  have hjlt : 0 < Cslib.SLTower.JJ 2 1 := by decide
  let c₀ : T.X 0 := QuotientGroup.mk 1
  let e₁ : T.Ed 0 := Cslib.SLTower.edge (h := 2) (n := 1) (by decide) (1 : Fin 2) c₀
  have hty : T.ty e₁ ≠ (0 : Fin 2) := by
    change (Cslib.SLTower.edge (h := 2) (n := 1) (by decide) (1 : Fin 2) c₀).kind ≠ 0
    rw [Cslib.SLTower.edge_type]
    decide
  let e₁' : {e : T.Ed 0 // T.ty e ≠ (0 : Fin 2)} := ⟨e₁, hty⟩
  have hfib : 1 ≤ (Finset.univ.filter fun e' : T.Ed 0 => T.πE e' = T.πE e₁).card :=
    Finset.card_pos.2 ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hpos1 : 0 < Fintype.card (T.X 1) :=
    Fintype.card_pos_iff.2 ⟨(QuotientGroup.mk 1 : T.X 1)⟩
  have hcardV : 1 < Fintype.card (T.V 0 0) := by
    have hc0 : Fintype.card (T.X 0) = 2 * Fintype.card (T.X 1) := T.card_X 0 hjlt
    have hc1 : Fintype.card (T.X 1) = 2 * Fintype.card (T.X 2) := T.card_X 1 (by decide)
    have hpos2 : 0 < Fintype.card (T.X 2) :=
      Fintype.card_pos_iff.2 ⟨(QuotientGroup.mk 1 : T.X 2)⟩
    have hvc : Fintype.card (T.X 0) = Fintype.card (T.V 0 0) * 2 := by
      simpa [Fintype.card_prod, T.card_fl, show 2 ^ Cslib.SLTower.ee 2 = 2 by decide] using
        Fintype.card_congr (Equiv.ofBijective _ (T.vx_co hj 0))
    omega
  obtain ⟨v₁, v₂, hvne⟩ := Fintype.exists_pair_of_one_lt_card hcardV
  refine ⟨by decide, by decide, by decide,
    ⟨(T.nr hj 0 e₁').2, T.n_ne _⟩,
    ⟨e₁', T.nr_vx0 hj 0 e₁', T.nr_vx1 hj 0 e₁', T.nr_co hj 0 e₁',
      T.π_ends hjlt e₁, T.π_ty hjlt e₁, hfib, T.fibre hjlt (T.πE e₁)⟩,
    ⟨hpos1, T.card_X 0 hjlt⟩,
    ⟨c₀, T.π_vx hjlt 0 c₀, T.π_co hjlt 0 c₀⟩,
    ⟨v₁, v₂, hvne, fun h => hvne (T.host_inj hjlt 0 h), T.host_vx hjlt 0 v₁⟩⟩

/-- `Cslib.SLTower.tower 3 1` (`h = 3`, `b = D = 8`, `J = 2`) also admits routes via
`Cslib.SLTower.exists_diam` and `Cslib.SLTower.exists_routes`. -/
example :
    Cslib.SLTower.JJ 3 1 = 2 ∧
      ∃ m Uu, Nonempty (Routes (Cslib.SLTower.tower 3 1 (by decide)) m Uu) := by
  obtain ⟨C, hC⟩ := Cslib.SLTower.exists_diam 3 (by decide) (by decide)
  exact ⟨by decide, _, _, Cslib.SLTower.exists_routes (by decide) (hC 1)⟩

end CslibFrontierTests.CoveringTower
