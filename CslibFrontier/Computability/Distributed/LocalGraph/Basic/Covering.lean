/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic.Protocol
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ProperColoring

/-!
# Covering Maps and Synchronous `LOCAL` Fiber Invariance

Covering maps on simple graphs (`GraphCovering`) and port-numbered networks (`PortCovering`),
round-by-round fiber state invariance for deterministic synchronous broadcast and port-numbered
`LOCAL` protocols, and general symmetry-breaking impossibility steps towards `#7505` for unique
leader election (`ElectsUniqueLeader`) and proper coloring (after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], Chapter 7).

## Main definitions

* `Cslib.Distributed.LocalGraph.GraphCovering`, `PortCovering`: surjective graph covering maps
  bijective on neighborhoods and port-preserving covering maps.
* `Cslib.Distributed.LocalGraph.ElectsUniqueLeader`: unique-leader output predicate `∃! u, f u`.

## Main results

* `Cslib.Distributed.LocalGraph.PortCovering.toGraphCovering`: every port-preserving covering
  induces a neighborhood-bijective `GraphCovering`.
* `Cslib.Distributed.LocalGraph.BroadcastProtocol.state_eq_of_graphCovering`: fiber state
  invariance under surjective neighborhood-bijective graph coverings across all rounds `r : ℕ`.
* `Cslib.Distributed.LocalGraph.PortProtocol.state_eq_of_portCovering`: fiber state invariance
  under port-preserving coverings across all rounds `r : ℕ` (simple-graph synchronous step after
  Theorem 7.1 of `[HirvonenSuomela2020]` and `[Angluin1980b]`).
* `Cslib.Distributed.LocalGraph.PortProtocol.not_electsUniqueLeader_of_portCovering`,
  `BroadcastProtocol.not_electsUniqueLeader_of_graphCovering`: impossibility of deterministic
  anonymous leader election whenever every base vertex has at least two distinct fiber preimages.
* `Cslib.Distributed.LocalGraph.PortProtocol.not_isProperColoring_of_portCovering`,
  `BroadcastProtocol.not_isProperColoring_of_graphCovering`: if `¬ G₂.Colorable q`, no
  deterministic anonymous protocol properly `q`-colors a cover `G₁` of `G₂`.

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
* [J. Hirvonen and J. Suomela, *Distributed Algorithms 2020*][HirvonenSuomela2020], Chapter 7
-/

public section

namespace Cslib.Distributed.LocalGraph

/-! ### Covering maps and Angluin fiber state invariance -/

/-- A surjective graph covering map `φ : V₁ → V₂` from `G₁` to `G₂`: `φ` is surjective, preserves
adjacency, and maps `G₁.neighborSet u` bijectively onto `G₂.neighborSet (φ u)` for every vertex
`u : V₁`. -/
structure GraphCovering {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (φ : V₁ → V₂) : Prop where
  /-- Every vertex of `G₂` lies in the image of `φ`. -/
  surjective : Function.Surjective φ
  /-- `φ` preserves adjacency forward. -/
  adj : ∀ {u v : V₁}, G₁.Adj u v → G₂.Adj (φ u) (φ v)
  /-- `φ` is injective on each neighborhood `G₁.neighborSet u`. -/
  injOn_neighborSet : ∀ u : V₁, Set.InjOn φ (G₁.neighborSet u)
  /-- `φ` maps `G₁.neighborSet u` onto `G₂.neighborSet (φ u)`. -/
  surjOn_neighborSet : ∀ u : V₁, Set.SurjOn φ (G₁.neighborSet u) (G₂.neighborSet (φ u))

namespace GraphCovering

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ → V₂}

/-- Pushing neighbor multisets forward along a `GraphCovering` yields the neighbor multiset in the
base graph. -/
theorem map_neighborFinset_val [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hφ : GraphCovering G₁ G₂ φ) (u : V₁) :
    (G₁.neighborFinset u).val.map φ = (G₂.neighborFinset (φ u)).val := by
  classical
  have hinj : Set.InjOn φ (G₁.neighborFinset u : Set V₁) := by
    rw [SimpleGraph.coe_neighborFinset]
    exact hφ.injOn_neighborSet u
  have himg : (G₁.neighborFinset u).image φ = G₂.neighborFinset (φ u) := by
    ext v'
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ hφ.adj hw, fun hv' => hφ.surjOn_neighborSet u hv'⟩
  rw [← himg, Finset.image_val_of_injOn hinj]

/-- A `GraphCovering` preserves vertex degrees. -/
theorem degree_eq [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hφ : GraphCovering G₁ G₂ φ) (u : V₁) :
    G₁.degree u = G₂.degree (φ u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_def, Finset.card_def, ← hφ.map_neighborFinset_val u, Multiset.card_map]

end GraphCovering

/-- A port-preserving covering map `φ : V₁ → V₂` from `(G₁, N₁)` to `(G₂, N₂)` (after
[Angluin][Angluin1980b] and [Hirvonen and Suomela][HirvonenSuomela2020], §7.1, p. 115). -/
structure PortCovering {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (N₁ : PortNumbering G₁) (N₂ : PortNumbering G₂)
    (φ : V₁ → V₂) : Prop where
  /-- Every vertex of `G₂` lies in the image of `φ`. -/
  surjective : Function.Surjective φ
  /-- `φ` preserves adjacency forward. -/
  adj : ∀ {u v : V₁}, G₁.Adj u v → G₂.Adj (φ u) (φ v)
  /-- `φ` preserves vertex degrees. -/
  degree_eq : ∀ u : V₁, G₁.degree u = G₂.degree (φ u)
  /-- `φ` preserves local port indices on all incident edges. -/
  port_val_eq : ∀ (u : V₁) (w : G₁.neighborSet u),
    (N₂.port (φ u) ⟨φ w.val, adj w.property⟩).val = (N₁.port u w).val

namespace PortCovering

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
  {φ : V₁ → V₂}

/-- Every `PortCovering` is a neighborhood-bijective `GraphCovering`. -/
theorem toGraphCovering (hφ : PortCovering N₁ N₂ φ) : GraphCovering G₁ G₂ φ where
  surjective := hφ.surjective
  adj := hφ.adj
  injOn_neighborSet u w₁ hw₁ w₂ hw₂ heq := by
    have hsub' : (⟨φ w₁, hφ.adj hw₁⟩ : G₂.neighborSet (φ u)) = ⟨φ w₂, hφ.adj hw₂⟩ :=
      Subtype.ext heq
    have hp : (N₁.port u ⟨w₁, hw₁⟩).val = (N₁.port u ⟨w₂, hw₂⟩).val := by
      rw [← hφ.port_val_eq u ⟨w₁, hw₁⟩, ← hφ.port_val_eq u ⟨w₂, hw₂⟩, hsub']
    exact congrArg Subtype.val ((N₁.port u).injective (Fin.ext hp))
  surjOn_neighborSet u v' hv' := by
    let j : Fin (G₂.degree (φ u)) := N₂.port (φ u) ⟨v', hv'⟩
    let i : Fin (G₁.degree u) := ⟨j.val, (hφ.degree_eq u).symm ▸ j.isLt⟩
    let w := (N₁.port u).symm i
    refine ⟨w.val, w.property, ?_⟩
    have hp : (N₂.port (φ u) ⟨φ w.val, hφ.adj w.property⟩).val = j.val := by
      rw [hφ.port_val_eq u w]
      simp only [w, Equiv.apply_symm_apply, i]
    exact congrArg Subtype.val ((N₂.port (φ u)).injective (Fin.ext hp))

end PortCovering

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): on synchronous
simple-graph networks, if `φ : V₁ → V₂` is a `GraphCovering` preserving local inputs, then every
node `u : V₁` has the exact same local state as `φ u` in every round `r : ℕ`. -/
theorem BroadcastProtocol.state_eq_of_graphCovering {V₁ V₂ I S M O : Type*}
    (P : BroadcastProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {φ : V₁ → V₂} (hφ : GraphCovering G₁ G₂ φ)
    {x₁ : V₁ → I} {x₂ : V₂ → I} (hx : ∀ u, x₁ u = x₂ (φ u)) (r : ℕ) (u : V₁) :
    P.state G₁ x₁ r u = P.state G₂ x₂ r (φ u) := by
  induction r generalizing u with
  | zero => simp only [state_zero, hx u]
  | succ r ih =>
    rw [state_succ, state_succ, ih u]
    congr 1
    have hcongr :
        ((G₁.neighborFinset u).val.map fun w => P.send r (P.state G₁ x₁ r w)) =
        (G₁.neighborFinset u).val.map ((fun v => P.send r (P.state G₂ x₂ r v)) ∘ φ) :=
      Multiset.map_congr rfl fun w _ => by
        dsimp only [Function.comp_apply]
        rw [ih w]
    rw [hcongr, ← Multiset.map_map, hφ.map_neighborFinset_val u]

/-- Output invariance of `BroadcastProtocol.run` along a `GraphCovering`. -/
theorem BroadcastProtocol.run_eq_of_graphCovering {V₁ V₂ I S M O : Type*}
    (P : BroadcastProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {φ : V₁ → V₂} (hφ : GraphCovering G₁ G₂ φ)
    {x₁ : V₁ → I} {x₂ : V₂ → I} (hx : ∀ u, x₁ u = x₂ (φ u)) (r : ℕ) (u : V₁) :
    P.run G₁ x₁ r u = P.run G₂ x₂ r (φ u) :=
  congrArg P.output (P.state_eq_of_graphCovering hφ hx r u)

private theorem portRecv_congr {S M : Type*} (P_recv : ℕ → (d : ℕ) → S → (Fin d → M) → S)
    {r d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {m₁ : Fin d₁ → M} {m₂ : Fin d₂ → M}
    (hm : ∀ (i₁ : Fin d₁) (i₂ : Fin d₂), i₁.val = i₂.val → m₁ i₁ = m₂ i₂) :
    P_recv r d₁ s₁ m₁ = P_recv r d₂ s₂ m₂ := by
  subst hd hs
  exact congrArg _ (funext fun i => hm i i rfl)

private theorem portSend_congr {S M : Type*} (P_send : ℕ → (d : ℕ) → S → Fin d → M)
    {r d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {j₁ : Fin d₁} {j₂ : Fin d₂} (hj : j₁.val = j₂.val) :
    P_send r d₁ s₁ j₁ = P_send r d₂ s₂ j₂ := by
  subst hd hs
  cases Fin.ext hj
  rfl

/-- Step towards `#7505` (not the cited endpoint, after Theorem 7.1 of
[Hirvonen and Suomela][HirvonenSuomela2020], pp. 118–119, and [Angluin][Angluin1980b]): on
synchronous simple-graph port-numbered networks, if `φ` is a `PortCovering` preserving local
inputs, then every deterministic `PortProtocol` produces identical states along fibers in every
round `r : ℕ`. -/
theorem PortProtocol.state_eq_of_portCovering {V₁ V₂ I S M O : Type*}
    (P : PortProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ)
    {x₁ : V₁ → I} {x₂ : V₂ → I} (hx : ∀ u, x₁ u = x₂ (φ u)) (r : ℕ) (u : V₁) :
    P.state N₁ x₁ r u = P.state N₂ x₂ r (φ u) := by
  induction r generalizing u with
  | zero => simp only [state_zero, hφ.degree_eq u, hx u]
  | succ r ih =>
    rw [state_succ, state_succ]
    refine portRecv_congr P.recv (hφ.degree_eq u) (ih u) fun i₁ i₂ hi => ?_
    let w₁ := (N₁.port u).symm i₁
    have hw₂ : (N₂.port (φ u)).symm i₂ = ⟨φ w₁.val, hφ.adj w₁.property⟩ := by
      apply (N₂.port (φ u)).injective
      apply Fin.ext
      rw [Equiv.apply_symm_apply, hφ.port_val_eq u w₁]
      simpa only [w₁, Equiv.apply_symm_apply] using hi.symm
    dsimp only
    rw [hw₂]
    exact portSend_congr P.send (hφ.degree_eq w₁.val) (ih w₁.val)
      (hφ.port_val_eq w₁.val ⟨u, w₁.property.symm⟩).symm

/-- Output invariance of `PortProtocol.run` along a `PortCovering`. -/
theorem PortProtocol.run_eq_of_portCovering {V₁ V₂ I S M O : Type*}
    (P : PortProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ)
    {x₁ : V₁ → I} {x₂ : V₂ → I} (hx : ∀ u, x₁ u = x₂ (φ u)) (r : ℕ) (u : V₁) :
    P.run N₁ x₁ r u = P.run N₂ x₂ r (φ u) :=
  congrArg P.output (P.state_eq_of_portCovering hφ hx r u)

/-! ### Symmetry-breaking impossibility corollaries -/

/-- A Boolean node labeling `f : V → Bool` elects a unique leader when exactly one vertex outputs
`true`. -/
@[expose] def ElectsUniqueLeader {V : Type*} (f : V → Bool) : Prop :=
  ∃! u : V, f u = true

/-- On a finite vertex set, `ElectsUniqueLeader f` holds iff the filter of `true` vertices has
cardinality `1`. -/
theorem electsUniqueLeader_iff_card_eq_one {V : Type*} [Fintype V] (f : V → Bool) :
    ElectsUniqueLeader f ↔ (Finset.univ.filter fun u => f u = true).card = 1 := by
  rw [ElectsUniqueLeader, Finset.card_eq_one]
  constructor
  · rintro ⟨u, hu, huniq⟩
    refine ⟨u, Finset.ext fun v => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv => huniq v hv, fun hv => hv ▸ hu⟩
  · rintro ⟨u, hu⟩
    have hmem : ∀ v, f v = true ↔ v = u := fun v => by
      have hv := Finset.ext_iff.1 hu v
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hv
    exact ⟨u, (hmem u).2 rfl, fun v hv => (hmem v).1 hv⟩

/-- If `f : V₁ → Bool` factors through `φ : V₁ → V₂` and every image `φ u` has a second distinct
preimage, then `f` cannot elect a unique leader. -/
theorem not_electsUniqueLeader_of_factorsThrough {V₁ V₂ : Type*} {φ : V₁ → V₂} {f : V₁ → Bool}
    {g : V₂ → Bool} (hfg : ∀ u, f u = g (φ u))
    (hfiber : ∀ y : V₂, ∃ u₁ u₂ : V₁, u₁ ≠ u₂ ∧ φ u₁ = y ∧ φ u₂ = y) :
    ¬ ElectsUniqueLeader f := by
  rintro ⟨u, hu, huniq⟩
  obtain ⟨u₁, u₂, hne, h1, h2⟩ := hfiber (φ u)
  have hg : g (φ u) = true := (hfg u).symm.trans hu
  have hu₁ : u₁ = u := huniq u₁ ((hfg u₁).trans (h1.symm ▸ hg))
  have hu₂ : u₂ = u := huniq u₂ ((hfg u₂).trans (h2.symm ▸ hg))
  exact hne (hu₁.trans hu₂.symm)

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): if `(G₁, N₁)`
covers `(G₂, N₂)` via `φ` with at least two vertices in every fiber, no deterministic
`PortProtocol` with uniform initial input `x₀` elects a unique leader in any round `r`. -/
theorem PortProtocol.not_electsUniqueLeader_of_portCovering {V₁ V₂ I S M : Type*}
    (P : PortProtocol I S M Bool) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ)
    (hfiber : ∀ y : V₂, ∃ u₁ u₂ : V₁, u₁ ≠ u₂ ∧ φ u₁ = y ∧ φ u₂ = y)
    (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run N₁ (fun _ => x₀) r) :=
  not_electsUniqueLeader_of_factorsThrough
    (P.run_eq_of_portCovering hφ (x₂ := fun _ => x₀) (fun _ => rfl) r) hfiber

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): if `G₁` covers
`G₂` via `φ` with at least two vertices in every fiber, no deterministic `BroadcastProtocol` with
uniform initial input `x₀` elects a unique leader in any round `r`. -/
theorem BroadcastProtocol.not_electsUniqueLeader_of_graphCovering {V₁ V₂ I S M : Type*}
    (P : BroadcastProtocol I S M Bool) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {φ : V₁ → V₂} (hφ : GraphCovering G₁ G₂ φ)
    (hfiber : ∀ y : V₂, ∃ u₁ u₂ : V₁, u₁ ≠ u₂ ∧ φ u₁ = y ∧ φ u₂ = y)
    (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run G₁ (fun _ => x₀) r) :=
  not_electsUniqueLeader_of_factorsThrough
    (P.run_eq_of_graphCovering hφ (x₂ := fun _ => x₀) (fun _ => rfl) r) hfiber

/-- If a coloring `c₁ : V₁ → Fin q` of `G₁` factors as `c₂ ∘ φ` along a `GraphCovering` `φ` onto
`G₂`, and `c₁` is proper on `G₁`, then `G₂` is `q`-colorable. -/
theorem GraphCovering.colorable_of_isProperColoring {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ → V₂} (hφ : GraphCovering G₁ G₂ φ)
    {q : ℕ} {c₁ : V₁ → Fin q} {c₂ : V₂ → Fin q}
    (hc : ∀ u, c₁ u = c₂ (φ u)) (hprop : G₁.IsProperColoring c₁) :
    G₂.Colorable q := by
  refine ⟨SimpleGraph.Coloring.mk c₂ fun {y₁ y₂} hy => ?_⟩
  obtain ⟨u₁, rfl⟩ := hφ.surjective y₁
  obtain ⟨u₂, hu₂, rfl⟩ := hφ.surjOn_neighborSet u₁ hy
  rw [← hc u₁, ← hc u₂]
  exact (SimpleGraph.isProperColoring_iff G₁).1 hprop u₁ u₂ hu₂

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): if `(G₁, N₁)`
covers `(G₂, N₂)` and `¬ G₂.Colorable q`, then no deterministic `PortProtocol` with uniform initial
input `x₀` outputs a proper `Fin q`-coloring of `G₁` in any round `r`, even if `G₁` itself is
`q`-colorable. -/
theorem PortProtocol.not_isProperColoring_of_portCovering {V₁ V₂ I S M : Type*}
    {q : ℕ} (P : PortProtocol I S M (Fin q)) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ) (hnot : ¬ G₂.Colorable q)
    (x₀ : I) (r : ℕ) :
    ¬ G₁.IsProperColoring (P.run N₁ (fun _ => x₀) r) := fun hprop =>
  hnot (hφ.toGraphCovering.colorable_of_isProperColoring
    (P.run_eq_of_portCovering hφ (x₂ := fun _ => x₀) (fun _ => rfl) r) hprop)

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): if `G₁` covers
`G₂` and `¬ G₂.Colorable q`, then no deterministic `BroadcastProtocol` with uniform initial input
`x₀` outputs a proper `Fin q`-coloring of `G₁` in any round `r`. -/
theorem BroadcastProtocol.not_isProperColoring_of_graphCovering {V₁ V₂ I S M : Type*}
    {q : ℕ} (P : BroadcastProtocol I S M (Fin q)) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {φ : V₁ → V₂} (hφ : GraphCovering G₁ G₂ φ)
    (hnot : ¬ G₂.Colorable q) (x₀ : I) (r : ℕ) :
    ¬ G₁.IsProperColoring (P.run G₁ (fun _ => x₀) r) := fun hprop =>
  hnot (hφ.colorable_of_isProperColoring
    (P.run_eq_of_graphCovering hφ (x₂ := fun _ => x₀) (fun _ => rfl) r) hprop)

end Cslib.Distributed.LocalGraph
