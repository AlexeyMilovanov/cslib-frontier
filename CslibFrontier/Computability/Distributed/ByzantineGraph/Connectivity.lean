/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ByzantineGraph.PurifiedOM
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-!
# Vertex-separator impossibility and synchronous Boolean consensus on graphs

For deterministic synchronous protocols on an undirected communication graph `G : SimpleGraph P`
with a uniform fixed decision round `R`, this module proves the `2t` vertex-separator lower bound
of [Fischer, Lynch and Merritt][FischerLynchMerritt1985] (Theorem 1, §3.2, pp. 62–63) for Boolean
consensus (`GraphProtocol.not_solvesByzantineAgreement_of_isVertexSeparator`), and establishes the
synchronous Boolean consensus adaptation of the `|P| > 3t` and `(2t + 1)`-vertex-connectivity
characterization (`exists_solvesByzantineAgreement_of_le_iff`,
`exists_solvesByzantineAgreement_iff`):

* `|P| ≤ 1` is solved without communication by `GraphProtocol.ownInput`.
* When `3t < |P|` and `G` is `(2t + 1)`-vertex-connected, `purifiedOM` adapts disjoint-path
  purification (after [Dolev][Dolev1982], §2 Theorem 1, p. 19) to relay simulated trees of
  `Cslib.Distributed.Byzantine.om` ([Lamport, Shostak and Pease][LamportShostakPease1982]) across
  paths supplied by Menger's theorem (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`;
  [Diestel2025],
  Theorem 3.3.6 (i); [Menger1927]).
* When `2 ≤ |P| ≤ 3t` or `G` is not `(2t + 1)`-vertex-connected, impossibility follows from the
  node and separator covering bounds ([Fischer, Lynch and Merritt][FischerLynchMerritt1985],
  Theorem 1, §3.1–3.2, pp. 61–63; [Pease, Shostak and Lamport][PeaseShostakLamport1980]).

**Distinction from Dolev's broadcast problem.** [Dolev][Dolev1982] (§1 `Agreement B`, pp. 15–16,
and §5 Corollary 10, p. 29) characterizes *designated-sender Byzantine broadcast*, in which a
single transmitter sends a value to all receivers and validity requires agreeing on that
transmitter's value whenever it is reliable (together with *Crusader Agreement*, `Agreement A`,
§4 Theorem 7, p. 26). By contrast, `GraphProtocol.SolvesByzantineAgreement` gives every process a
Boolean input and requires validity only when all correct processes share the same input (the
Boolean consensus formulation of [Fischer, Lynch and Merritt][FischerLynchMerritt1985], §3, p. 61).
Dolev's designated-sender broadcast and Crusader agreement models are not formalized here.

## Impossibility on graphs of connectivity at most `2t`

Suppose a vertex set `C` with `|C| ≤ 2t` separates `u` from `v` in `G`
(`G.IsVertexSeparator u v C`). Split `C` into two subsets `C₁, C₂` of size at most `t` each, let
`A` be the vertices reachable from `u` avoiding `C`, and let `B = (A ∪ C)ᶜ` (which contains `v`
and has no `G`-edges to `A`). Take the two-sheeted covering network `P × Bool`, where `(p, b)` runs
process `p` on input `b` and only edges between `B` and `C₂` cross between sheets:

1. With `C₂` faulty and all honest inputs `false` (sheet `false`), validity forces `(u, false)` to
   decide `false`.
2. With `C₂` faulty and all honest inputs `true` (sheet `true`), validity forces `(v, true)` to
   decide `true`.
3. With `C₁` faulty, placing `A ∪ C₂` in sheet `false` and `B` in sheet `true` respects every
   `G`-edge between correct processes: no edge joins `A` to `B`, while edges between `B` and `C₂`
   are the cross-wired edges of the cover. Both `u` and `v` are correct, contradicting agreement.

Combining this separator bound with the complete-graph node bound (`2 ≤ |P| ≤ 3t`, transferred via
`GraphProtocol.not_solvesByzantineAgreement`) excludes every graph on `|P| ≥ 2` processes that is
not `(2t + 1)`-vertex-connected
(`GraphProtocol.not_solvesByzantineAgreement_of_not_isVertexConnected`), including disconnected
graphs at `t = 0` and complete graphs of order `2 ≤ |P| ≤ 2t + 1`.

## Sufficiency via internally vertex-disjoint path purification

Given a routing table `routes : DisjointPaths G (2 * t + 1)` of `2t + 1` simple paths with pairwise
disjoint internal vertices between every pair of distinct processes, `purifiedOM t routes`
simulates `t + 1` virtual rounds of `Cslib.Distributed.Byzantine.om` in epochs of
`epochLen P = max 1 (|P| - 1)` physical rounds. Within each epoch, processes forward their simulated
`OM(t)` trees along simple walks of length at most `epochLen P`; at the end of the epoch, each
recipient purifies incoming trees from every sender `u` by pointwise strict majority across its
`2t + 1` internally disjoint paths from `u`. Whenever both endpoints are correct, at most
`|F| ≤ t` paths meet `F` internally, so at least `t + 1` paths deliver `u`'s true tree entry. The
resulting frozen tree is faithful in the sense of `Byzantine.omResolve_eq_of_notMem` and
`Byzantine.omResolve_eq_omResolve`, solving Byzantine agreement whenever `3t < |P|`. As in
`Byzantine.om`, processes transmit full simulated trees each round (`Msg` is unbounded, as the
model allows). Menger's global vertex-connectivity theorem
(`isVertexConnected_iff_forall_exists_injective_internallyDisjoint`) supplies
`DisjointPaths G (2 * t + 1)` from `IsVertexConnected G (2 * t + 1)`, completing the exact
equivalence `exists_solvesByzantineAgreement_iff`.

## Main definitions (re-exported from `ByzantineGraph.PurifiedOM`)

* `Cslib.Distributed.ByzantineGraph.DisjointPaths`: routing system of `k` simple paths with
  pairwise disjoint internal vertices between every pair of distinct processes in `G` (distinct
  paths on non-adjacent pairs; adjacent pairs may repeat the direct edge `[u, v]`).
* `Cslib.Distributed.ByzantineGraph.epochLen`: physical round length `max 1 (|P| - 1)` of one
  multi-hop relay epoch.
* `Cslib.Distributed.ByzantineGraph.PurifiedOMState`: process state in `purifiedOM` (`omTree` and
  walk-forwarding buffer `buf`).
* `Cslib.Distributed.ByzantineGraph.purifiedOM`: synchronous `OM(t)` over `2t + 1` internally
  vertex-disjoint paths.

## Main results

* `GraphProtocol.not_solvesByzantineAgreement_of_isVertexSeparator`: no protocol solves Byzantine
  agreement against `t` faults when two vertices are separated by at most `2t` vertices.
* `GraphProtocol.not_solvesByzantineAgreement_of_vertexCut`: explicit partition form of the `2t`
  vertex-cut impossibility bound.
* `GraphProtocol.not_solvesByzantineAgreement_of_not_isVertexConnected`: no protocol on `|P| ≥ 2`
  processes solves Byzantine agreement against `t` faults unless `G` is `(2t + 1)`-vertex-connected.
* `Cslib.Distributed.ByzantineGraph.solvesByzantineAgreement_purifiedOM`: `purifiedOM t routes`
  solves Byzantine agreement against `t` faults among `|P| > 3t` processes in any
  `R ≥ (t + 1) * epochLen P` rounds.
* `Cslib.Distributed.ByzantineGraph.isVertexConnected_iff_card_gt_and_nonempty_disjointPaths`:
  Menger bridge between `IsVertexConnected G k` and `DisjointPaths G k`.
* `Cslib.Distributed.ByzantineGraph.exists_solvesByzantineAgreement_of_le_iff`,
  `Cslib.Distributed.ByzantineGraph.exists_solvesByzantineAgreement_iff`: Byzantine agreement
  against `t` faults on `G` is solvable iff `|P| ≤ 1` or `3t < |P|` and
  `IsVertexConnected G (2 * t + 1)`.

## References

* [R. Diestel, *Graph Theory*][Diestel2025], §1.4 and §3.3 (Theorem 3.3.6 (i))
* [D. Dolev, *The Byzantine generals strike again*][Dolev1982], §1 (pp. 15–16) and §2 (Theorem 1,
  p. 19)
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985], §2–3 (Theorem 1, pp. 60–63)
* [L. Lamport, R. Shostak, M. Pease, *The Byzantine generals problem*][LamportShostakPease1982]
* [K. Menger, *Zur allgemeinen Kurventheorie*][Menger1927]
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]
-/

public section

namespace Cslib.Distributed.ByzantineGraph

open Cslib.BitString
open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

/-! ### Connectivity impossibility via two-sheeted cross-wired coverings -/

namespace GraphProtocol

variable {P S M : Type*} [DecidableEq P] {G : SimpleGraph P} (π : GraphProtocol G S M)

private theorem not_solvesByzantineAgreement_of_bipartition_cut {t R : ℕ}
    {C₁ C₂ : Finset P} (hC₁ : C₁.card ≤ t) (hC₂ : C₂.card ≤ t) (inB : P → Bool)
    {u v : P} (huC₁ : u ∉ C₁) (huC₂ : u ∉ C₂) (huB : inB u = false)
    (hvC₁ : v ∉ C₁) (hvC₂ : v ∉ C₂) (hvB : inB v = true)
    (hBC₂ : ∀ x ∈ C₂, inB x = false)
    (hcut : ∀ x y, G.Adj x y → inB x = true → inB y = false → y ∈ C₁ ∨ y ∈ C₂) :
    ¬ π.SolvesByzantineAgreement t R := by
  intro h
  -- Two-sheeted covering network `P × Bool`: only edges between `B` (`inB = true`) and `C₂` cross
  -- sheets.
  let cross : P → P → Bool :=
    fun i j => (inB i && decide (j ∈ C₂)) || (decide (i ∈ C₂) && inB j)
  let nbr : P × Bool → P → P × Bool := fun p j => (j, p.2 ^^ cross p.1 j)
  let cover := π.coverState Prod.fst Prod.snd nbr
  let adv : (P → Bool) → ℕ → ∀ j i : P, G.Adj j i → M :=
    fun σ r j i hji => π.send r j (cover r (nbr (i, σ i) j)) i hji
  have key (F : Finset P) (σ : P → Bool)
      (hσ : ∀ i ∉ F, ∀ j ∉ F, G.Adj j i → (σ i ^^ cross i j) = σ j) (i : P) (hi : i ∉ F) :
      π.decision F (adv σ) σ R i = π.output i (cover R (i, σ i)) :=
    congrArg (π.output i) (π.state_eq_coverState Prod.fst Prod.snd nbr F (adv σ) σ
      (fun i => (i, σ i)) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi j hj hji => Prod.ext rfl (hσ i hi j hj hji)) (fun _ _ _ _ _ _ => rfl) R i hi)
  have hcross_not_C₂ (i : P) (hi : i ∉ C₂) (j : P) (hj : j ∉ C₂) : cross i j = false := by
    simp [cross, hi, hj]
  -- Run 1 (`F = C₂`, all inputs `false`): `(u, false)` decides `false`.
  have h₀ := h.validity C₂ hC₂ (adv fun _ => false) (fun _ => false) false (fun _ _ => rfl) u huC₂
  rw [key C₂ _ (fun i hi j hj _ => by rw [hcross_not_C₂ i hi j hj]; rfl) u huC₂] at h₀
  -- Run 2 (`F = C₂`, all inputs `true`): `(v, true)` decides `true`.
  have h₁ := h.validity C₂ hC₂ (adv fun _ => true) (fun _ => true) true (fun _ _ => rfl) v hvC₂
  rw [key C₂ _ (fun i hi j hj _ => by rw [hcross_not_C₂ i hi j hj]; rfl) v hvC₂] at h₁
  -- Run 3 (`F = C₁`, sheet `inB`): `u` (in sheet `false`) and `v` (in sheet `true`) are both
  -- correct and every edge between correct processes matches the cover's wiring.
  have hcompat : ∀ i ∉ C₁, ∀ j ∉ C₁, G.Adj j i → (inB i ^^ cross i j) = inB j := by
    intro i hi j hj hji
    cases hbi : inB i <;> cases hbj : inB j
    · simp [cross, hbi, hbj]
    · simp [cross, hbi, hbj, (hcut j i hji hbj hbi).resolve_left hi]
    · simp [cross, hbi, hbj, (hcut i j hji.symm hbi hbj).resolve_left hj]
    · rw [hcross_not_C₂ i (fun h => Bool.noConfusion (hbi.symm.trans (hBC₂ i h))) j
        (fun h => Bool.noConfusion (hbj.symm.trans (hBC₂ j h)))]
      rfl
  have h₂ := h.agreement C₁ hC₁ (adv inB) inB u huC₁ v hvC₁
  rw [key C₁ inB hcompat u huC₁, key C₁ inB hcompat v hvC₁, huB, hvB, h₀, h₁] at h₂
  exact Bool.false_ne_true h₂

private theorem exists_split_card_le {C : Finset P} {t : ℕ} (hcard : C.card ≤ 2 * t) :
    ∃ C₁ C₂ : Finset P, C₁ ⊆ C ∧ C₂ ⊆ C ∧ C ⊆ C₁ ∪ C₂ ∧ C₁.card ≤ t ∧ C₂.card ≤ t := by
  by_cases ht : C.card ≤ t
  · exact ⟨C, ∅, Finset.Subset.refl C, Finset.empty_subset _, Finset.subset_union_left, ht,
      Nat.zero_le t⟩
  · obtain ⟨C₁, hC₁sub, hC₁card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_le ht)
    have hcard_sdiff := Finset.card_sdiff_of_subset hC₁sub
    exact ⟨C₁, C \ C₁, hC₁sub, Finset.sdiff_subset,
      (Finset.union_sdiff_of_subset hC₁sub).superset, hC₁card.le, by omega⟩

/-- **Vertex-separator impossibility bound for synchronous Boolean consensus**
([Fischer, Lynch and Merritt][FischerLynchMerritt1985], Theorem 1, §3, p. 61; connectivity proof in
§3.2, pp. 62–63): in the deterministic synchronous fixed-decision-round model on an undirected
graph `G`, if `C` separates `u` from `v` in `G` and `|C| ≤ 2t`, then no protocol on `G` solves
Boolean Byzantine agreement against at most `t` static faults in any fixed round count `R`. -/
theorem not_solvesByzantineAgreement_of_isVertexSeparator {t R : ℕ} {u v : P} {C : Finset P}
    (hsep : G.IsVertexSeparator u v C) (hcard : C.card ≤ 2 * t) :
    ¬ π.SolvesByzantineAgreement t R := by
  classical
  obtain ⟨C₁, C₂, hC₁sub, hC₂sub, hCcov, hC₁, hC₂⟩ := exists_split_card_le hcard
  obtain ⟨huC, hvC, hsep'⟩ := SimpleGraph.isVertexSeparator_iff_isSeparator.mp hsep
  let reachU : Set P := G.reachAvoiding {u} ↑C
  let inB : P → Bool := fun x => decide (x ∉ reachU ∧ x ∉ C)
  have huR : u ∈ reachU := SimpleGraph.mem_reachAvoiding_of_mem rfl huC
  have hvR : v ∉ reachU :=
    (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.mp hsep') v rfl
  refine π.not_solvesByzantineAgreement_of_bipartition_cut hC₁ hC₂ inB
    (fun h => huC (hC₁sub h)) (fun h => huC (hC₂sub h)) (by simp [inB, huR])
    (fun h => hvC (hC₁sub h)) (fun h => hvC (hC₂sub h)) (by simp [inB, hvR, hvC])
    (fun x hx => by simp [inB, hC₂sub hx]) fun x y hxy hx hy => ?_
  simp only [inB, decide_eq_true_eq, decide_eq_false_iff_not, not_and_or, not_not] at hx hy
  rcases hy with hyR | hyC
  · exact False.elim (hx.1 (SimpleGraph.mem_reachAvoiding_of_adj hyR hxy.symm hx.2))
  · exact Finset.mem_union.mp (hCcov hyC)

/-- Explicit `(A, B, C)` vertex-partition specialization of
`not_solvesByzantineAgreement_of_isVertexSeparator` (matching the disconnection of `G` into
nonempty `A` and `B` by a set `C` of at most `2t` vertices in
[Fischer, Lynch and Merritt][FischerLynchMerritt1985], §3.2, p. 63): if `P` partitions into
nonempty sets `A` and `B` and a separator `C` (possibly `C = ∅`, including at `t = 0` when `G` is
disconnected) with `|C| ≤ 2t` and no edge of `G` connecting `A` and `B`, then no protocol on `G`
solves synchronous fixed-round Boolean Byzantine agreement against `t` faults. -/
theorem not_solvesByzantineAgreement_of_vertexCut [Fintype P] {t R : ℕ} {A B C : Finset P}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (huniv : A ∪ B ∪ C = Finset.univ)
    (hab : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hcard : C.card ≤ 2 * t) :
    ¬ π.SolvesByzantineAgreement t R := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  refine π.not_solvesByzantineAgreement_of_isVertexSeparator
    (SimpleGraph.isVertexSeparator_of_forall_adj hu (Finset.disjoint_right.mp hAB hv)
      (Finset.disjoint_left.mp hAC hu) (Finset.disjoint_left.mp hBC hv) fun x hx y hxy hyA => ?_)
    hcard
  have hy : y ∈ A ∪ B ∪ C := huniv.symm ▸ Finset.mem_univ y
  simp only [Finset.mem_union] at hy
  exact hy.resolve_left fun h => h.elim hyA fun hyB => hab x hx y hyB hxy

/-- Global `(2t + 1)`-vertex-connectivity necessity for synchronous fixed-round Boolean consensus
on `|P| ≥ 2` processes, combining the separator lower bound
`not_solvesByzantineAgreement_of_isVertexSeparator`
([Fischer, Lynch and Merritt][FischerLynchMerritt1985], Theorem 1, §3.2, pp. 62–63) when `G` admits
a separator of size at most `2t` with the node bound `not_solvesByzantineAgreement` (§3.1,
pp. 61–62) when `2 ≤ |P| ≤ 2t + 1`. -/
theorem not_solvesByzantineAgreement_of_not_isVertexConnected [Fintype P] {t R : ℕ}
    (h2 : 2 ≤ Fintype.card P) (hconn : ¬ IsVertexConnected G (2 * t + 1)) :
    ¬ π.SolvesByzantineAgreement t R := by
  rw [SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator,
    ENat.card_eq_coe_fintype_card] at hconn
  by_cases hgt : 2 * t + 1 < Fintype.card P
  · push Not at hconn
    obtain ⟨u, v, -, C, hsep, hlt⟩ := hconn (by exact_mod_cast hgt)
    exact π.not_solvesByzantineAgreement_of_isVertexSeparator hsep (by omega)
  · exact π.not_solvesByzantineAgreement h2 (by omega)

end GraphProtocol

/-! ### Menger bridge and synchronous Boolean consensus characterization -/

/-- Bridge between `Cslib.ForMathlib.SimpleGraph.IsVertexConnected k` and `DisjointPaths G k` via
Menger's global
vertex-connectivity theorem (`isVertexConnected_iff_forall_exists_injective_internallyDisjoint`;
[Diestel2025], Theorem 3.3.6 (i); [Menger1927]): a finite simple graph `G` is `k`-vertex-connected
if and only if `k < |P|` and `DisjointPaths G k` is nonempty. -/
theorem isVertexConnected_iff_card_gt_and_nonempty_disjointPaths {P : Type*} [Fintype P]
    (G : SimpleGraph P) (k : ℕ) :
    IsVertexConnected G k ↔ k < Fintype.card P ∧ Nonempty (DisjointPaths G k) := by
  constructor
  · intro hconn
    obtain ⟨hcard, hpaths⟩ :=
      Cslib.Algorithms.Lean.MaxFlow.isVertexConnected_iff_forall_exists_injective_internallyDisjoint
        G k |>.mp hconn
    rw [ENat.card_eq_coe_fintype_card] at hcard
    choose W _ hW hdisj using fun (u v : P) (huv : u ≠ v) => hpaths huv
    exact ⟨by exact_mod_cast hcard, ⟨⟨W, hW, hdisj⟩⟩⟩
  · rintro ⟨hcard, ⟨routes⟩⟩
    refine SimpleGraph.isVertexConnected_of_forall_exists_internallyDisjoint ?_ fun u v huv =>
      ⟨routes.path u v huv, routes.isPath u v huv, routes.internallyDisjoint u v huv⟩
    simpa [ENat.card_eq_coe_fintype_card] using hcard

private theorem card_le_one_or_of_solvesByzantineAgreement {P S M : Type*} [Fintype P]
    [DecidableEq P] {G : SimpleGraph P} {t R : ℕ} {π : GraphProtocol G S M}
    (h : π.SolvesByzantineAgreement t R) :
    Fintype.card P ≤ 1 ∨ (3 * t < Fintype.card P ∧ IsVertexConnected G (2 * t + 1)) :=
  or_iff_not_imp_left.mpr fun _ =>
    ⟨by_contra fun _ => π.not_solvesByzantineAgreement (by omega) (by omega) h,
      by_contra fun hconn =>
        π.not_solvesByzantineAgreement_of_not_isVertexConnected (by omega) hconn h⟩

private def uliftProtocol.{u, s₀, m₀, v, w} {P : Type u} {G : SimpleGraph P}
    {S : Type s₀} {M : Type m₀} (π : GraphProtocol G S M) :
    GraphProtocol G (ULift.{v} S) (ULift.{w} M) where
  init i b := .up (π.init i b)
  send r i s j hij := .up (π.send r i s.down j hij)
  update r i s m := .up (π.update r i s.down fun j hji => (m j hji).down)
  output i s := π.output i s.down

private theorem uliftProtocol_state.{u, s₀, m₀, v, w} {P : Type u} [DecidableEq P]
    {G : SimpleGraph P} {S : Type s₀} {M : Type m₀} (π : GraphProtocol G S M)
    (F : Finset P) (adv : ℕ → ∀ j i : P, G.Adj j i → ULift.{w} M) (x : P → Bool) :
    ∀ r i, ((uliftProtocol.{u, s₀, m₀, v, w} π).state F adv x r i).down =
      π.state F (fun r j i hji => (adv r j i hji).down) x r i
  | 0, _ => rfl
  | r + 1, i => by
    dsimp only [GraphProtocol.state]
    change π.update r i ((uliftProtocol π).state F adv x r i).down _ =
      π.update r i (π.state F _ x r i) _
    congr 1
    · exact uliftProtocol_state π F adv x r i
    · funext j hji
      by_cases hj : j ∈ F <;> simp only [hj, ↓reduceIte]
      exact congrArg (fun s => π.send r j s i hji) (uliftProtocol_state π F adv x r j)

private theorem solvesByzantineAgreement_ulift.{u, s₀, m₀, v, w} {P : Type u} [DecidableEq P]
    {G : SimpleGraph P} {S : Type s₀} {M : Type m₀} {π : GraphProtocol G S M} {t R : ℕ}
    (h : π.SolvesByzantineAgreement t R) :
    (uliftProtocol.{u, s₀, m₀, v, w} π).SolvesByzantineAgreement t R where
  agreement F hF adv x i hi j hj := by
    change π.output i ((uliftProtocol π).state F adv x R i).down =
      π.output j ((uliftProtocol π).state F adv x R j).down
    rw [uliftProtocol_state, uliftProtocol_state]
    exact h.agreement F hF _ x i hi j hj
  validity F hF adv x b hb i hi := by
    change π.output i ((uliftProtocol π).state F adv x R i).down = b
    rw [uliftProtocol_state]
    exact h.validity F hF _ x b hb i hi

/-- **Synchronous Boolean consensus characterization at fixed round bound** (Boolean consensus
adaptation on `SimpleGraph P`, rather than Dolev's designated-sender broadcast characterization in
[Dolev][Dolev1982], §1 pp. 15–16 and §5 Corollary 10, p. 29). For any `R ≥ (t + 1) * epochLen P`,
some protocol on `G` solves synchronous Boolean Byzantine agreement against `t` faults in `R`
rounds if and only if `|P| ≤ 1` or both `3t < |P|` and `G` is `(2t + 1)`-vertex-connected:
`GraphProtocol.ownInput` handles `|P| ≤ 1`; `purifiedOM` handles `3t < |P|` on `(2t + 1)`-connected
graphs (adapting path purification after [Dolev][Dolev1982], §2 Theorem 1, p. 19, with
`Byzantine.om` of [LamportShostakPease1982] and Menger's theorem [Diestel2025]); and the node and
separator bounds exclude `2 ≤ |P| ≤ 3t` and graphs of connectivity at most `2t`
([FischerLynchMerritt1985], Theorem 1, §3.1–3.2, pp. 61–63; [PeaseShostakLamport1980]). Whether
fewer than `(t + 1) * epochLen P` rounds suffice on a specific graph is not addressed here. -/
theorem exists_solvesByzantineAgreement_of_le_iff.{u} {P : Type u} [Fintype P] [DecidableEq P]
    (G : SimpleGraph P) (t : ℕ) {R : ℕ} (hR : (t + 1) * epochLen P ≤ R) :
    (∃ (S M : Type u) (π : GraphProtocol G S M), π.SolvesByzantineAgreement t R) ↔
      Fintype.card P ≤ 1 ∨ (3 * t < Fintype.card P ∧ IsVertexConnected G (2 * t + 1)) := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact card_le_one_or_of_solvesByzantineAgreement h
  · rintro (h1 | ⟨hn, hconn⟩)
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact ⟨ULift.{u} Bool, ULift.{u} Unit, uliftProtocol (GraphProtocol.ownInput G),
        solvesByzantineAgreement_ulift (GraphProtocol.solvesByzantineAgreement_ownInput G t R)⟩
    · classical
      obtain ⟨-, ⟨routes⟩⟩ :=
        (isVertexConnected_iff_card_gt_and_nonempty_disjointPaths G (2 * t + 1)).mp hconn
      exact ⟨PurifiedOMState P, List P → List P → Bool, purifiedOM t routes,
        solvesByzantineAgreement_purifiedOM t routes hn hR⟩

/-- **Synchronous Boolean consensus characterization on finite simple graphs** (Boolean consensus
adaptation on `SimpleGraph P`, rather than Dolev's designated-sender broadcast characterization in
[Dolev][Dolev1982], §1 pp. 15–16 and §5 Corollary 10, p. 29). Some protocol on `G` solves
synchronous Boolean Byzantine agreement against `t` faults in some fixed round count `R` if and
only if `|P| ≤ 1` or both `3t < |P|` and `G` is `(2t + 1)`-vertex-connected:
`GraphProtocol.ownInput` handles `|P| ≤ 1`; `purifiedOM` handles `3t < |P|` on `(2t + 1)`-connected
graphs (after [Dolev][Dolev1982], §2 Theorem 1, p. 19; [LamportShostakPease1982]; [Diestel2025]);
and the node and separator bounds exclude `2 ≤ |P| ≤ 3t` and graphs of connectivity at most `2t`
([FischerLynchMerritt1985], Theorem 1, §3.1–3.2, pp. 61–63; [PeaseShostakLamport1980]). -/
theorem exists_solvesByzantineAgreement_iff.{u} {P : Type u} [Fintype P] [DecidableEq P]
    (G : SimpleGraph P) (t : ℕ) :
    (∃ (S M : Type u) (R : ℕ) (π : GraphProtocol G S M), π.SolvesByzantineAgreement t R) ↔
      Fintype.card P ≤ 1 ∨ (3 * t < Fintype.card P ∧ IsVertexConnected G (2 * t + 1)) :=
  ⟨fun ⟨_, _, _, _, h⟩ => card_le_one_or_of_solvesByzantineAgreement h, fun h =>
    let ⟨S, M, π, hsol⟩ := (exists_solvesByzantineAgreement_of_le_iff G t le_rfl).mpr h
    ⟨S, M, (t + 1) * epochLen P, π, hsol⟩⟩

end Cslib.Distributed.ByzantineGraph
