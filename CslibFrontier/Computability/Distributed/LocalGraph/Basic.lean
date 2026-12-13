/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic.Covering
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic.Protocol
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Sum

/-!
# General-Graph Synchronous `LOCAL` Model and Covering-Map Impossibility

Re-exports synchronous `LOCAL` protocols (`Basic.Protocol`) and covering-map fiber invariance
(`Basic.Covering`), and constructs explicit 2-fold covering separations towards `#7505`: the
general bipartite double cover `G × K₂`, the `C₆ → C₃` cycle double cover, and the self-covering
port numbering `k33PortNumbering` on `K₃,₃` (after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], Chapters 3, 4, and 7).

## Main definitions

* `Cslib.Distributed.LocalGraph.BroadcastProtocol`, `PortNumbering`, `PortProtocol`: synchronous
  broadcast and port-numbered `LOCAL` protocols (from `Basic.Protocol`).
* `Cslib.Distributed.LocalGraph.GraphCovering`, `PortCovering`, `ElectsUniqueLeader`:
  neighborhood-bijective and port-preserving covering maps and unique-leader predicate (from
  `Basic.Covering`).
* `Cslib.Distributed.LocalGraph.bipartiteDoubleCover`: Kronecker double cover `G × K₂` on
  `Bool × V`, together with `PortNumbering.bipartiteDoubleCover`.
* `Cslib.Distributed.LocalGraph.cycleDoubleCoverMap`, `cycleGraphPortNumbering`: canonical 2-fold
  covering `C₆ → C₃` on `SimpleGraph.cycleGraph` and oriented cycle port numberings.
* `Cslib.Distributed.LocalGraph.k33PortNumbering`: symmetric port numbering on
  `completeBipartiteGraph (Fin 3) (Fin 3)`.

## Main results

* `Cslib.Distributed.LocalGraph.BroadcastProtocol.state_eq_of_graphCovering`,
  `PortProtocol.state_eq_of_portCovering`: fiber state invariance under coverings (from
  `Basic.Covering`).
* `Cslib.Distributed.LocalGraph.PortProtocol.not_electsUniqueLeader_of_portCovering`,
  `PortProtocol.not_isProperColoring_of_portCovering`: general impossibility of deterministic
  anonymous leader election and proper `q`-coloring over covers (from `Basic.Covering`).
* `Cslib.Distributed.LocalGraph.bipartiteDoubleCover_colorable_two`,
  `PortProtocol.not_electsUniqueLeader_bipartiteDoubleCover`,
  `PortProtocol.not_isProperColoring_bipartiteDoubleCover`: every bipartite double cover is
  2-colorable, yet under `N.bipartiteDoubleCover` admits neither anonymous leader election nor
  anonymous `q`-coloring when `¬ G.Colorable q`.
* `Cslib.Distributed.LocalGraph.cycleGraph_six_colorable_two`,
  `not_cycleGraph_three_colorable_two`,
  `BroadcastProtocol.not_electsUniqueLeader_cycleGraph_six`,
  `BroadcastProtocol.not_twoColoring_cycleGraph_six`,
  `PortProtocol.not_electsUniqueLeader_cycleGraphPortNumbering_six`,
  `PortProtocol.not_twoColoring_cycleGraphPortNumbering_six`: `C₆` is 2-colorable (`χ(C₆) = 2`),
  `C₃` is not (`χ(C₃) = 3`), and lifting `C₆ → C₃` rules out anonymous leader election and
  anonymous 2-coloring for all `BroadcastProtocol`s and for `PortProtocol`s under
  `cycleGraphPortNumbering 3`.
* `Cslib.Distributed.LocalGraph.PortProtocol.state_k33PortNumbering_eq`,
  `PortProtocol.not_electsUniqueLeader_k33PortNumbering`,
  `PortProtocol.not_isProperColoring_k33PortNumbering`: under `k33PortNumbering`, all six vertices
  of `K₃,₃` share identical states in every round, ruling out anonymous leader election and proper
  coloring.

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
* [J. Hirvonen and J. Suomela, *Distributed Algorithms 2020*][HirvonenSuomela2020], Chapters 3, 4,
  and 7
-/

public section

namespace Cslib.Distributed.LocalGraph

/-! ### Bipartite double cover `G × K₂` -/

/-- The bipartite (Kronecker) double cover of `G : SimpleGraph V` on `Bool × V`: `(b₁, u)` and
`(b₂, v)` are adjacent iff `b₁ ≠ b₂` and `G.Adj u v`. -/
@[expose] def bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj p q := p.1 ≠ q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency in `bipartiteDoubleCover G`. -/
instance instDecidableRelBipartiteDoubleCoverAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidableRel (bipartiteDoubleCover G).Adj :=
  fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ G.Adj p.2 q.2))

/-- Every bipartite double cover `bipartiteDoubleCover G` is 2-colorable, regardless of the
chromatic number of `G`. -/
theorem bipartiteDoubleCover_colorable_two {V : Type*} (G : SimpleGraph V) :
    (bipartiteDoubleCover G).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun p => if p.1 then (1 : Fin 2) else (0 : Fin 2)) fun {p q} hpq => by
    rcases p with ⟨b₁, _⟩
    rcases q with ⟨b₂, _⟩
    cases b₁ <;> cases b₂ <;> first | exact absurd rfl hpq.1 | simp⟩

/-- `Prod.snd : Bool × V → V` is a 2-fold `GraphCovering` from `bipartiteDoubleCover G` onto `G`. -/
theorem graphCovering_bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) :
    GraphCovering (bipartiteDoubleCover G) G Prod.snd where
  surjective v := ⟨(false, v), rfl⟩
  adj h := h.2
  injOn_neighborSet := by
    rintro ⟨b, u⟩ ⟨b₁, w₁⟩ hw₁ ⟨b₂, w₂⟩ hw₂ (heq : w₁ = w₂)
    subst heq
    have hb₁ : b₁ = !b := by cases b <;> cases b₁ <;> first | exact absurd rfl hw₁.1 | rfl
    have hb₂ : b₂ = !b := by cases b <;> cases b₂ <;> first | exact absurd rfl hw₂.1 | rfl
    rw [hb₁, hb₂]
  surjOn_neighborSet := by
    rintro ⟨b, u⟩ v hv
    exact ⟨(!b, v), ⟨Bool.not_ne_self b |>.symm, hv⟩, rfl⟩

/-- Lift any `PortNumbering G` to `bipartiteDoubleCover G` so that `Prod.snd` is a `PortCovering`.
-/
@[expose] def PortNumbering.bipartiteDoubleCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (N : PortNumbering G) :
    PortNumbering (LocalGraph.bipartiteDoubleCover G) where
  port := fun ⟨b, u⟩ =>
    let hdeg : (LocalGraph.bipartiteDoubleCover G).degree (b, u) = G.degree u :=
      (graphCovering_bipartiteDoubleCover G).degree_eq (b, u)
    { toFun := fun ⟨⟨_, v⟩, _, hadj⟩ =>
        ⟨(N.port u ⟨v, hadj⟩).val, hdeg.symm ▸ (N.port u ⟨v, hadj⟩).isLt⟩
      invFun := fun i =>
        let w := (N.port u).symm ⟨i.val, hdeg ▸ i.isLt⟩
        ⟨(!b, w.val), ⟨(Bool.not_ne_self b).symm, w.property⟩⟩
      left_inv := fun ⟨⟨b', w'⟩, hne, hadj⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          cases b <;> cases b' <;> first | exact absurd rfl hne | rfl
        · dsimp only
          exact congrArg Subtype.val ((N.port u).symm_apply_apply ⟨w', hadj⟩)
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        exact congrArg Fin.val ((N.port u).apply_symm_apply ⟨i.val, hdeg ▸ i.isLt⟩) }

/-- `Prod.snd` is a `PortCovering` from `N.bipartiteDoubleCover` onto `N`. -/
theorem portCovering_bipartiteDoubleCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (N : PortNumbering G) :
    PortCovering N.bipartiteDoubleCover N Prod.snd where
  surjective v := ⟨(false, v), rfl⟩
  adj h := h.2
  degree_eq p := (graphCovering_bipartiteDoubleCover G).degree_eq p
  port_val_eq := fun ⟨_, _⟩ ⟨⟨_, _⟩, _, _⟩ => rfl

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): no deterministic
anonymous `PortProtocol` elects a unique leader on `bipartiteDoubleCover G` under
`N.bipartiteDoubleCover` in any round `r`. -/
theorem PortProtocol.not_electsUniqueLeader_bipartiteDoubleCover {V I S M : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (N : PortNumbering G)
    (P : PortProtocol I S M Bool) (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run N.bipartiteDoubleCover (fun _ => x₀) r) :=
  P.not_electsUniqueLeader_of_portCovering (portCovering_bipartiteDoubleCover N)
    (fun v => ⟨(false, v), (true, v), fun h => Bool.false_ne_true (Prod.mk.inj h).1, rfl, rfl⟩)
    x₀ r

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): whenever
`¬ G.Colorable q`, no deterministic anonymous `PortProtocol` computes a proper `Fin q`-coloring of
`bipartiteDoubleCover G` under `N.bipartiteDoubleCover` in any round `r` (even for `q = 2`, where
`bipartiteDoubleCover G` is always 2-colorable). -/
theorem PortProtocol.not_isProperColoring_bipartiteDoubleCover {V I S M : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (N : PortNumbering G) {q : ℕ}
    (hq : ¬ G.Colorable q) (P : PortProtocol I S M (Fin q)) (x₀ : I) (r : ℕ) :
    ¬ (bipartiteDoubleCover G).IsProperColoring (P.run N.bipartiteDoubleCover (fun _ => x₀) r) :=
  P.not_isProperColoring_of_portCovering (portCovering_bipartiteDoubleCover N) hq x₀ r

/-! ### Explicit `C₆ → C₃` cycle double cover -/

/-- The 2-fold covering projection `i ↦ i mod 3` from `C₆` (`Fin 6`) onto `C₃` (`Fin 3`). -/
@[expose] def cycleDoubleCoverMap (i : Fin 6) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- `C₆` (`SimpleGraph.cycleGraph 6`) is 2-colorable (`χ(C₆) = 2`). -/
theorem cycleGraph_six_colorable_two : (SimpleGraph.cycleGraph 6).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun i : Fin 6 => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} huv => by
      revert u v huv
      decide⟩

/-- `C₃` (`SimpleGraph.cycleGraph 3`) is not 2-colorable (`χ(C₃) = 3`). -/
theorem not_cycleGraph_three_colorable_two : ¬ (SimpleGraph.cycleGraph 3).Colorable 2 := by
  rintro ⟨C⟩
  have h01 : C 0 ≠ C 1 := C.valid (by decide)
  have h12 : C 1 ≠ C 2 := C.valid (by decide)
  have h02 : C 0 ≠ C 2 := C.valid (by decide)
  have hc0 := (C 0).isLt
  have hc1 := (C 1).isLt
  have hc2 := (C 2).isLt
  omega

/-- `cycleDoubleCoverMap` is a 2-fold `GraphCovering` from `C₆` onto `C₃`. -/
theorem graphCovering_cycleGraph_six_three :
    GraphCovering (SimpleGraph.cycleGraph 6) (SimpleGraph.cycleGraph 3) cycleDoubleCoverMap where
  surjective y := ⟨⟨y.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
  adj := by
    intro u v huv
    revert u v huv
    decide
  injOn_neighborSet := by
    intro u w₁ hw₁ w₂ hw₂ heq
    revert u w₁ w₂ hw₁ hw₂ heq
    decide
  surjOn_neighborSet := by
    intro u v' hv'
    change ∃ w : Fin 6, (SimpleGraph.cycleGraph 6).Adj u w ∧ cycleDoubleCoverMap w = v'
    revert u v' hv'
    decide

/-- Oriented port numbering on `SimpleGraph.cycleGraph (m + 3)`: port `0` points to successor
`u + 1` and port `1` points to predecessor `u - 1`. -/
@[expose] def cycleGraphPortNumbering (m : ℕ) :
    PortNumbering (SimpleGraph.cycleGraph (m + 3)) where
  port u :=
    let hdeg : (SimpleGraph.cycleGraph (m + 3)).degree u = 2 :=
      SimpleGraph.cycleGraph_degree_three_le
    have hadj_add : u + 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet u :=
      SimpleGraph.cycleGraph_adj.2 (Or.inr (add_sub_cancel_left u 1))
    have hadj_sub : u - 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet u :=
      SimpleGraph.cycleGraph_adj.2 (Or.inl (sub_sub_cancel u 1))
    { toFun := fun w => if w.val = u + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      invFun := fun i => if i.val = 0 then ⟨u + 1, hadj_add⟩ else ⟨u - 1, hadj_sub⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        dsimp only
        have hmem : w ∈ ({u - 1, u + 1} : Set (Fin (m + 3))) :=
          SimpleGraph.cycleGraph_neighborSet ▸ hw
        have hne : u - 1 ≠ u + 1 := by
          simp only [ne_eq, sub_eq_iff_eq_add, add_assoc u, left_eq_add]
          exact ne_of_beq_false rfl
        rcases Set.mem_insert_iff.1 hmem with rfl | hadd
        · simp only [hne, Nat.one_ne_zero, ↓reduceIte]
        · rcases Set.mem_singleton_iff.1 hadd with rfl
          simp only [↓reduceIte]
      right_inv := fun i => by
        apply Fin.ext
        have hi : i.val < 2 := hdeg ▸ i.isLt
        have hne : u - 1 ≠ u + 1 := by
          simp only [ne_eq, sub_eq_iff_eq_add, add_assoc u, left_eq_add]
          exact ne_of_beq_false rfl
        dsimp only
        obtain h0 | h1 : i.val = 0 ∨ i.val = 1 := by omega
        · simp only [h0, ↓reduceIte]
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte, hne] }

/-- `cycleDoubleCoverMap` is a `PortCovering` from `(C₆, cycleGraphPortNumbering 3)` onto
`(C₃, cycleGraphPortNumbering 0)`. -/
theorem portCovering_cycleGraph_six_three :
    PortCovering (cycleGraphPortNumbering 3) (cycleGraphPortNumbering 0) cycleDoubleCoverMap where
  surjective := graphCovering_cycleGraph_six_three.surjective
  adj h := graphCovering_cycleGraph_six_three.adj h
  degree_eq _ := by
    rw [SimpleGraph.cycleGraph_degree_three_le, SimpleGraph.cycleGraph_degree_three_le]
  port_val_eq := by
    rintro u ⟨w, hw⟩
    dsimp only [cycleGraphPortNumbering]
    revert u w hw
    decide

private theorem cycleDoubleCoverMap_fiber (y : Fin 3) :
    ∃ u₁ u₂ : Fin 6, u₁ ≠ u₂ ∧ cycleDoubleCoverMap u₁ = y ∧ cycleDoubleCoverMap u₂ = y := by
  refine ⟨⟨y.val, by omega⟩, ⟨y.val + 3, by omega⟩, fun h => ?_,
    Fin.ext (Nat.mod_eq_of_lt y.isLt), Fin.ext ?_⟩
  · have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  · dsimp only [cycleDoubleCoverMap]
    omega

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): no deterministic
anonymous `BroadcastProtocol` elects a unique leader on `SimpleGraph.cycleGraph 6` in any round `r`.
-/
theorem BroadcastProtocol.not_electsUniqueLeader_cycleGraph_six {I S M : Type*}
    (P : BroadcastProtocol I S M Bool) (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run (SimpleGraph.cycleGraph 6) (fun _ => x₀) r) :=
  P.not_electsUniqueLeader_of_graphCovering graphCovering_cycleGraph_six_three
    cycleDoubleCoverMap_fiber x₀ r

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b]): although `C₆` is
2-colorable (`cycleGraph_six_colorable_two`), no deterministic anonymous `BroadcastProtocol`
outputs a proper 2-coloring of `SimpleGraph.cycleGraph 6` in any round `r`. -/
theorem BroadcastProtocol.not_twoColoring_cycleGraph_six {I S M : Type*}
    (P : BroadcastProtocol I S M (Fin 2)) (x₀ : I) (r : ℕ) :
    ¬ (SimpleGraph.cycleGraph 6).IsProperColoring
      (P.run (SimpleGraph.cycleGraph 6) (fun _ => x₀) r) :=
  P.not_isProperColoring_of_graphCovering graphCovering_cycleGraph_six_three
    not_cycleGraph_three_colorable_two x₀ r

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], §7.1–7.3): no deterministic `PortProtocol` with uniform
initial input `x₀` elects a unique leader on `SimpleGraph.cycleGraph 6` under
`cycleGraphPortNumbering 3` in any round `r`. -/
theorem PortProtocol.not_electsUniqueLeader_cycleGraphPortNumbering_six {I S M : Type*}
    (P : PortProtocol I S M Bool) (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run (cycleGraphPortNumbering 3) (fun _ => x₀) r) :=
  P.not_electsUniqueLeader_of_portCovering portCovering_cycleGraph_six_three
    cycleDoubleCoverMap_fiber x₀ r

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], §7.2–7.3): although `C₆` is 2-colorable
(`cycleGraph_six_colorable_two`), no deterministic `PortProtocol` with uniform initial input `x₀`
outputs a proper 2-coloring of `SimpleGraph.cycleGraph 6` under `cycleGraphPortNumbering 3` in any
round `r`, because `(C₆, cycleGraphPortNumbering 3)` double-covers `(C₃, cycleGraphPortNumbering 0)`
(`χ(C₃) = 3`). -/
theorem PortProtocol.not_twoColoring_cycleGraphPortNumbering_six {I S M : Type*}
    (P : PortProtocol I S M (Fin 2)) (x₀ : I) (r : ℕ) :
    ¬ (SimpleGraph.cycleGraph 6).IsProperColoring
      (P.run (cycleGraphPortNumbering 3) (fun _ => x₀) r) :=
  P.not_isProperColoring_of_portCovering portCovering_cycleGraph_six_three
    not_cycleGraph_three_colorable_two x₀ r

/-! ### Symmetric `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) client -/

/-- Decidability of adjacency in `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- Every vertex of `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) has degree `3`. -/
theorem degree_k33 (u : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree u = 3 := by
  revert u
  decide

/-- Symmetric port numbering on `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`): left vertex
`inl i` connects via port `k` to `inr (i + k)`, and right vertex `inr j` connects via port `k` to
`inl (j - k)`. -/
@[expose] def k33PortNumbering :
    PortNumbering (completeBipartiteGraph (Fin 3) (Fin 3)) where
  port u :=
    have hdeg := degree_k33 u
    have hlt3 : ∀ x : Fin 3, x.val < (completeBipartiteGraph (Fin 3) (Fin 3)).degree u :=
      fun x => hdeg.symm ▸ x.isLt
    { toFun := fun w =>
        match u, w with
        | Sum.inl i, ⟨Sum.inr j, _⟩ => ⟨(j - i).val, hlt3 (j - i)⟩
        | Sum.inr j, ⟨Sum.inl i, _⟩ => ⟨(j - i).val, hlt3 (j - i)⟩
        | Sum.inl _, ⟨Sum.inl _, hw⟩ => False.elim (by simp at hw)
        | Sum.inr _, ⟨Sum.inr _, hw⟩ => False.elim (by simp at hw)
      invFun := fun p =>
        let k : Fin 3 := ⟨p.val, Nat.lt_of_lt_of_eq p.isLt hdeg⟩
        match u with
        | Sum.inl i => ⟨Sum.inr (i + k), by simp⟩
        | Sum.inr j => ⟨Sum.inl (j - k), by simp⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        rcases u with i | j <;> rcases w with i' | j'
        · exact False.elim (by simp at hw)
        · dsimp only
          congr 1
          exact add_sub_cancel i j'
        · dsimp only
          congr 1
          exact sub_sub_self j i'
        · exact False.elim (by simp at hw)
      right_inv := fun p => by
        apply Fin.ext
        rcases u with i | j
        · dsimp only
          exact congrArg Fin.val (add_sub_cancel_left i ⟨p.val, Nat.lt_of_lt_of_eq p.isLt hdeg⟩)
        · dsimp only
          exact congrArg Fin.val (sub_sub_self j ⟨p.val, Nat.lt_of_lt_of_eq p.isLt hdeg⟩) }

/-- For every target vertex `v` of `K₃,₃`, there is a port-preserving self-covering of
`k33PortNumbering` taking `Sum.inl 0` to `v`. -/
private theorem exists_portCovering_k33 (v : Fin 3 ⊕ Fin 3) :
    ∃ φ : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3,
      PortCovering k33PortNumbering k33PortNumbering φ ∧ φ (Sum.inl 0) = v := by
  have hsub_fin3 : ∀ c x y : Fin 3, (c - x) - (c - y) = y - x := by decide
  let f : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
    | .inl c, .inl i => .inl (i + c)
    | .inl c, .inr j => .inr (j + c)
    | .inr c, .inl i => .inr (c - i)
    | .inr c, .inr j => .inl (c - j)
  refine ⟨f v, ⟨?_, ?_, fun _ => by rw [degree_k33, degree_k33], ?_⟩,
    by rcases v with c | c <;> simp [f]⟩
  · intro y
    rcases v with c | c <;> rcases y with i | j
    · exact ⟨.inl (i - c), by simp [f]⟩
    · exact ⟨.inr (j - c), by simp [f]⟩
    · exact ⟨.inr (c - i), by simp [f]⟩
    · exact ⟨.inl (c - j), by simp [f]⟩
  · intro x y hxy
    rcases v with c | c <;> rcases x with i | j <;> rcases y with i' | j' <;> simp_all [f]
  · rintro (i | j) ⟨(i' | j'), hw⟩
    · exact False.elim (by simp at hw)
    · rcases v with c | c <;> dsimp only [f, k33PortNumbering] <;> exact congrArg Fin.val
        (by first | exact add_sub_add_right_eq_sub j' i c | exact hsub_fin3 c i j')
    · rcases v with c | c <;> dsimp only [f, k33PortNumbering] <;> exact congrArg Fin.val
        (by first | exact add_sub_add_right_eq_sub j i' c | exact hsub_fin3 c i' j)
    · exact False.elim (by simp at hw)

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], §7.1–7.2): under `k33PortNumbering` and uniform initial
input `x₀`, all six vertices of `K₃,₃` share the exact same local state in every round `r : ℕ`. -/
theorem PortProtocol.state_k33PortNumbering_eq {I S M O : Type*} (P : PortProtocol I S M O) (x₀ : I)
    (r : ℕ) (u v : Fin 3 ⊕ Fin 3) :
    P.state k33PortNumbering (fun _ => x₀) r u =
      P.state k33PortNumbering (fun _ => x₀) r v := by
  suffices h0 : ∀ w, P.state k33PortNumbering (fun _ => x₀) r (Sum.inl 0) =
      P.state k33PortNumbering (fun _ => x₀) r w from (h0 u).symm.trans (h0 v)
  intro w
  obtain ⟨φ, hφ, hφ0⟩ := exists_portCovering_k33 w
  rw [← hφ0]
  exact P.state_eq_of_portCovering hφ (x₂ := fun _ => x₀) (fun _ => rfl) r (Sum.inl 0)

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], §7.1–7.2): no deterministic anonymous `PortProtocol`
elects a unique leader on `K₃,₃` under `k33PortNumbering` in any round `r`. -/
theorem PortProtocol.not_electsUniqueLeader_k33PortNumbering {I S M : Type*}
    (P : PortProtocol I S M Bool) (x₀ : I) (r : ℕ) :
    ¬ ElectsUniqueLeader (P.run k33PortNumbering (fun _ => x₀) r) := by
  rintro ⟨u, hu, huniq⟩
  have hstate := P.state_k33PortNumbering_eq x₀ r (Sum.inl 0) (Sum.inr 0)
  have hrun : P.run k33PortNumbering (fun _ => x₀) r (Sum.inl 0) =
      P.run k33PortNumbering (fun _ => x₀) r (Sum.inr 0) :=
    congrArg P.output hstate
  have h0u := P.state_k33PortNumbering_eq x₀ r (Sum.inl 0) u
  have hl0 : P.run k33PortNumbering (fun _ => x₀) r (Sum.inl 0) = true :=
    (congrArg P.output h0u).trans hu
  have hl1 : P.run k33PortNumbering (fun _ => x₀) r (Sum.inr 0) = true := hrun.symm.trans hl0
  exact Sum.inl_ne_inr ((huniq (Sum.inl 0) hl0).trans (huniq (Sum.inr 0) hl1).symm)

/-- Step towards `#7505` (not the cited endpoint, after [Angluin][Angluin1980b] and
[Hirvonen and Suomela][HirvonenSuomela2020], §7.1–7.2): although `K₃,₃` is bipartite
(2-colorable), no deterministic anonymous `PortProtocol` computes a proper `Fin q`-coloring of
`K₃,₃` under `k33PortNumbering` for any `q : ℕ` in any round `r`. -/
theorem PortProtocol.not_isProperColoring_k33PortNumbering {I S M : Type*} {q : ℕ}
    (P : PortProtocol I S M (Fin q)) (x₀ : I) (r : ℕ) :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsProperColoring
      (P.run k33PortNumbering (fun _ => x₀) r) := by
  intro hprop
  have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
  exact (SimpleGraph.isProperColoring_iff _).1 hprop (Sum.inl 0) (Sum.inr 0) hadj
    (congrArg P.output (P.state_k33PortNumbering_eq x₀ r (Sum.inl 0) (Sum.inr 0)))

end Cslib.Distributed.LocalGraph
