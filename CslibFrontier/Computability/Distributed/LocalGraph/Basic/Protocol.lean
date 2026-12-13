/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Synchronous `LOCAL` Protocols on Simple Graphs

Deterministic synchronous message-passing protocols on general locally finite simple graphs
`G : SimpleGraph V` in both the broadcast/multiset `LOCAL` variant (`BroadcastProtocol`) and the
port-numbered `LOCAL` (`PN` + local inputs) variant (`PortNumbering`, `PortProtocol`), after
[Angluin][Angluin1980b] and [Hirvonen and Suomela][HirvonenSuomela2020], Chapters 3 and 4.

Every `BroadcastProtocol` embeds into `PortProtocol` with identical round-by-round states
(`BroadcastProtocol.toPortProtocol_state`).

## Main definitions

* `Cslib.Distributed.LocalGraph.BroadcastProtocol`: synchronous broadcast/multiset message-passing
  `LOCAL` protocol on `SimpleGraph V`, with `fullInfo`, `state`, `run`, `mapOutput`, `comapInput`,
  and `seq`.
* `Cslib.Distributed.LocalGraph.PortNumbering`, `PortProtocol`: port assignments
  `G.neighborSet u ≃ Fin (G.degree u)` and synchronous port-numbered `LOCAL` protocols, with
  `state` and `run`.
* `Cslib.Distributed.LocalGraph.BroadcastProtocol.toPortProtocol`: embedding of any broadcast
  `LOCAL` protocol into `PortProtocol`.

## Main results

* `Cslib.Distributed.LocalGraph.BroadcastProtocol.seq_run`: running a sequential composition
  `A.seq t B` for `t + r` rounds matches running `B` for `r` rounds on `A`'s round-`t` outputs.
* `Cslib.Distributed.LocalGraph.BroadcastProtocol.toPortProtocol_state`: simulating a
  `BroadcastProtocol` via `toPortProtocol` on any port numbering produces the same states in every
  round.

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
* [J. Hirvonen and J. Suomela, *Distributed Algorithms 2020*][HirvonenSuomela2020], Chapters 3 and 4
-/

public section

namespace Cslib.Distributed.LocalGraph

/-! ### Broadcast `LOCAL` protocols on `SimpleGraph` -/

/-- A deterministic synchronous broadcast `LOCAL` protocol on simple graphs.

Each node initializes its local state from its input via `init`. In round `r`, every node in state
`s` broadcasts `send r s` to all of its neighbors and updates its state via `recv r s msgs`, where
`msgs` is the multiset of messages received from its neighbors. After the final round each node
outputs `output s`. -/
structure BroadcastProtocol (I S M O : Type*) where
  /-- Initial local state from a node's input. -/
  init : I → S
  /-- Message broadcast to all neighbors in round `r`. -/
  send : ℕ → S → M
  /-- State transition after round `r` from own state and multiset of neighbor messages. -/
  recv : ℕ → S → Multiset M → S
  /-- Output computed from a local state. -/
  output : S → O

namespace BroadcastProtocol

/-- A full-information (state-exchange) broadcast `LOCAL` protocol in which nodes broadcast their
entire local state `S` in every round. -/
@[expose] def fullInfo {I S O : Type*} (init : I → S) (step : ℕ → S → Multiset S → S)
    (output : S → O) : BroadcastProtocol I S S O where
  init := init
  send _ s := s
  recv := step
  output := output

section Exec

variable {V I S M O : Type*} (P : BroadcastProtocol I S M O)
  (G : SimpleGraph V) [G.LocallyFinite]

/-- Local state of node `u` after `r` synchronous rounds of `P` on graph `G` with inputs `x`. -/
@[expose] def state (x : V → I) : ℕ → V → S
  | 0, u => P.init (x u)
  | r + 1, u =>
    P.recv r (state x r u) ((G.neighborFinset u).val.map fun w => P.send r (state x r w))

/-- Output of node `u` after `r` synchronous rounds of `P` on graph `G` with inputs `x`. -/
@[expose] def run (x : V → I) (r : ℕ) (u : V) : O :=
  P.output (P.state G x r u)

@[simp] theorem state_zero (x : V → I) (u : V) : P.state G x 0 u = P.init (x u) := rfl

theorem state_succ (x : V → I) (r : ℕ) (u : V) :
    P.state G x (r + 1) u =
      P.recv r (P.state G x r u)
        ((G.neighborFinset u).val.map fun w => P.send r (P.state G x r w)) := rfl

/-- Post-process the output of a `BroadcastProtocol` by `g`. -/
@[expose] def mapOutput {O' : Type*} (g : O → O') : BroadcastProtocol I S M O' where
  init := P.init
  send := P.send
  recv := P.recv
  output := g ∘ P.output

private theorem state_eq_of_init_send_recv {I' O' : Type*} {Q : BroadcastProtocol I' S M O'}
    {x' : V → I'} {x : V → I} (hi : ∀ u, Q.init (x' u) = P.init (x u))
    (hs : Q.send = P.send) (hr : Q.recv = P.recv) (r : ℕ) :
    Q.state G x' r = P.state G x r := by
  funext u
  induction r generalizing u with
  | zero => exact hi u
  | succ r ih =>
    rw [state_succ, state_succ, hr, hs, ih u]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

@[simp] theorem mapOutput_state {O' : Type*} (g : O → O') (x : V → I) (r : ℕ) :
    (P.mapOutput g).state G x r = P.state G x r :=
  state_eq_of_init_send_recv P G (Q := P.mapOutput g) (fun _ => rfl) rfl rfl r

@[simp] theorem mapOutput_run {O' : Type*} (g : O → O') (x : V → I) (r : ℕ) (u : V) :
    (P.mapOutput g).run G x r u = g (P.run G x r u) := by
  rw [run, mapOutput_state]
  rfl

/-- Pre-process the input of a `BroadcastProtocol` by `f`. -/
@[expose] def comapInput {I' : Type*} (f : I' → I) : BroadcastProtocol I' S M O where
  init := P.init ∘ f
  send := P.send
  recv := P.recv
  output := P.output

@[simp] theorem comapInput_state {I' : Type*} (f : I' → I) (x : V → I') (r : ℕ) :
    (P.comapInput f).state G x r = P.state G (f ∘ x) r :=
  state_eq_of_init_send_recv P G (Q := P.comapInput f) (fun _ => rfl) rfl rfl r

@[simp] theorem comapInput_run {I' : Type*} (f : I' → I) (x : V → I') (r : ℕ) (u : V) :
    (P.comapInput f).run G x r u = P.run G (f ∘ x) r u := by
  rw [run, comapInput_state]
  rfl

end Exec

section Seq

variable {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}

/-- Sequential composition of broadcast protocols: run `A` for `t` rounds, then run `B` on the
round-`t` outputs of `A`. -/
@[expose] def seq (A : BroadcastProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : BroadcastProtocol O₁ S₂ M₂ O₂) :
    BroadcastProtocol I (S₁ × S₂) (M₁ ⊕ M₂) O₂ where
  init x :=
    let s₁ := A.init x
    (s₁, B.init (A.output s₁))
  send k p :=
    if k < t then Sum.inl (A.send k p.1) else Sum.inr (B.send (k - t) p.2)
  recv k p ms :=
    if k < t then
      let s₁' := A.recv k p.1 (ms.filterMap Sum.getLeft?)
      (s₁', B.init (A.output s₁'))
    else
      (p.1, B.recv (k - t) p.2 (ms.filterMap Sum.getRight?))
  output p := B.output p.2

private theorem filterMap_getLeft_map_inl {α β γ : Type*} (s : Multiset α) (f : α → β) :
    (s.map fun a => (Sum.inl (f a) : β ⊕ γ)).filterMap Sum.getLeft? = s.map f :=
  (Multiset.filterMap_map _ _ s).trans (congrFun (Multiset.filterMap_eq_map f) s)

private theorem filterMap_getRight_map_inr {α β γ : Type*} (s : Multiset α) (f : α → γ) :
    (s.map fun a => (Sum.inr (f a) : β ⊕ γ)).filterMap Sum.getRight? = s.map f :=
  (Multiset.filterMap_map _ _ s).trans (congrFun (Multiset.filterMap_eq_map f) s)

private theorem seq_state_le (A : BroadcastProtocol I S₁ M₁ O₁) {t : ℕ}
    (B : BroadcastProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    {s : ℕ} (hs : s ≤ t) (u : V) :
    (A.seq t B).state G x s u =
      (A.state G x s u, B.init (A.output (A.state G x s u))) := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    have hmap :
        ((G.neighborFinset u).val.map fun w =>
          (A.seq t B).send s ((A.seq t B).state G x s w)).filterMap Sum.getLeft? =
        (G.neighborFinset u).val.map fun w => A.send s (A.state G x s w) := by
      have hsend : (fun w => (A.seq t B).send s ((A.seq t B).state G x s w)) =
          fun w => (Sum.inl (A.send s (A.state G x s w)) : M₁ ⊕ M₂) := by
        funext w
        rw [ih (by omega) w]
        simp only [seq, hlt, ↓reduceIte]
      rw [hsend, filterMap_getLeft_map_inl]
    rw [state_succ, ih (by omega) u]
    change (if s < t then
        let s₁' := A.recv s (A.state G x s u)
          (((G.neighborFinset u).val.map fun w =>
            (A.seq t B).send s ((A.seq t B).state G x s w)).filterMap Sum.getLeft?)
        (s₁', B.init (A.output s₁'))
      else _) = _
    simp only [hlt, ↓reduceIte, hmap, ← state_succ]

/-- Running `A.seq t B` for `t + r` rounds equals running `B` for `r` rounds on `A.run G x t`. -/
theorem seq_run (A : BroadcastProtocol I S₁ M₁ O₁) (t : ℕ)
    (B : BroadcastProtocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) (u : V) :
    (A.seq t B).run G x (t + r) u = B.run G (A.run G x t) r u := by
  suffices h : ∀ v, (A.seq t B).state G x (t + r) v =
      (A.state G x t v, B.state G (A.run G x t) r v) from
    congrArg (B.output ∘ Prod.snd) (h u)
  induction r with
  | zero =>
    intro v
    rw [Nat.add_zero, seq_state_le A B G x le_rfl v]
    rfl
  | succ r ih =>
    intro v
    have hlt : ¬ t + r < t := by omega
    have hmap :
        ((G.neighborFinset v).val.map fun w =>
          (A.seq t B).send (t + r) ((A.seq t B).state G x (t + r) w)).filterMap Sum.getRight? =
        (G.neighborFinset v).val.map fun w => B.send r (B.state G (A.run G x t) r w) := by
      have hsend : (fun w => (A.seq t B).send (t + r) ((A.seq t B).state G x (t + r) w)) =
          fun w => (Sum.inr (B.send r (B.state G (A.run G x t) r w)) : M₁ ⊕ M₂) := by
        funext w
        rw [ih w]
        simp only [seq, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hsend, filterMap_getRight_map_inr]
    rw [← Nat.add_assoc, state_succ, ih v]
    change (if t + r < t then _ else
      (A.state G x t v, B.recv (t + r - t) (B.state G (A.run G x t) r v)
        (((G.neighborFinset v).val.map fun w =>
          (A.seq t B).send (t + r) ((A.seq t B).state G x (t + r) w)).filterMap
            Sum.getRight?))) = _
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left, hmap, ← state_succ]

end Seq

end BroadcastProtocol

/-! ### Port-numbered `LOCAL` networks and protocols -/

/-- A port numbering of a locally finite simple graph `G`: at each vertex `u`, a bijection between
its neighborhood `G.neighborSet u` and its local port indices `Fin (G.degree u)`. -/
structure PortNumbering {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] where
  /-- Local port bijection at vertex `u`. -/
  port : ∀ u : V, G.neighborSet u ≃ Fin (G.degree u)

/-- A deterministic synchronous port-numbered `LOCAL` protocol (`PN` algorithm with local inputs,
[Hirvonen and Suomela][HirvonenSuomela2020], §3.3 and §4.1).

Each node of degree `d` initializes its state via `init d (x u)`. In round `r`, a node of degree
`d` in state `s` sends `send r d s p` out each port `p : Fin d`, receives `incoming : Fin d → M`
along its incident ports, and updates to `recv r d s incoming`. -/
structure PortProtocol (I S M O : Type*) where
  /-- Initial state of a degree-`d` node with local input `x`. -/
  init : ℕ → I → S
  /-- Message sent in round `r` out port `p` by a degree-`d` node in state `s`. -/
  send : ℕ → (d : ℕ) → S → Fin d → M
  /-- Next state after round `r` of a degree-`d` node from own state and port-indexed messages. -/
  recv : ℕ → (d : ℕ) → S → (Fin d → M) → S
  /-- Output computed from a local state. -/
  output : S → O

namespace PortProtocol

variable {V I S M O : Type*} (P : PortProtocol I S M O)
  {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)

/-- Local state of node `u` after `r` synchronous rounds on the port-numbered network `N`. -/
@[expose] def state (x : V → I) : ℕ → V → S
  | 0, u => P.init (G.degree u) (x u)
  | r + 1, u =>
    P.recv r (G.degree u) (state x r u) fun i =>
      let w := (N.port u).symm i
      P.send r (G.degree w.val) (state x r w.val) (N.port w.val ⟨u, w.property.symm⟩)

/-- Output of node `u` after `r` synchronous rounds on the port-numbered network `N`. -/
@[expose] def run (x : V → I) (r : ℕ) (u : V) : O :=
  P.output (P.state N x r u)

@[simp] theorem state_zero (x : V → I) (u : V) :
    P.state N x 0 u = P.init (G.degree u) (x u) := rfl

theorem state_succ (x : V → I) (r : ℕ) (u : V) :
    P.state N x (r + 1) u =
      P.recv r (G.degree u) (P.state N x r u) fun i =>
        let w := (N.port u).symm i
        P.send r (G.degree w.val) (P.state N x r w.val) (N.port w.val ⟨u, w.property.symm⟩) := rfl

end PortProtocol

namespace BroadcastProtocol

variable {V I S M O : Type*} (P : BroadcastProtocol I S M O)

/-- View a `BroadcastProtocol` as a `PortProtocol` that sends the same message on every outgoing
port and aggregates incoming port messages as a `Multiset`. -/
@[expose] def toPortProtocol : PortProtocol I S M O where
  init _ x := P.init x
  send r _ s _ := P.send r s
  recv r _ s incoming := P.recv r s (Finset.univ.val.map incoming)
  output := P.output

/-- Simulating a `BroadcastProtocol` on any port numbering of `G` goes through the exact same
states in every round. -/
theorem toPortProtocol_state {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (x : V → I) (r : ℕ) (u : V) :
    P.toPortProtocol.state N x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have hrecv : ∀ d s inc,
        P.toPortProtocol.recv r d s inc = P.recv r s (Finset.univ.val.map inc) :=
      fun _ _ _ => rfl
    have hsend : ∀ d s p, P.toPortProtocol.send r d s p = P.send r s := fun _ _ _ => rfl
    rw [PortProtocol.state_succ, hrecv, state_succ, ih u]
    congr 1
    let e : G.neighborFinset u ≃ Fin (G.degree u) :=
      (Equiv.subtypeEquivRight fun w => G.mem_neighborFinset u w).trans (N.port u)
    have huniv : (Finset.univ : Finset (Fin (G.degree u))).val =
        (Finset.univ : Finset (G.neighborFinset u)).val.map e := by
      have hm := congrArg Finset.val (Finset.map_univ_equiv e).symm
      simpa only [Finset.map_val, Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding] using hm
    rw [huniv, Multiset.map_map]
    have hcomp :
        ((fun i : Fin (G.degree u) =>
          P.toPortProtocol.send r (G.degree ((N.port u).symm i).val)
            (P.toPortProtocol.state N x r ((N.port u).symm i).val)
            (N.port ((N.port u).symm i).val ⟨u, ((N.port u).symm i).property.symm⟩)) ∘ e) =
        fun w : G.neighborFinset u => P.send r (P.state G x r w.val) := by
      funext w
      dsimp only [Function.comp_apply]
      rw [hsend]
      have hw : (N.port u).symm (e w) = ⟨w.val, (G.mem_neighborFinset u w.val).1 w.property⟩ :=
        (N.port u).symm_apply_apply _
      have hw1 : ((N.port u).symm (e w)).val = w.val := congrArg Subtype.val hw
      rw [hw1, ih w.val]
    rw [hcomp, Finset.univ_eq_attach,
      show (fun w : {x // x ∈ G.neighborFinset u} => P.send r (P.state G x r w.val)) =
        (fun w => P.send r (P.state G x r w)) ∘ Subtype.val from rfl,
      ← Multiset.map_map, Finset.attach_val, Multiset.attach_map_val]

@[simp] theorem toPortProtocol_run {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (x : V → I) (r : ℕ) (u : V) :
    P.toPortProtocol.run N x r u = P.run G x r u := by
  rw [PortProtocol.run, toPortProtocol_state]
  rfl

end BroadcastProtocol

end Cslib.Distributed.LocalGraph
