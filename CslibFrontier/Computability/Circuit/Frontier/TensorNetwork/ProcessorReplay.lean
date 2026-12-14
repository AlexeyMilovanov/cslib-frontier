/-
Copyright (c) 2026 Aviv Bar Natan and Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Coarsening
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

/-!
# Replaying tensor network contractions on processor links

A processor reads one fixed-width view of the link tape. The sum of the endpoints modulo
the processor count gives both endpoints the same address for a slot. Processors can
distinguish their incident links even when disjoint links use the same address.

To handle many wires between one pair, number that pair's wires and send them through relays
in residue order. Subdivision inserts the equalities at the relays. Coarsening and loop erasure
sum over the wires internal to a processor. Each unused tape slot is checked at its lower
endpoint. The resulting product of local evaluations gives the original contraction after
summing over the tape.

## Main results

* `ProcessorLink.view_address` gives the bit read by either endpoint of a visible slot.
* `ProcessorLink.view_zero` gives the all-false view of an all-false tape.
* `OpenBitNetwork.exists_processorTapeReplay` gives local evaluations whose sum of products
  equals the exterior contraction. Only interprocessor wires use tape slots.

This is the Boolean network replay step of the physical communication construction in
[OpenAI][OpenAI2026MatrixExponentNineFourths], accompanying source
`OAI.LinearAlgebra.MatrixExponent.Diagonal.Physical`, lines 20–45, 80–204,
250–262, and 458–490 at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
The Lean construction uses arbitrary commutative semirings and retains exterior wires.
Its view width is the number of processors times the number of slots per link, which
fits within the source's `n / 4` tape width.
-/

public section

namespace Cslib.Circuits.Frontier

/-- An undirected link between two distinct processors, represented in increasing order. -/
@[ext] structure ProcessorLink (r : ℕ) where
  /-- Processor with the smaller index. -/
  lower : Fin r
  /-- Processor with the larger index. -/
  upper : Fin r
  /-- The indices are strictly ordered, so a link joins distinct processors. -/
  ordered : lower < upper
  deriving DecidableEq

namespace ProcessorLink

instance (r : ℕ) : Fintype (ProcessorLink r) :=
  Fintype.ofEquiv {p : Fin r × Fin r // p.1 < p.2}
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun l => ⟨(l.lower, l.upper), l.ordered⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {r c : ℕ}

/-- A physical link slot is visible to either endpoint. -/
@[expose] def sees (u : Fin r) (s : ProcessorLink r × Fin c) : Prop :=
  u = s.1.lower ∨ u = s.1.upper

/-- The palette formed by endpoint sums modulo the processor count is common to both endpoints.
The channel number distinguishes the slots for the same pair. -/
@[expose] def address (s : ProcessorLink r × Fin c) : Fin (r * c) :=
  finProdFinEquiv (s.1.lower + s.1.upper, s.2)

/-- A processor can distinguish all the link slots it sees, even when disjoint links share
the same physical tape address. -/
theorem eq_of_address_eq {u : Fin r} {s t : ProcessorLink r × Fin c}
    (hs : sees u s) (ht : sees u t) (h : address s = address t) : s = t := by
  obtain ⟨hcolor, hslot⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  have endpoints : s.1.lower = t.1.lower ∧ s.1.upper = t.1.upper := by
    have hslt := s.1.ordered
    have htlt := t.1.ordered
    rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      simp only [← hs, ← ht, add_comm, add_right_inj] at hcolor <;> constructor <;> omega
  exact Prod.ext (ProcessorLink.ext endpoints.1 endpoints.2) hslot

/-- Enumerate each processor's visible links in a common fixed-width address space. -/
private def localAddress (u : Fin r) : {s : ProcessorLink r × Fin c // sees u s} ↪ Fin (r * c) :=
  ⟨fun s => address s.val, fun s t h =>
    Subtype.ext (eq_of_address_eq s.property t.property h)⟩

/-- Read visible bits at their common addresses and assign false to the other positions. -/
noncomputable def view (u : Fin r) (bits : ProcessorLink r × Fin c → Bool) :
    Fin (r * c) → Bool :=
  Function.extend (localAddress u) (fun s => bits s.val) (fun _ => false)

theorem view_address (u : Fin r) (bits : ProcessorLink r × Fin c → Bool)
    (s : ProcessorLink r × Fin c) (h : sees u s) : view u bits (address s) = bits s :=
  (localAddress u).injective.extend_apply (fun s => bits s.val) (fun _ => false) ⟨s, h⟩

/-- The all-zero tape gives an all-zero view at each processor. -/
theorem view_zero (u : Fin r) :
    view (c := c) u (fun _ => false) = fun _ => false :=
  Function.extend_const (localAddress u) false

end ProcessorLink

end Cslib.Circuits.Frontier

end

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R I V E : Type*} [CommSemiring R] [Finite I]
  [Fintype V] [DecidableEq V] [Fintype E]

/-- Insert an equality vertex on each internal wire, keeping the exterior wires at their
original vertices. -/
private def subdivide (N : OpenBitNetwork R I V E) :
    OpenBitNetwork R I (V ⊕ E) (E ⊕ E) where
  toTensorNetwork := N.toTensorNetwork.subdivide
  site i := .inl (N.site i)
  exterior_congr v α x y h := by
    cases v with
    | inl v =>
      exact N.exterior_congr v _ x y fun i hi => h i (congrArg Sum.inl hi)
    | inr e =>
      simp only [TensorNetwork.subdivide_tensor_inr]
      split <;> rfl

/-- Route both halves of each internal wire through the given relay processor. Half wires
within a single processor are contracted there. -/
private noncomputable def routeVia (N : OpenBitNetwork R I V E) (relay : E → V) :=
  (N.subdivide).coarsen (Sum.elim id relay)

private theorem src_routeVia (N : OpenBitNetwork R I V E) (relay : E → V)
    (e : {e : E ⊕ E //
      Sum.elim id relay (N.subdivide.src e) ≠ Sum.elim id relay (N.subdivide.tgt e)}) :
    (N.routeVia relay).src e = Sum.elim N.src N.tgt e.val := by
  let G := N.subdivide.group (Sum.elim id relay)
  calc
    _ = G.src e.val := src_eraseLoops G ⟨e.val, e.property⟩
    _ = _ := by rcases e with ⟨e | e, _⟩ <;> rfl

private theorem tgt_routeVia (N : OpenBitNetwork R I V E) (relay : E → V)
    (e : {e : E ⊕ E //
      Sum.elim id relay (N.subdivide.src e) ≠ Sum.elim id relay (N.subdivide.tgt e)}) :
    (N.routeVia relay).tgt e = Sum.elim relay relay e.val := by
  let G := N.subdivide.group (Sum.elim id relay)
  calc
    _ = G.tgt e.val := tgt_eraseLoops G ⟨e.val, e.property⟩
    _ = _ := by rcases e with ⟨e | e, _⟩ <;> rfl

private theorem site_routeVia (N : OpenBitNetwork R I V E) (relay : E → V) (i : I) :
    (N.routeVia relay).site i = N.site i := by
  rw [routeVia, coarsen, site_eraseLoops]
  rfl

/-- Relaying and contracting half wires within processors preserves the exterior tensor. -/
private theorem contraction_routeVia [DecidableEq E] (N : OpenBitNetwork R I V E)
    (relay : E → V) (x : I → Bool) :
    (N.routeVia relay).contraction x = N.contraction x :=
  ((N.subdivide).contraction_coarsen (Sum.elim id relay) x).trans
    (congrFun N.toTensorNetwork.contraction_subdivide x)

end Cslib.Circuits.Frontier.OpenBitNetwork

open scoped BigOperators

namespace Cslib.Circuits.Frontier

private theorem sum_relayQuotas_le {r : ℕ} (q : Fin r → ℕ) {d : ℕ}
    (row : ∑ v, q v ≤ d) :
    (∑ v, (q v / r + 1)) ≤ d / r + r := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  apply Nat.add_le_add_right
  exact (Nat.sum_div_le_sum_div _ q r).trans (Nat.div_le_div_right row)

private theorem physical_capacity {r n : ℕ} (hr : 0 < r) (hn : 64 * r ^ 2 ≤ n) :
    2 * (n / 64 / r + r) ≤ n / (4 * r) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith only [Nat.div_mul_le_self (n / 64) r, Nat.div_mul_le_self n 64, hn]

/-- Count a relay fiber by indexing the ranks with that residue separately for each partner. -/
private theorem card_relayFiber_le {X : Type*} [Fintype X] {r : ℕ} (relay : Fin r)
    (partner : X → Fin r) (rank : X → ℕ) (q : Fin r → ℕ)
    (rankBound : ∀ x, rank x < q (partner x))
    (distinct : ∀ x y, partner x = partner y → rank x = rank y → x = y) :
    Fintype.card {x // rank x % r = relay.val} ≤ ∑ v, (q v / r + 1) := by
  let en (x : {x // rank x % r = relay.val}) : Σ v, Fin (q v / r + 1) :=
    ⟨partner x.val, ⟨rank x.val / r,
      Nat.lt_succ_iff.mpr (Nat.div_le_div_right (rankBound x.val).le)⟩⟩
  have inj : Function.Injective en := by
    intro x y he
    have samePartner := congrArg Sigma.fst he
    have sameQuotient := congrArg (fun s : Σ v, Fin (q v / r + 1) => s.2.val) he
    change rank x.val / r = rank y.val / r at sameQuotient
    apply Subtype.ext
    apply distinct x.val y.val samePartner
    calc
      rank x.val = rank x.val % r + r * (rank x.val / r) := (Nat.mod_add_div ..).symm
      _ = rank y.val := by rw [x.property.trans y.property.symm, sameQuotient, Nat.mod_add_div]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective en inj

section PairRank

variable {E : Type*} [Fintype E] {r : ℕ}
  (G : Multigraph (Fin r) E)

private def pairCount (u v : Fin r) : ℕ :=
  Fintype.card {e // G.ends e = s(u, v)}

private noncomputable def pairRank (e : E) : ℕ :=
  ((Fintype.equivFin {e' // G.ends e' = G.ends e}) ⟨e, rfl⟩).val

private theorem pairRank_at {e : E} {s : Sym2 (Fin r)} (h : G.ends e = s) :
    pairRank G e =
      ((Fintype.equivFin {e' // G.ends e' = s}) ⟨e, h⟩).val := by
  subst s
  rfl

private theorem pairRank_lt {e : E} {u v : Fin r} (h : G.ends e = s(u, v)) :
    pairRank G e < pairCount G u v := by
  rw [pairRank_at G h]
  exact ((Fintype.equivFin _) _).isLt

private theorem pairRank_inj {x y : E} (h : G.ends x = G.ends y)
    (hr : pairRank G x = pairRank G y) : x = y := by
  rw [pairRank_at G h, pairRank_at G (e := y) rfl] at hr
  exact congrArg Subtype.val
    ((Fintype.equivFin _).injective (Fin.ext hr))

omit [Fintype E] in
private theorem mem_ends {u : Fin r} {e : E} (h : G.src e = u ∨ G.tgt e = u) :
    u ∈ G.ends e := by
  simpa only [Multigraph.ends, Sym2.mem_iff, eq_comm] using h

private theorem pairCount_row_le (u : Fin r) :
    (∑ v, pairCount G u v) ≤ Fintype.card {e // G.src e = u ∨ G.tgt e = u} := by
  let place (p : Σ v : Fin r, {e // G.ends e = s(u, v)}) :
      {e // G.src e = u ∨ G.tgt e = u} :=
    ⟨p.2.val, by
      have hu : u ∈ G.ends p.2.val := p.2.property.symm ▸ Sym2.mem_mk_left _ _
      simpa only [Multigraph.ends, Sym2.mem_iff, eq_comm] using hu⟩
  have inj : Function.Injective place := by
    rintro ⟨v, e, he⟩ ⟨w, e', he'⟩ h
    have same : e = e' := congrArg Subtype.val h
    subst e'
    obtain rfl : v = w := Sym2.congr_right.mp (he.symm.trans he')
    rfl
  simpa only [Fintype.card_sigma, pairCount] using Fintype.card_le_of_injective place inj

private noncomputable def relay (e : E) : Fin r :=
  ⟨pairRank G e % r, Nat.mod_lt _ (G.src e).pos⟩

private theorem directed_load (u v : Fin r) {d : ℕ}
    (deg : Fintype.card {e // G.src e = u ∨ G.tgt e = u} ≤ d) :
    Fintype.card {e : {e // G.src e = u ∨ G.tgt e = u} // relay G e.val = v} ≤ d / r + r := by
  let I := {e // G.src e = u ∨ G.tgt e = u}
  let source := {e : I // relay G e.val = v}
  let target := {e : I // pairRank G e.val % r = v.val}
  let place (s : source) : target := ⟨s.val, congrArg Fin.val s.property⟩
  have hinj : Function.Injective place := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : target => z.val) h
  have count : Fintype.card target ≤ ∑ j, (pairCount G u j / r + 1) := by
    apply card_relayFiber_le v (fun e : I => Sym2.Mem.other' (mem_ends G e.property))
      (fun e => pairRank G e.val) (pairCount G u)
    · exact fun e => pairRank_lt G ((Sym2.other_spec' (mem_ends G e.property)).symm)
    · intro e f hp hr
      apply Subtype.ext
      apply pairRank_inj G (hr := hr)
      rw [(Sym2.other_spec' (mem_ends G e.property)).symm,
        (Sym2.other_spec' (mem_ends G f.property)).symm, hp]
  exact ((Fintype.card_le_of_injective place hinj).trans count).trans
    (sum_relayQuotas_le (pairCount G u) ((pairCount_row_le G u).trans deg))

private theorem directed_half_load (loopless : ∀ e, G.src e ≠ G.tgt e) (u v : Fin r) {d : ℕ}
    (deg : Fintype.card {e // G.src e = u ∨ G.tgt e = u} ≤ d) :
    Fintype.card {e : E ⊕ E //
      Sum.elim G.src G.tgt e = u ∧ Sum.elim (relay G) (relay G) e = v} ≤ d / r + r := by
  let halfSrc := Sum.elim G.src G.tgt
  let halfRelay := Sum.elim (relay G) (relay G)
  let original := Sum.elim (id : E → E) id
  let place (e : {e // halfSrc e = u ∧ halfRelay e = v}) :
      {e : {e // G.src e = u ∨ G.tgt e = u} // relay G e.val = v} :=
    ⟨⟨original e.val, by
      obtain ⟨e | e, h, h'⟩ := e
      · exact Or.inl h
      · exact Or.inr h⟩, by
      obtain ⟨e | e, h, h'⟩ := e
      · exact h'
      · exact h'⟩
  have inj : Function.Injective place := by
    rintro ⟨e | e, he, he'⟩ ⟨f | f, hf, hf'⟩ h
    <;> have same : e = f := congrArg (fun s => s.val.val) h
    <;> subst f
    · rfl
    · exact (loopless e (he.trans hf.symm)).elim
    · exact (loopless e (hf.trans he.symm)).elim
    · rfl
  exact (Fintype.card_le_of_injective place inj).trans (directed_load G u v deg)

private theorem half_load (loopless : ∀ e, G.src e ≠ G.tgt e) (u v : Fin r) {n : ℕ}
    (du : Fintype.card {e // G.src e = u ∨ G.tgt e = u} ≤ n / 64)
    (dv : Fintype.card {e // G.src e = v ∨ G.tgt e = v} ≤ n / 64) (hn : 64 * r ^ 2 ≤ n) :
    Fintype.card {e : E ⊕ E //
      (Sum.elim G.src G.tgt e = u ∧ Sum.elim (relay G) (relay G) e = v) ∨
      (Sum.elim G.src G.tgt e = v ∧ Sum.elim (relay G) (relay G) e = u)} ≤
      n / (4 * r) := by
  refine (Fintype.card_subtype_or _ _).trans ?_
  have h₁ := directed_half_load G loopless u v du
  have h₂ := directed_half_load G loopless v u dv
  exact (Nat.add_le_add h₁ h₂).trans (by
    rw [← two_mul]
    exact physical_capacity u.pos hn)

end PairRank

end Cslib.Circuits.Frontier

namespace Cslib.Circuits.Frontier.ProcessorLink

variable {B : Type*} [Fintype B] {r c : ℕ}

/-- The physical link between distinct endpoints, independent of their order. -/
private def between (u v : Fin r) (h : u ≠ v) : ProcessorLink r :=
  if huv : u < v then ⟨u, v, huv⟩ else ⟨v, u, lt_of_le_of_ne (le_of_not_gt huv) h.symm⟩

/-- If each unordered pair has enough slots, number its bits independently. Each endpoint
can read precisely the slot used by the other endpoint. -/
private theorem exists_route (src dst : B → Fin r) (hne : ∀ b, src b ≠ dst b)
    (bound : ∀ l, Fintype.card {b // between (src b) (dst b) (hne b) = l} ≤ c) :
    ∃ route : B ↪ ProcessorLink r × Fin c, ∀ b u, src b = u ∨ dst b = u →
      sees u (route b) := by
  let link (b : B) := between (src b) (dst b) (hne b)
  let number (l : ProcessorLink r) : {b // link b = l} ↪ Fin c :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (bound l))
  let placement : (Σ l, {b // link b = l}) ↪ ProcessorLink r × Fin c :=
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) number).trans
      (Equiv.sigmaEquivProd (ProcessorLink r) (Fin c)).toEmbedding
  let route := (Equiv.sigmaFiberEquiv link).symm.toEmbedding.trans placement
  refine ⟨route, fun b u h => ?_⟩
  change u = (link b).lower ∨ u = (link b).upper
  rcases h with rfl | rfl <;> simp [link, between] <;> split <;> simp

end Cslib.Circuits.Frontier.ProcessorLink

namespace Cslib.Circuits.Frontier

namespace ProcessorLink

private theorem between_endpoints {r : ℕ} {u v : Fin r} (hne : u ≠ v)
    {l : ProcessorLink r} (h : between u v hne = l) :
    (u = l.lower ∧ v = l.upper) ∨ (u = l.upper ∧ v = l.lower) := by
  unfold between at h
  split at h
  · exact Or.inl ⟨congrArg ProcessorLink.lower h, congrArg ProcessorLink.upper h⟩
  · exact Or.inr ⟨congrArg ProcessorLink.upper h, congrArg ProcessorLink.lower h⟩

end ProcessorLink

open scoped Classical in
/-- Route a loopless Boolean tensor network on `r` processors with bounded incident load.
The physical link budget is shared symmetrically by both endpoints, and the routed network
has the same exterior tensor. -/
private theorem OpenBitNetwork.exists_relayRoute {R I E : Type*} [CommSemiring R] [Finite I]
    [Fintype E] [DecidableEq E] {r n : ℕ} (N : OpenBitNetwork R I (Fin r) E) (loopless : N.Loopless)
    (degree : ∀ u, Fintype.card {e // N.src e = u ∨ N.tgt e = u} ≤ n / 64)
    (hn : 64 * r ^ 2 ≤ n) :
    ∃ via : E → Fin r,
      let M := N.routeVia via
      ∃ slot : {e : E ⊕ E //
          Sum.elim id via (N.subdivide.src e) ≠ Sum.elim id via (N.subdivide.tgt e)} ↪
          ProcessorLink r × Fin (n / (4 * r)),
        (∀ e u, M.src e = u ∨ M.tgt e = u → ProcessorLink.sees u (slot e)) ∧
        ∀ x, M.contraction x = N.contraction x := by
  let via := relay N.toMultigraph
  let M := N.routeVia via
  have hne (e : {e : E ⊕ E //
      Sum.elim id via (N.subdivide.src e) ≠ Sum.elim id via (N.subdivide.tgt e)}) :
      M.src e ≠ M.tgt e := (N.subdivide.loopless_coarsen _) e
  have cap (l : ProcessorLink r) :
      Fintype.card {e // ProcessorLink.between (M.src e) (M.tgt e) (hne e) = l} ≤
        n / (4 * r) := by
    let place (e : {e // ProcessorLink.between (M.src e) (M.tgt e) (hne e) = l}) :
        {e : E ⊕ E //
          (Sum.elim N.src N.tgt e = l.lower ∧ Sum.elim via via e = l.upper) ∨
          (Sum.elim N.src N.tgt e = l.upper ∧ Sum.elim via via e = l.lower)} :=
      ⟨e.val.val, by
        simpa only [M, OpenBitNetwork.src_routeVia, OpenBitNetwork.tgt_routeVia] using
          ProcessorLink.between_endpoints (hne e.val) e.property⟩
    have inj : Function.Injective place := by
      intro e e' h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun s => s.val) h
    exact (Fintype.card_le_of_injective place inj).trans
      (half_load N.toMultigraph loopless l.lower l.upper (degree _) (degree _) hn)
  obtain ⟨slot, sees⟩ := ProcessorLink.exists_route M.src M.tgt hne cap
  exact ⟨via, slot, sees, N.contraction_routeVia via⟩

end Cslib.Circuits.Frontier

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open scoped Classical in
/-- Each processor can replay a routed network by reading its own fixed-width tape view
and its incident exterior bits. Summing over the link tape gives the original tensor. -/
private theorem exists_tapeReplay {R I E : Type*} [CommSemiring R] [Finite I]
    [Fintype E] [DecidableEq E] {r c : ℕ} (N : OpenBitNetwork R I (Fin r) E)
    (slot : E ↪ ProcessorLink r × Fin c)
    (visible : ∀ e u, N.src e = u ∨ N.tgt e = u → ProcessorLink.sees u (slot e)) :
    ∃ run : Fin r → (Fin (r * c) → Bool) → (I → Bool) → R,
      (∀ u view x y, (∀ i, N.site i = u → x i = y i) → run u view x = run u view y) ∧
      ∀ x, (∑ tape : ProcessorLink r × Fin c → Bool,
        ∏ u : Fin r, run u (ProcessorLink.view u tape) x) = N.contraction x := by
  let replay (u : Fin r) (view : Fin (r * c) → Bool) (x : I → Bool) :=
    if ∀ s, s.1.lower = u → s ∉ Set.range slot → view (ProcessorLink.address s) = false then
      N.tensor u (fun e => view (ProcessorLink.address (slot e))) x
    else 0
  refine ⟨replay, ?_, ?_⟩
  · intro u view x y h
    unfold replay
    split
    · exact N.exterior_congr u _ x y h
    · rfl
  · intro x
    let fill : (E → Bool) ↪ (ProcessorLink r × Fin c → Bool) :=
      ⟨fun α => Function.extend slot α (fun _ => false),
        Function.extend_injective slot.injective (fun _ => false)⟩
    let weight (tape : ProcessorLink r × Fin c → Bool) :=
      ∏ u : Fin r, replay u (ProcessorLink.view u tape) x
    have padded (tape : ProcessorLink r × Fin c → Bool)
        (h : ∀ s ∉ Set.range slot, tape s = false) : tape ∈ Set.range fill := by
      refine ⟨tape ∘ slot, funext fun s => ?_⟩
      change Function.extend slot (tape ∘ slot) (fun _ => false) s = _
      by_cases hs : s ∈ Set.range slot
      · obtain ⟨e, rfl⟩ := hs
        exact slot.injective.extend_apply (tape ∘ slot) _ e
      · rw [Function.extend_apply' _ _ _ hs, h s hs]
    calc
      _ = ∑ tape ∈ Finset.univ.map fill, weight tape := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro tape _ hout
        have hbad : ¬ ∀ s ∉ Set.range slot, tape s = false :=
          fun h => hout (by simpa using padded tape h)
        push Not at hbad
        obtain ⟨s, hs, hfalse⟩ := hbad
        apply Finset.prod_eq_zero (Finset.mem_univ s.1.lower)
        unfold replay
        exact ite_eq_right fun h => hfalse
          ((ProcessorLink.view_address s.1.lower tape s (.inl rfl)).symm.trans (h s rfl hs))
      _ = N.contraction x := by
        rw [Finset.sum_map, TensorNetwork.contraction, Finset.sum_apply]
        simp only [Finset.prod_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.prod_congr rfl fun u _ => ?_
        change replay u (ProcessorLink.view u (fill α)) x = _
        unfold replay
        have hpad (s : ProcessorLink r × Fin c) (hu : s.1.lower = u) (hs : s ∉ Set.range slot) :
            ProcessorLink.view u (fill α) (ProcessorLink.address s) = false :=
          (ProcessorLink.view_address u (fill α) s (.inl hu.symm)).trans
            (Function.extend_apply' α (fun _ => false) s hs)
        rw [ite_eq_left hpad]
        apply congrFun (N.tensor_congr u _ _ ?_) x
        intro e he
        exact (ProcessorLink.view_address u (fill α) (slot e) (visible e u he)).trans
          (slot.injective.extend_apply α (fun _ => false) e)

end Cslib.Circuits.Frontier.OpenBitNetwork

namespace Cslib.Circuits.Frontier.OpenBitNetwork

public section

open scoped Classical in
/-- If each processor has at most `n / 64` wires to other processors, the contraction can be
evaluated from the common link tape with `n / (4 * r)` slots per link. Each evaluation sums
self-loops locally and reads the exterior bits at its processor. -/
theorem exists_processorTapeReplay {R I E : Type*} [CommSemiring R] [Finite I]
    [Fintype E] [DecidableEq E] {r n : ℕ} (N : OpenBitNetwork R I (Fin r) E)
    (degree : ∀ u, (_root_.Cslib.Multigraph.incidence N.ends u).card ≤ n / 64)
    (hn : 64 * r ^ 2 ≤ n) :
    ∃ run : Fin r → (Fin (r * (n / (4 * r))) → Bool) → (I → Bool) → R,
      (∀ u view x y, (∀ i, N.site i = u → x i = y i) → run u view x = run u view y) ∧
      ∀ x, (∑ tape : ProcessorLink r × Fin (n / (4 * r)) → Bool,
        ∏ u : Fin r, run u (ProcessorLink.view u tape) x) = N.contraction x := by
  let L := N.eraseLoops
  have degreeL (u : Fin r) :
      Fintype.card {e // L.src e = u ∨ L.tgt e = u} ≤ n / 64 := by
    have incident (e : E) :
        (N.src e ≠ N.tgt e ∧ (N.src e = u ∨ N.tgt e = u)) ↔
          e ∈ _root_.Cslib.Multigraph.incidence N.ends u := by
      rw [_root_.Cslib.Multigraph.mem_incidence_of_ends_eq (ends := N.ends)
        (show N.ends e = s(N.src e, N.tgt e) from rfl)]
      exact (and_congr_right fun _ => or_congr eq_comm eq_comm).trans and_comm
    let e : {e // L.src e = u ∨ L.tgt e = u} ≃
        ↥(_root_.Cslib.Multigraph.incidence N.ends u) :=
      (Equiv.subtypeEquivRight fun e => by simp only [L, src_eraseLoops, tgt_eraseLoops]).trans
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun e => N.src e ≠ N.tgt e)
          (fun e => N.src e = u ∨ N.tgt e = u)).trans (Equiv.subtypeEquivRight incident))
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact degree u
  obtain ⟨via, slot, visible, contraction⟩ :=
    L.exists_relayRoute N.loopless_eraseLoops degreeL hn
  obtain ⟨run, localExterior, replay⟩ := (L.routeVia via).exists_tapeReplay slot visible
  refine ⟨run, ?_, fun x => (replay x).trans ((contraction x).trans (N.contraction_eraseLoops x))⟩
  intro u view x y h
  exact localExterior u view x y fun i hi => h i (by simpa only [L, site_routeVia,
    site_eraseLoops] using hi)

end

end Cslib.Circuits.Frontier.OpenBitNetwork

namespace Cslib.Circuits.Frontier

private def outsideLink : ProcessorLink 4 × Fin 1 :=
  (⟨0, 3, by decide⟩, 0)

private def insideLink : ProcessorLink 4 × Fin 1 :=
  (⟨1, 2, by decide⟩, 0)

private def exampleTape (s : ProcessorLink 4 × Fin 1) : Bool :=
  decide (s = outsideLink)

-- These disjoint links both use address three. Each endpoint sees its own bit.
private example :
    ProcessorLink.view 0 exampleTape (ProcessorLink.address outsideLink) = true ∧
    ProcessorLink.view 1 exampleTape (ProcessorLink.address outsideLink) = false := by
  have sameAddress : ProcessorLink.address outsideLink = ProcessorLink.address insideLink := by
    decide
  constructor
  · rw [ProcessorLink.view_address 0 exampleTape outsideLink (.inl rfl)]
    decide
  · rw [sameAddress, ProcessorLink.view_address 1 exampleTape insideLink (.inl rfl)]
    decide

end Cslib.Circuits.Frontier
