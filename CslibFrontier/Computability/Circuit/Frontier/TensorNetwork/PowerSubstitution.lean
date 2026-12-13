/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Coarsening
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import Mathlib.Algebra.BigOperators.Pi

/-!
# Substitution in tensor powers of open networks

The `T`-th tensor power of an open network places one copy of the network on each index
`t : T`. Its contraction is the product of the copies' contractions on the corresponding
slices of the exterior input.

If the `T`-th power of every vertex table has a trivalent realization, the `T`-th power of the
whole network has one. Grouping the copies of each vertex into a single vertex and substituting
the realizations keeps the old wires and costs at most the sum of the local volumes. Under a
uniform bound `C * (1 + arity)` on these volumes, the result costs at most `C` times the total
incidence cost of the network.

This restates the tensor-power construction, scalar base change, and substitution theorem from
the formal release of [OpenAI][OpenAI2026MatrixExponentNineFourths], modules
`OAI.LinearAlgebra.MatrixExponent.Diagram.Wide` (`power`, `Net.power`, `Net.map`, `Wide`,
`Net.wide`) and `OAI.LinearAlgebra.MatrixExponent.Diagram.Substitute` (`Wide.substitute`). The
release works in a syntactic wire calculus, whose permutations are the reindexings provided here
by `OpenBitNetwork.exists_reindex`. Here the wide networks are open bit networks whose vertices
have bounded arity, and the incidence cost of a vertex is one plus its arity.

## Main results

* `OpenBitNetwork.power` and `OpenBitNetwork.contraction_power`: the tensor power.
* `OpenBitNetwork.Trivalent.power` and `OpenBitNetwork.volume_power`: its arity and volume.
* `OpenBitNetwork.map` and `OpenBitNetwork.contraction_map`: mapping scalars by a ring hom.
* `OpenBitNetwork.Trivalent.arityLE`: trivalent networks have arity at most three.
* `OpenBitNetwork.exists_power_substitute`: substitution of local realizations of powers.
* `OpenBitNetwork.exists_power_substitute_of_arityLE`: the uniform cost bound.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

section Power

variable {R I V E : Type*} [Finite I] [Finite V] [Finite E] (N : OpenBitNetwork R I V E)

/-- One copy of `N` for each index in `T`. The copy at `t` reads the slice of the exterior input
at `t` and the internal wires of the same copy. -/
@[expose] def power (T : Type*) [Finite T] : OpenBitNetwork R (T × I) (T × V) (T × E) where
  src e := (e.1, N.src e.2)
  tgt e := (e.1, N.tgt e.2)
  site i := (i.1, N.site i.2)
  tensor v α x := N.tensor v.2 (fun e => α (v.1, e)) (fun i => x (v.1, i))
  tensor_congr v α β h := by
    funext x
    exact congrFun (N.tensor_congr v.2 _ _ fun e he =>
      h (v.1, e) (he.imp (Prod.ext rfl) (Prod.ext rfl))) _
  exterior_congr v α x y h :=
    N.exterior_congr v.2 _ _ _ fun i hi => h (v.1, i) (Prod.ext rfl hi)

private theorem card_fiber_prod {T X Y : Type*} (f : X → Y) (t : T) (y : Y) :
    Nat.card {p : T × X // (p.1, f p.2) = (t, y)} = Nat.card {x // f x = y} :=
  Nat.card_congr
    { toFun p := ⟨p.val.2, (Prod.ext_iff.mp p.property).2⟩
      invFun x := ⟨(t, x.val), by rw [x.property]⟩
      left_inv := by
        rintro ⟨⟨s, x⟩, h⟩
        obtain ⟨rfl, -⟩ := Prod.ext_iff.mp h
        rfl
      right_inv _ := rfl }

/-- Every copy has the arity of the original vertex. -/
theorem Trivalent.power {N : OpenBitNetwork R I V E} (hN : N.Trivalent) (T : Type*) [Finite T] :
    (N.power T).Trivalent := by
  rintro ⟨t, v⟩
  change Nat.card {e : T × E // (e.1, N.src e.2) = (t, v)} +
    Nat.card {e : T × E // (e.1, N.tgt e.2) = (t, v)} +
    Nat.card {i : T × I // (i.1, N.site i.2) = (t, v)} ≤ 3
  rw [card_fiber_prod N.src t v, card_fiber_prod N.tgt t v, card_fiber_prod N.site t v]
  exact hN v

/-- The power counts every vertex and wire once per copy. -/
theorem volume_power (T : Type*) [Finite T] : (N.power T).volume = Nat.card T * N.volume := by
  simp only [volume, Nat.card_prod, Nat.mul_add]

/-- The power contracts to the product of the copies' contractions. -/
theorem contraction_power [CommSemiring R] [Fintype V] [Fintype E] [DecidableEq E] (T : Type*)
    [Fintype T] [DecidableEq T] (x : T × I → Bool) :
    (N.power T).contraction x = ∏ t, N.contraction (fun i => x (t, i)) := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry T E Bool) _ _ fun α => ?_
  exact Fintype.prod_prod_type _

end Power

section Map

variable {R S I V E : Type*} [Finite I] [Finite V] [Finite E]

/-- Apply a semiring homomorphism to every local tensor, keeping the graph and exterior sites. -/
@[expose] def map [NonAssocSemiring R] [NonAssocSemiring S] (N : OpenBitNetwork R I V E)
    (f : R →+* S) : OpenBitNetwork S I V E where
  src := N.src
  tgt := N.tgt
  site := N.site
  tensor v α x := f (N.tensor v α x)
  tensor_congr v α β h := by
    funext x
    exact congrArg f (congrFun (N.tensor_congr v α β h) x)
  exterior_congr v α x y h := congrArg f (N.exterior_congr v α x y h)

/-- Mapping scalars keeps the multigraph and exterior sites, hence preserves trivalence. -/
theorem Trivalent.map [NonAssocSemiring R] [NonAssocSemiring S] {N : OpenBitNetwork R I V E}
    (hN : N.Trivalent) (f : R →+* S) : (N.map f).Trivalent := hN

/-- Mapping scalars leaves the volume unchanged. -/
@[simp] theorem volume_map [NonAssocSemiring R] [NonAssocSemiring S] (N : OpenBitNetwork R I V E)
    (f : R →+* S) : (N.map f).volume = N.volume := rfl

/-- Contraction commutes with mapping every local tensor by a semiring homomorphism. -/
theorem contraction_map [CommSemiring R] [CommSemiring S] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork R I V E) (f : R →+* S) (x : I → Bool) :
    (N.map f).contraction x = f (N.contraction x) := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, map, map_sum,
    map_prod]

end Map

section Arity

variable {R I V E : Type*} [Finite I] [Finite V] [Finite E] (N : OpenBitNetwork R I V E)

/-- Each vertex has at most `u` incidences. A loop counts twice at its vertex. -/
@[expose] def ArityLE (u : ℕ) : Prop := ∀ v, Nat.card (N.Port v) ≤ u

/-- The incidences of a trivalent network are its arguments, so its arity is at most three. -/
theorem Trivalent.arityLE {N : OpenBitNetwork R I V E} (hN : N.Trivalent) : N.ArityLE 3 := by
  intro v
  have h := hN v
  change Nat.card {e // N.src e = v} + Nat.card {e // N.tgt e = v} +
    Nat.card {i // N.site i = v} ≤ 3 at h
  rwa [Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr Equiv.subtypeSum (Equiv.refl _))),
    Nat.card_sum, Nat.card_sum]

end Arity

section Substitute

variable {R : Type*} {I V E T : Type} [Finite I] [Fintype V] [Fintype E] [DecidableEq E] [Fintype T]
  [CommSemiring R] (N : OpenBitNetwork R I V E)

/-- The legs at a vertex of the grouped power are one copy of the old legs per index. -/
private def powerPorts (v : V) : ((N.power T).group Prod.snd).Port v ≃ T × N.Port v where
  toFun
    | ⟨.inl (.inl (t, e)), h⟩ => (t, ⟨.inl (.inl e), h⟩)
    | ⟨.inl (.inr (t, e)), h⟩ => (t, ⟨.inl (.inr e), h⟩)
    | ⟨.inr (t, i), h⟩ => (t, ⟨.inr i, h⟩)
  invFun
    | (t, ⟨.inl (.inl e), h⟩) => ⟨.inl (.inl (t, e)), h⟩
    | (t, ⟨.inl (.inr e), h⟩) => ⟨.inl (.inr (t, e)), h⟩
    | (t, ⟨.inr i, h⟩) => ⟨.inr (t, i), h⟩
  left_inv := by rintro ⟨(⟨t, e⟩ | ⟨t, e⟩) | ⟨t, i⟩, h⟩ <;> rfl
  right_inv := by rintro ⟨t, ⟨(e | e) | i, h⟩⟩ <;> rfl

/-- The copies of a vertex in the power. -/
private def copiesAt (v : V) : T ≃ {u : T × V // u.2 = v} where
  toFun t := ⟨(t, v), rfl⟩
  invFun u := u.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t, w⟩, rfl⟩
    rfl

/-- Substituting a realization of the `T`-th power of each vertex table gives a trivalent network
for the `T`-th power of `N`. The realizations are wired along the old edges, each old wire
standing for its `T` copies, and the result costs the local volumes less these wires. -/
theorem exists_power_substitute {U H : V → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (H v)] (D : ∀ v, OpenBitNetwork R (T × N.Port v) (U v) (H v))
    (hD : ∀ v, (D v).Trivalent)
    (h : ∀ v (α : T → E → Bool) (x : T → I → Bool),
      (D v).contraction (fun j => Sum.elim (Sum.elim (α j.1) (α j.1)) (x j.1) j.2.val) =
        ∏ t, N.tensor v (α t) (x t)) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R (T × I) W F), M.Trivalent ∧
      M.volume + Nat.card T * Nat.card E = ∑ v, (D v).volume ∧
      ∀ x, M.contraction x = ∏ t, N.contraction (fun i => x (t, i)) := by
  classical
  let G := (N.power T).group Prod.snd
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, G.substitute (powerPorts N) D,
    trivalent_substitute _ _ _ hD, ?_, fun x => ?_⟩
  · rw [← Nat.card_prod]
    exact volume_substitute G _ D
  rw [contraction_substitute G _ D, contraction_group, contraction_power]
  intro v α x
  have hx : (fun j => Sum.elim (Sum.elim α α) x ((powerPorts N v).symm j).val) =
      fun j : T × N.Port v => Sum.elim (Sum.elim (fun e => α (j.1, e)) (fun e => α (j.1, e)))
        (fun i => x (j.1, i)) j.2.val := by
    funext j
    rcases j with ⟨t, ⟨(e | e) | i, _⟩⟩ <;> rfl
  rw [hx, h v (fun t e => α (t, e)) (fun t i => x (t, i))]
  exact Fintype.prod_equiv (copiesAt v) _ _ fun _ => rfl

/-- If every table of arity at most `u` has a trivalent realization of its `T`-th power costing
at most `C` per incidence plus `C`, then so does every network of arity at most `u`, at `C` times
its total incidence cost. -/
theorem exists_power_substitute_of_arityLE {u : ℕ} {C : ℝ} (hN : N.ArityLE u)
    (ht : ∀ (P : Type) [Finite P], Nat.card P ≤ u → ∀ k : (P → Bool) → R,
      ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (_ : DecidableEq H)
        (D : OpenBitNetwork R (T × P) U H), D.Trivalent ∧
        (D.volume : ℝ) ≤ C * (1 + Nat.card P) ∧
        ∀ z, D.contraction z = ∏ t, k (fun p => z (t, p))) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R (T × I) W F), M.Trivalent ∧
      (M.volume : ℝ) ≤ C * (Nat.card V + 2 * Nat.card E + Nat.card I) ∧
      ∀ x, M.contraction x = ∏ t, N.contraction (fun i => x (t, i)) := by
  choose U H _ _ _ D hD hvol hD' using fun v => ht (N.Port v) (hN v) (N.portTable v)
  obtain ⟨W, F, _, _, _, M, hM, hMvol, hMx⟩ := N.exists_power_substitute D hD fun v α x => by
    rw [hD']
    exact Finset.prod_congr rfl fun t _ => N.portTable_apply v (α t) (x t)
  refine ⟨W, F, inferInstance, inferInstance, inferInstance, M, hM, ?_, hMx⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hvol v
  rw [← Nat.cast_sum, ← hMvol, ← Finset.mul_sum, Finset.sum_add_distrib, ← Nat.cast_sum,
    N.sum_card_port] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, ← Nat.card_eq_fintype_card] at hsum
  have h0 : (0 : ℝ) ≤ Nat.card T * Nat.card E := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (le_add_of_nonneg_right h0).trans (by simpa only [add_assoc] using hsum)

end Substitute

end Cslib.Circuits.Frontier.OpenBitNetwork
