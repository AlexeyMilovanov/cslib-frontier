/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (comparison with the OpenAI matrix exponent formalization)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
import OAI.LinearAlgebra.MatrixExponent.Diagram.Present

/-!
# Realizing an open bit network by structural tensor operations

Each vertex receives its incident exterior bits and the source ends of internal wires in
one bundle and the target ends in a second bundle. Both ends of a loop are present. On an
edge assignment they carry the same bit, so the local table can read the source end first.
The diagram realization in [OpenAI2026MatrixExponentNineFourths] uses exactly one table
per vertex and leaves all exterior positions free.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open OAI.LinearAlgebra.MatrixExponent

noncomputable section

variable {A I V E R : Type} [Finite A]

private def bundle (f : A → V) (v : V) := word {i | f i = v}.ncard

private def port (f : A → V) (v : V) : slots (bundle f v) ≃ {i // f i = v} := by
  letI := Fintype.ofFinite {i // f i = v}
  exact Fintype.equivOfCardEq (by rw [card_slots, bundle, wd_word, ← Nat.card_eq_fintype_card]; rfl)

private def ends (f : A → V) : (Σ v, slots (bundle f v)) ≃ A :=
  (Equiv.sigmaCongrRight (port f)).trans (Equiv.sigmaFiberEquiv f)

private def pack (f : A → V) (v : V) (x : A → Bool) : Val (bundle f v) :=
  (bits (bundle f v)).symm (fun j => x (port f v j).val)

open scoped Classical in
private def unpack (f : A → V) (v : V) (y : Val (bundle f v)) (i : A) : Bool :=
  if h : f i = v then bits (bundle f v) y ((port f v).symm ⟨i, h⟩) else false

private theorem unpack_pack (f : A → V) (v : V) (x : A → Bool) (i : A) (hi : f i = v) :
    unpack f v (pack f v x) i = x i := by
  simp [unpack, pack, hi]

variable [Finite I] [Fintype V] [Fintype E] {a : Wire}
    (N : OpenBitNetwork R I V E) (e : I ≃ slots a)

open scoped Classical in
private def diagram : Diagram R a .unit where
  V := V
  E := E
  table v := ⟨.pair (bundle N.site v) (bundle N.src v), bundle N.tgt v, fun x y =>
    N.tensor v (fun i => if N.src i = v then unpack N.src v x.2 i else unpack N.tgt v y i)
      (unpack N.site v x.1)⟩
  src := (Equiv.sigmaSumDistrib (fun v => slots (bundle N.site v))
    (fun v => slots (bundle N.src v))).trans (((ends N.site).trans e).sumCongr (ends N.src))
  dst := (ends N.tgt).trans (Equiv.emptySum Empty E).symm

open scoped Classical in
private theorem diagram_vertex (x : Val a) (y : Val .unit) (z : E → Bool) (v : V) :
    (diagram N e).vertex x y z v = N.tensor v z (fun i => bits a x (e i)) := by
  let b := fun i => bits a x (e i)
  let w := fun i => if N.src i = v then unpack N.src v (pack N.src v z) i
    else unpack N.tgt v (pack N.tgt v z) i
  change N.tensor v w (unpack N.site v (pack N.site v b)) = N.tensor v z b
  refine (N.exterior_congr v w _ b (unpack_pack N.site v b)).trans ?_
  apply congrFun (N.tensor_congr v w z ?_)
  intro i hi
  by_cases hs : N.src i = v
  · exact (ite_eq_left hs).trans (unpack_pack N.src v z i hs)
  · exact (ite_eq_right hs).trans (unpack_pack N.tgt v z i (hi.resolve_left hs))

/-- A trivalent open bit network on named exterior bits is a structural trivalent network
with those bits in any specified order and exactly the same vertex count. -/
theorem Trivalent.net_of_slots [Field R] [DecidableEq E] {N : OpenBitNetwork R I V E}
    (hN : N.Trivalent) {a : Wire} (e : I ≃ slots a) :
    Net R a .unit (fun x _ => N.contraction (fun i => bits a x (e i))) (Fintype.card V) := by
  have ht : (diagram N e).Trivalent := by
    intro v
    change wd (bundle N.site v) + wd (bundle N.src v) + wd (bundle N.tgt v) ≤ 3
    simp only [bundle, wd_word]
    rw [Nat.add_assoc, Nat.add_comm]
    exact hN v
  have he : (diagram N e).eval = fun x _ => N.contraction (fun i => bits a x (e i)) := by
    funext x y
    simp only [Diagram.eval, TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply]
    refine Finset.sum_congr ?_ fun z _ => ?_
    · congr 1
      exact Subsingleton.elim _ _
    exact Finset.prod_congr rfl fun v _ => diagram_vertex N e x y z v
  rw [← he]
  exact (diagram N e).net ht

end

end Cslib.Circuits.Frontier.OpenBitNetwork
