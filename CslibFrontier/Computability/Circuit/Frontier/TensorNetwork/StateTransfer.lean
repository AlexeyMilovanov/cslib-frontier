/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reusing a terminal tensor across independent inputs

A transition reads a state and a fresh input and assigns weights to successor states.
Contracting it against a terminal table multiplies that table by the answer on the
fresh input. Chaining transitions then realizes a tensor power using just one terminal
network, even when the state is as large as a fresh input.

## Main definitions

* `OpenBitNetwork.chainValue` evaluates a chain of transitions against a terminal network
  from an initial state, leaving all step inputs open.

## Main results

* `OpenBitNetwork.exists_contract_pair` connects two trivalent networks along a shared
  bit index and counts the resulting wires and vertices exactly.
* `OpenBitNetwork.exists_chainValue` leaves all step inputs open for later contraction.
* `OpenBitNetwork.exists_tensorPower_of_state_transfer` chains transitions and pins an
  initial state of value `1` to build a trivalent realization of a tensor
  power with exact volume accounting.
* `OpenBitNetwork.minTrivalentVolume_le_of_state_transfer` bounds the joint volume from
  the one-step identity. Read backwards, a joint volume lower bound charges each step
  after the single terminal cost is deducted.

These are original finite network results. Volume counts vertices and all wires.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R : Type*} [CommSemiring R] {S I V E W F : Type}
  [Fintype S] [DecidableEq S]
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Join the first group of exterior bits of two networks. Each joined pair becomes
one internal edge, and the two remaining groups of exterior bits are independent. -/
public theorem exists_contract_pair {J : Type} [Finite I] [Finite J]
    (A : OpenBitNetwork R (S ⊕ I) V E) (B : OpenBitNetwork R (S ⊕ J) W F)
    (hA : A.Trivalent) (hB : B.Trivalent) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (M : OpenBitNetwork R (I ⊕ J) U G), M.Trivalent ∧
        M.volume + Nat.card S = A.volume + B.volume ∧
        M.size + 2 * Nat.card S = A.size + B.size ∧
        ∀ x, M.contraction x = ∑ z : S → Bool,
          A.contraction (Sum.elim z (x ∘ Sum.inl)) *
          B.contraction (Sum.elim z (x ∘ Sum.inr)) := by
  classical
  let L (b : Bool) := bif b then S ⊕ J else S ⊕ I
  let U (b : Bool) := bif b then W else V
  let G (b : Bool) := bif b then F else E
  let : ∀ b, Finite (L b) := @Bool.rec (fun b => Finite (L b))
    (inferInstanceAs (Finite (S ⊕ I))) (inferInstanceAs (Finite (S ⊕ J)))
  let : ∀ b, Fintype (U b) := @Bool.rec (fun b => Fintype (U b))
    ‹Fintype V› ‹Fintype W›
  let : ∀ b, Fintype (G b) := @Bool.rec (fun b => Fintype (G b))
    ‹Fintype E› ‹Fintype F›
  let : ∀ b, DecidableEq (G b) := @Bool.rec (fun b => DecidableEq (G b))
    ‹DecidableEq E› ‹DecidableEq F›
  let N := @Bool.rec (fun b => OpenBitNetwork R (L b) (U b) (G b)) A B
  have ht := @Bool.rec (fun b => (N b).Trivalent) hA hB
  let e := (Equiv.sumSumSumComm S S I J).trans (Equiv.sumEquivSigmaBool (S ⊕ I) (S ⊕ J))
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, (disjointUnion N).connect e,
    Trivalent.connect _ _ (trivalent_disjointUnion N ht), ?_, ?_, fun x => ?_⟩
  · rw [volume_connect, volume_disjointUnion, Fintype.sum_bool]
    exact add_comm B.volume A.volume
  · simp only [size, Nat.card_sum, Nat.card_sigma, Fintype.sum_bool]
    change Nat.card W + Nat.card V + (Nat.card I + Nat.card J) + 2 * Nat.card S =
      Nat.card V + (Nat.card S + Nat.card I) + (Nat.card W + (Nat.card S + Nat.card J))
    omega
  · rw [contraction_connect]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [contraction_disjointUnion, Fintype.prod_bool, mul_comm]
    refine congrArg₂ (· * ·) (congrArg A.contraction ?_) (congrArg B.contraction ?_)
    all_goals
      funext i
      cases i <;> rfl

private def prependEquiv (S I : Type) (t : ℕ) :
    (S ⊕ I) ⊕ Fin t × I ≃ S ⊕ Fin (t + 1) × I where
  toFun
    | .inl (.inl s) => .inl s
    | .inl (.inr i) => .inr (0, i)
    | .inr (j, i) => .inr (j.succ, i)
  invFun
    | .inl s => .inl (.inl s)
    | .inr (j, i) => Fin.cases (.inl (.inr i)) (fun k => .inr (k, i)) j
  left_inv := by
    rintro ((s | i) | ⟨j, i⟩) <;> simp
  right_inv := by
    rintro (s | ⟨j, i⟩)
    · rfl
    · cases j using Fin.cases <;> simp

section Transfer

variable [Finite I]
    (A : OpenBitNetwork R (S ⊕ S ⊕ I) V E) (B : OpenBitNetwork R S W F)
    (hA : A.Trivalent) (hB : B.Trivalent)

/-- Evaluate a chain of `t` transitions against `B` starting from an arbitrary initial state,
leaving all step inputs open. -/
@[expose] public def chainValue {R S I V E W F : Type*} [CommSemiring R]
    [Fintype S] [DecidableEq S] [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq F] [Finite I]
    (A : OpenBitNetwork R (S ⊕ S ⊕ I) V E) (B : OpenBitNetwork R S W F) :
    (t : ℕ) → (S → Bool) → (Fin t → I → Bool) → R
  | 0, z, _ => B.contraction z
  | t + 1, z, x => ∑ y : S → Bool, A.contraction (Sum.elim y (Sum.elim z (x 0))) *
      chainValue A B t y (fun j => x j.succ)

include hA hB in
private theorem exists_chain (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (M : OpenBitNetwork R (S ⊕ Fin t × I) U G), M.Trivalent ∧
        M.volume + t * Nat.card S = t * A.volume + B.volume ∧
        ∀ u, M.contraction u = chainValue A B t (u ∘ Sum.inl)
          (fun j i => u (.inr (j, i))) := by
  classical
  induction t with
  | zero =>
    obtain ⟨M, hm, hv, hc⟩ := B.exists_reindex hB (Equiv.sumEmpty S (Fin 0 × I))
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hm, by simpa using hv, ?_⟩
    intro u
    exact hc u
  | succ t ih =>
    obtain ⟨_, _, _, _, _, M, hm, hv, hc⟩ := ih
    obtain ⟨_, _, _, _, _, N, hn, hw, _, hd⟩ := exists_contract_pair A M hA hm
    obtain ⟨P, hp, he, hg⟩ := N.exists_reindex hn (prependEquiv S I t).symm
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, P, hp, ?_, fun u => ?_⟩
    · rw [he, Nat.succ_mul, Nat.succ_mul]
      lia
    · rw [hg, hd, chainValue]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hc]
      refine congrArg₂ (· * ·) (congrArg A.contraction ?_) rfl
      funext i
      rcases i with (s | s | i) <;> rfl

include hA hB in
/-- Compile a chain while keeping all step inputs visible. Only the initial state is pinned. -/
public theorem exists_chainValue (z : S → Bool) (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S = t * A.volume + B.volume ∧
        ∀ u, N.contraction u = chainValue A B t z (fun j i => u (j, i)) := by
  classical
  obtain ⟨_, _, _, _, _, M, hm, hv, hc⟩ := exists_chain A B hA hB t
  let e : Fin t × I ↪ S ⊕ Fin t × I := ⟨Sum.inr, Sum.inr_injective⟩
  let fill := Sum.elim z (fun _ : Fin t × I => false)
  obtain ⟨N, _, _, hn, _, hd⟩ := M.exists_pin hm e fill
  have hpin (u : Fin t × I → Bool) : Function.extend e u fill = Sum.elim z u := by
    funext i
    cases i with
    | inl s => exact Function.extend_apply' _ _ _ (by simp [e])
    | inr i => exact e.injective.extend_apply u fill i
  have hvol : N.volume + Nat.card S = M.volume := by
    simp only [volume, Nat.card_sum]
    lia
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, hn, ?_, fun u => ?_⟩
  · rw [Nat.succ_mul]
    lia
  · rw [hd, hpin, hc]
    rfl

variable (f : (I → Bool) → R)
    (step : ∀ z x, (∑ y : S → Bool, A.contraction (Sum.elim y (Sum.elim z x)) *
      B.contraction y) = B.contraction z * f x)

include step in
private theorem chainValue_eq (t : ℕ) (z : S → Bool) (x : Fin t → I → Bool) :
    chainValue A B t z x = B.contraction z * ∏ j, f (x j) := by
  induction t generalizing z with
  | zero => simp [chainValue]
  | succ t ih =>
    rw [chainValue, Fin.prod_univ_succ, ← mul_assoc, ← step, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih, mul_assoc]

include hA hB step in
/-- A transition has three groups of exterior bits, in order the successor state, incoming
state and fresh input. If contracting the successor against the terminal network multiplies
the terminal answer by `f`, chaining `t` copies and pinning an initial state of value `1`
builds a trivalent realization of the `t`-fold tensor power of `f`. Each step saves one
wire per state bit by joining, and pinning the initial state saves one further group. -/
public theorem exists_tensorPower_of_state_transfer
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S = t * A.volume + B.volume ∧
        ∀ u, N.contraction u = ∏ j : Fin t, f (fun i => u (j, i)) := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hc⟩ := exists_chainValue A B hA hB z t
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, hn, hv, fun u => ?_⟩
  rw [hc, chainValue_eq A B f step, hz, one_mul]

end Transfer

/-- Bound the minimum trivalent volume of the `t`-fold tensor power of `f` from a one-step
state-transfer identity. The minimum on the left allows arbitrary sharing between inputs. -/
public theorem minTrivalentVolume_le_of_state_transfer [Fintype I]
    (A : OpenBitNetwork R (S ⊕ S ⊕ I) V E) (B : OpenBitNetwork R S W F)
    (hA : A.Trivalent) (hB : B.Trivalent) (f : (I → Bool) → R)
    (step : ∀ z x, (∑ y : S → Bool, A.contraction (Sum.elim y (Sum.elim z x)) *
      B.contraction y) = B.contraction z * f x)
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ) :
    minTrivalentVolume (fun u : Fin t × I → Bool =>
      ∏ j : Fin t, f (fun i => u (j, i))) + (t + 1) * Nat.card S ≤
        t * A.volume + B.volume := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hN⟩ :=
    exists_tensorPower_of_state_transfer A B hA hB f step z hz t
  have hmin := minTrivalentVolume_le _ N hn hN
  lia

end Cslib.Circuits.Frontier.OpenBitNetwork
