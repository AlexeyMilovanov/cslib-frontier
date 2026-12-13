/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lower bounds for a batch of queries made by a state transfer

A step emits a query in addition to a successor state. Leave all these wires open
until the chain is built. A single network for the product of query answers then
suffices, even if no internal subgraph corresponds to an individual query.

The query at a step can depend on the state. Summing query assignments in the same
order as the steps allows the one-step identity to apply without any independence
assumption on the queries.

## Main results

* `OpenBitNetwork.exists_tensorPower_of_query_transfer` builds a trivalent realization of
  a `t`-fold tensor power by chaining query-emitting transitions and contracting all `t`
  query groups against a single joint query realization, with exact volume accounting.
* `OpenBitNetwork.minTrivalentVolume_le_of_query_transfer` bounds the minimum trivalent
  volume of the target tensor power in terms of the step, terminal, and joint query
  minimum volumes.
* `OpenBitNetwork.exists_agreement_of_error_label` obtains at least one agreeing
  coordinate from any nonconstant Boolean classifier of a predictor's error vector.
* `OpenBitNetwork.sum_querySwitch` selects between two transition rows using one query
  and a fixed accepting dummy query, including when both addresses coincide.
* `OpenBitNetwork.sum_errorLabel` combines the error-label agreement and query switch
  for any router correct under one agreement.

These are original finite network and algebraic results.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

section Transfer

variable {R : Type*} [CommSemiring R] {S I Q V E W F : Type}
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F] [DecidableEq F]

section Realization

variable [Finite I]
  (A : OpenBitNetwork R (S ⊕ S ⊕ Q ⊕ I) V E) (B : OpenBitNetwork R S W F)
  (hA : A.Trivalent) (hB : B.Trivalent) (f : (I → Bool) → R) (g : (Q → Bool) → R)
  (step : ∀ z x, (∑ q, ∑ y, A.contraction (Sum.elim y (Sum.elim z (Sum.elim q x))) *
    (B.contraction y * g q)) = B.contraction z * f x)

include step in
private theorem sum_chain (t : ℕ) (z : S → Bool) (x : Fin t → I → Bool) :
    (∑ q : Fin t → Q → Bool, chainValue A B t z (fun j => Sum.elim (q j) (x j)) *
      ∏ j, g (q j)) = B.contraction z * ∏ j, f (x j) := by
  induction t generalizing z with
  | zero => simp [chainValue]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Q → Bool)).sum_comp,
      Fintype.sum_prod_type, Fin.prod_univ_succ (fun j => f (x j)), ← mul_assoc, ← step,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.consEquiv_apply, chainValue, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← mul_left_comm (g q) (B.contraction y), ← ih y (fun j => x j.succ)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]

include hA hB step in
/-- Charge a single joint realization of all queries. Each query wire saves one unit
of volume when joined. The terminal network is needed only once. -/
public theorem exists_tensorPower_of_query_transfer
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ)
    {D H : Type} [Fintype D] [Fintype H] [DecidableEq H]
    (C : OpenBitNetwork R (Fin t × Q) D H) (hC : C.Trivalent)
    (hc : ∀ u, C.contraction u = ∏ j, g (fun i => u (j, i))) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S + t * Nat.card Q =
          t * A.volume + B.volume + C.volume ∧
        ∀ x, N.contraction x = ∏ j, f (fun i => x (j, i)) := by
  obtain ⟨_, _, _, _, _, M, hm, hv, he⟩ := exists_chainValue A B hA hB z t
  obtain ⟨P, hp, vp, ep⟩ := M.exists_reindex hm (Equiv.prodSumDistrib (Fin t) Q I).symm
  obtain ⟨D', hd, vd, ed⟩ := C.exists_reindex hC (Equiv.sumEmpty _ Empty)
  obtain ⟨_, _, _, _, _, L, hl, vl, _, el⟩ := exists_contract_pair P D' hp hd
  obtain ⟨N, hn, vn, en⟩ := L.exists_reindex hl (Equiv.sumEmpty _ Empty).symm
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, hn, ?_, fun x => ?_⟩
  · rw [Nat.card_prod, Nat.card_fin] at vl
    lia
  · have hs := sum_chain A B f g step t z (fun j i => x (j, i))
    rw [hz, one_mul] at hs
    rw [en, el, ← hs]
    refine Fintype.sum_equiv (Equiv.curry (Fin t) Q Bool) _ _ fun q => ?_
    rw [ep, he, ed, hc]
    refine congrArg₂ (· * ·) ?_ rfl
    apply congrArg (chainValue A B t z)
    funext j i
    cases i <;> rfl

end Realization

/-- A lower bound on the joint target volume charges the joint query volume, after
deducting the steps and a single terminal cost. A realization of the query product
witnesses that its minimum is attained. -/
public theorem minTrivalentVolume_le_of_query_transfer [Fintype I]
    (A : OpenBitNetwork R (S ⊕ S ⊕ Q ⊕ I) V E) (B : OpenBitNetwork R S W F)
    (hA : A.Trivalent) (hB : B.Trivalent) (f : (I → Bool) → R) (g : (Q → Bool) → R)
    (step : ∀ z x, (∑ q, ∑ y, A.contraction (Sum.elim y (Sum.elim z (Sum.elim q x))) *
      (B.contraction y * g q)) = B.contraction z * f x)
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ)
    {D H : Type} [Fintype D] [Fintype H] [DecidableEq H]
    (C : OpenBitNetwork R (Fin t × Q) D H) (hC : C.Trivalent)
    (hc : ∀ u, C.contraction u = ∏ j, g (fun i => u (j, i))) :
    minTrivalentVolume (fun u : Fin t × I → Bool => ∏ j, f (fun i => u (j, i))) +
      (t + 1) * Nat.card S + t * Nat.card Q ≤ t * A.volume + B.volume +
      minTrivalentVolume (fun u : Fin t × Q → Bool => ∏ j, g (fun i => u (j, i))) := by
  obtain ⟨_, _, _, _, _, D', hd, he, hv⟩ := exists_volume_eq_minTrivalentVolume _ C hC hc
  obtain ⟨_, _, _, _, _, N, hn, hnvol, hnval⟩ :=
    exists_tensorPower_of_query_transfer A B hA hB f g step z hz t D' hd he
  rw [← hv, ← hnvol]
  exact Nat.add_le_add (Nat.add_le_add (minTrivalentVolume_le _ N hn hnval) le_rfl) le_rfl

end Transfer

section Switch

variable {α β K T : Type*}

/-- Two differently classified patterns suffice to obtain one agreement. Complement the
predictions after XOR with the pattern of opposite label. No bound on the complexity of
the classifier is needed. -/
public theorem exists_agreement_of_error_label (truth pred : K → Bool)
    (label : (K → Bool) → Bool) (pattern : Bool → K → Bool)
    (hp : ∀ b, label (pattern b) = b) :
    ∃ i, truth i = (!(pred i ^^ pattern (!(label (fun j => truth j ^^ pred j))) i)) := by
  by_contra! h
  let e := fun j => truth j ^^ pred j
  have he : e = pattern (!(label e)) := by
    funext i
    have hi : truth i ≠ (!(pred i ^^ pattern (!(label e)) i)) := h i
    change (truth i ^^ pred i) = pattern (!(label e)) i
    revert hi
    generalize pattern (!(label e)) i = a
    cases truth i <;> cases pred i <;> cases a <;> decide
  have eq : label e = !(label e) := (congrArg label he).trans (hp _)
  cases h' : label e <;> simp [h'] at eq

/-- Interpolate between two transition rows with one query per term. The constant
term uses a fixed accepting query. The identity also holds when the two query
addresses coincide. -/
public theorem sum_querySwitch [Fintype α] [DecidableEq α] [Fintype β] [Ring T]
    (g : α → T) (dummy addr : α)
    (hd : g dummy = 1) (b : Bool) (hb : g addr = if b then 1 else 0)
    (row : Bool → β → T) (terminal : β → T) :
    (∑ q, ∑ y, ((if q = dummy then row false y else 0) +
      (if q = addr then row true y - row false y else 0)) * (terminal y * g q)) =
      ∑ y, row b y * terminal y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hd, hb]
  cases b <;> simp [sub_mul]

/-- The two rows depend only on predictions and two fixed error patterns. Any
router correct under one agreement can use the test of the actual errors as its
single query. Neither the router nor its two masks need access to the truth bits. -/
public theorem sum_errorLabel [Fintype α] [DecidableEq α] [Fintype β] [Ring T]
    (truth pred : K → Bool) (label : (K → Bool) → Bool)
    (pattern : Bool → K → Bool) (hp : ∀ b, label (pattern b) = b)
    (g : α → T) (dummy addr : α) (hd : g dummy = 1)
    (hg : g addr = if label (fun j => truth j ^^ pred j) then 1 else 0)
    (router : (K → Bool) → β → T) (terminal : β → T) (target : T)
    (correct : ∀ p, (∃ i, truth i = p i) → (∑ y, router p y * terminal y) = target) :
    let row := fun b => router (fun i => !(pred i ^^ pattern (!b) i))
    (∑ q, ∑ y, ((if q = dummy then row false y else 0) +
      (if q = addr then row true y - row false y else 0)) * (terminal y * g q)) =
        target := by
  intro row
  rw [sum_querySwitch g dummy addr hd _ hg row terminal]
  exact correct _ (exists_agreement_of_error_label truth pred label pattern hp)

end Switch

section Witness

-- Non-vacuity witness at `t = 2` exercising `sum_errorLabel` (both `addr ≠ dummy` with zero
-- initial agreements and `addr = dummy`) plugged into `minTrivalentVolume_le_of_query_transfer`.
private example :
    let f : (Unit → Bool) → ℤ := fun x => if x () then 2 else 1
    let g : (Unit → Bool) → ℤ := fun q => if q () then 1 else 0
    minTrivalentVolume (fun u : Fin 2 × Unit → Bool => ∏ j, f (fun i => u (j, i))) + 5 ≤
      14 + minTrivalentVolume (fun u : Fin 2 × Unit → Bool => ∏ j, g (fun i => u (j, i))) := by
  intro f g
  let truth (x : Unit → Bool) (i : Fin 2) : Bool := if i = 0 then true else x ()
  let pred : Fin 2 → Bool := (· == 1)
  let label (e : Fin 2 → Bool) : Bool := e 0 ^^ e 1
  let pattern (b : Bool) (i : Fin 2) : Bool := if i = 0 then b else false
  let dummy : Unit → Bool := fun _ => true
  let addr (x : Unit → Bool) : Unit → Bool := fun _ => label (fun j => truth x j ^^ pred j)
  let ok (x : Unit → Bool) (p : Fin 2 → Bool) : Bool := if x () then p 0 || p 1 else p 0 || !p 1
  let w (x : Unit → Bool) (b : Bool) : ℤ :=
    if ok x (fun i => !(pred i ^^ pattern (!b) i)) then f x else 0
  let A : OpenBitNetwork ℤ (Unit ⊕ Unit ⊕ Unit ⊕ Unit) Bool Empty :=
    { src := Empty.elim, tgt := Empty.elim
      site := fun | .inl _ | .inr (.inl _) => false | .inr (.inr _) => true
      tensor := fun v _ ext => match v with
        | false => if ext (.inl ()) = ext (.inr (.inl ())) then 1 else 0
        | true =>
          let q : Unit → Bool := fun _ => ext (.inr (.inr (.inl ())))
          let x : Unit → Bool := fun _ => ext (.inr (.inr (.inr ())))
          (if q = dummy then w x false else 0) + (if q = addr x then w x true - w x false else 0)
      tensor_congr := fun _ _ _ _ => rfl
      exterior_congr := fun v _ _ _ h => by
        cases v
        · simp [h (.inl ()) rfl, h (.inr (.inl ())) rfl]
        · simp [h (.inr (.inr (.inl ()))) rfl, h (.inr (.inr (.inr ()))) rfl] }
  let B : OpenBitNetwork ℤ Unit Unit Empty :=
    { src := Empty.elim, tgt := Empty.elim, site := fun _ => (), tensor := fun _ _ y => g y,
      tensor_congr := fun _ _ _ _ => rfl, exterior_congr := fun _ _ _ _ h => by simp [g, h () rfl] }
  have hA : A.Trivalent := fun v => by
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    cases v <;> decide
  have hB : B.Trivalent := fun () => by
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    decide
  have hBval (y : Unit → Bool) : B.contraction y = g y := by simp [TensorNetwork.contraction, B]
  obtain ⟨_, _, _, _, _, C, hC, _, hCval⟩ := exists_tensorPower B hB 2
  have hstep (z x : Unit → Bool) :
      (∑ q, ∑ y, A.contraction (Sum.elim y (Sum.elim z (Sum.elim q x))) *
        (B.contraction y * g q)) = B.contraction z * f x := by
    let router (p : Fin 2 → Bool) (y : Unit → Bool) : ℤ :=
      (if y () = z () then 1 else 0) * (if ok x p then f x else 0)
    have hsum := sum_errorLabel (truth x) pred label pattern (fun b => by cases b <;> rfl)
      g dummy (addr x) rfl (by simp [g, addr]) router B.contraction (B.contraction z * f x)
      fun p ⟨i, hi⟩ => by
        have hok : ok x p = true := by
          fin_cases i <;> cases hx : x () <;> simp_all [truth, ok]
        simp only [router, hok, ite_true, hBval]
        rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
        cases hz : z () <;> simp [g, hz]
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y _ => congrArg (· * _) ?_
    simp only [TensorNetwork.contraction, Fintype.sum_unique, Fintype.prod_bool, Pi.mul_apply,
      A, router, w, Sum.elim_inl, Sum.elim_inr,
      show (fun _ : Unit => q ()) = q from funext fun () => rfl,
      show (fun _ : Unit => x ()) = x from funext fun () => rfl]
    by_cases hyz : y () = z () <;> simp [hyz]
  have hbound := minTrivalentVolume_le_of_query_transfer A B hA hB f g hstep
    dummy (by simp [hBval, g, dummy]) 2 C hC (fun u => by simp [hCval, hBval])
  simpa [volume, add_assoc] using hbound

end Witness

end Cslib.Circuits.Frontier.OpenBitNetwork
