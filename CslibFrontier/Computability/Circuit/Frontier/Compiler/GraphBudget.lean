/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
import CslibFrontier.Computability.Circuit.Frontier.Compiler
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution

/-!
# Size bounds for function graphs as tensor networks

A trivalent network realizes a bit-valued function when its contraction is exactly the
indicator of the graph of that function. The size budget counts vertices and exterior bits.
Joining the matching exterior wires of two such networks implements composition. The
intermediate bits cease to be exterior, so they contribute nothing to the composite size.

The near-linear budget `2 ^ h * (100 + k) ^ d` follows the definition of `Cheap` in
[the encoded-data module](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Coloring/Vector.lean#L56)
of the Lean companion to [OpenAI2026MatrixExponentNineFourths].
The function already acts on named bit assignments. An encoded function can be supplied by
composing it with its decoding and encoding equivalences.
-/

namespace Cslib.Circuits.Frontier.Compiler

open OpenBitNetwork

variable {R : Type*} [CommSemiring R] {I J K : Type} [Finite I] [Finite J] [Finite K]

open scoped Classical in
/-- The graph indicator of `f` has an exact trivalent realization of size at most `s`,
counting vertices and the input and output ports. -/
@[expose] public def HasGraphNetwork (R : Type*) [CommSemiring R]
    (f : (I → Bool) → J → Bool) (s : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork R (I ⊕ J) V E), N.Trivalent ∧ N.size ≤ s ∧
      ∀ x y, N.contraction (Sum.elim x y) = if f x = y then 1 else 0

variable {f : (I → Bool) → J → Bool} {g : (J → Bool) → K → Bool} {s t : ℕ}

/-- Increasing the available size preserves realizability. -/
public theorem HasGraphNetwork.mono (hf : HasGraphNetwork R f s) (h : s ≤ t) :
    HasGraphNetwork R f t := by
  obtain ⟨V, E, _, _, _, N, hN, hs, hval⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, hs.trans h, hval⟩

/-- Sequential composition adds the two size budgets and removes both sets of exterior ports
used by the intermediate bit assignment. -/
public theorem HasGraphNetwork.comp (hf : HasGraphNetwork R f s) (hg : HasGraphNetwork R g t) :
    HasGraphNetwork R (g ∘ f) (s + t - 2 * Nat.card J) := by
  classical
  obtain ⟨V, E, _, _, _, A, hA, hs, hval⟩ := hf
  obtain ⟨W, F, _, _, _, B, hB, ht, hval'⟩ := hg
  obtain ⟨A', hA', _, hreindex⟩ := A.exists_reindex hA (Equiv.sumComm J I)
  have hsize : A'.size = A.size := by simp only [size, Nat.card_sum, add_comm (Nat.card J)]
  have hvalA' (x : I → Bool) (z : J → Bool) :
      A'.contraction (Sum.elim z x) = if f x = z then 1 else 0 := by
    rw [hreindex, show Sum.elim z x ∘ (Equiv.sumComm J I).symm = Sum.elim x z by
      funext i
      cases i <;> rfl, hval]
  let := Fintype.ofFinite J
  obtain ⟨U, G, _, _, _, M, hM, _, hm, hcon⟩ := exists_contract_pair A' B hA' hB
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, M, hM, ?_, fun x y => ?_⟩
  · rw [hsize] at hm
    omega
  · rw [hcon]
    change (∑ z : J → Bool, A'.contraction (Sum.elim z x) *
      B.contraction (Sum.elim z y)) = _
    rw [Finset.sum_eq_single (f x)]
    · simp only [hvalA', ite_true, one_mul, hval', Function.comp_apply]
    · intro z _ hz
      simp [hvalA', Ne.symm hz]
    · simp

/-- Realizing a finite family independently costs the sum of its size budgets. Different members
of the family may have different input and output types, tensors, and bounds. -/
public theorem HasGraphNetwork.family {A : Type} [Fintype A] {X Y : A → Type}
    [∀ a, Finite (X a)] [∀ a, Finite (Y a)] (f : ∀ a, (X a → Bool) → Y a → Bool)
    {budget : A → ℕ} (hf : ∀ a, HasGraphNetwork R (f a) (budget a)) :
    HasGraphNetwork R (fun (x : (Σ a, X a) → Bool) (p : Σ a, Y a) =>
        f p.1 (fun i => x ⟨p.1, i⟩) p.2)
      (∑ a, budget a) := by
  classical
  choose V E fV fE dE N hN hsize hval using hf
  let e := (Equiv.sigmaSumDistrib X Y).symm
  obtain ⟨M, hM, _, hcon⟩ := (disjointUnion N).exists_reindex (trivalent_disjointUnion N hN) e
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hM, ?_, fun x y => ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hsize a
    simpa only [size, Nat.card_sigma, Nat.card_sum, Finset.sum_add_distrib] using hsum
  · rw [hcon, contraction_disjointUnion]
    have hinputs (a : A) :
        (fun i => (Sum.elim x y ∘ e.symm) ⟨a, i⟩) =
          Sum.elim (fun i => x ⟨a, i⟩) (fun i => y ⟨a, i⟩) := by
      funext i
      cases i <;> rfl
    simp only [hinputs, hval, Fintype.prod_boole, funext_iff, Sigma.forall]

/-- A Boolean circuit with fan-in at most two gives a bounded realization of its function graph.
The size counts the graph vertices and the exterior bits. -/
public theorem HasGraphNetwork.of_circuit {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (interp : Interpretation σ Bool) (hfan : c.FanInAtMost 2) :
    HasGraphNetwork R (c.eval interp) (2 * n + 4 * c.size + 4 * m) := by
  classical
  let := Fintype.ofFinite (Vertex c)
  let := Fintype.ofFinite (Edge c)
  let N := openGraphNetwork c interp R
  refine ⟨Vertex c ⊕ Fin n, Edge c, inferInstance, inferInstance, inferInstance, N,
    openGraphNetwork_trivalent c interp R hfan, ?_, fun x y => ?_⟩
  · simp only [size, Nat.card_sum, Nat.card_fin]
    have hv := card_vertex_le hfan
    have hs := c.innerSize_le_size
    omega
  · rw [openGraphNetwork_contraction]
    by_cases h : c.eval interp x = y
    · simp [h, congrFun h]
    · simp [h, show ¬ ∀ o, c.eval interp x o = y o from mt funext h]

/-- A network is cheap at address-width parameters `h, k` and overhead exponent `d` when its
size, including both boundaries, is at most `2 ^ h * (100 + k) ^ d`. -/
@[expose] public def Cheap (R : Type*) [CommSemiring R]
    (h k : ℕ) (f : (I → Bool) → J → Bool) (d : ℕ) : Prop :=
  HasGraphNetwork R f (2 ^ h * (100 + k) ^ d)

/-- Sequential composition of cheap functions uses at most one more power of the overhead base. -/
public theorem Cheap.comp {h k d e : ℕ} (hf : Cheap R h k f d) (hg : Cheap R h k g e) :
    Cheap R h k (g ∘ f) (max d e + 1) := by
  have hd : (100 + k) ^ d ≤ (100 + k) ^ max d e :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have he : (100 + k) ^ e ≤ (100 + k) ^ max d e :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  exact (HasGraphNetwork.comp hf hg).mono <| calc
    _ ≤ 2 ^ h * (100 + k) ^ d + 2 ^ h * (100 + k) ^ e := Nat.sub_le _ _
    _ ≤ 2 ^ h * (100 + k) ^ max d e + 2 ^ h * (100 + k) ^ max d e := by gcongr
    _ = 2 ^ h * (100 + k) ^ max d e * 2 := by rw [mul_two]
    _ ≤ _ := by
      rw [pow_succ, ← mul_assoc]
      gcongr
      omega

/-- Applying a width-`k` cheap map independently at each of `2 ^ h` positions preserves
the overhead exponent. -/
public theorem Cheap.map {h k d : ℕ} (f : Fin (2 ^ h) → (I → Bool) → J → Bool)
    (hf : ∀ a, Cheap R 0 k (f a) d) :
    Cheap R h k (fun x (p : Fin (2 ^ h) × J) => f p.1 (fun i => x (p.1, i)) p.2) d := by
  classical
  obtain ⟨V, E, _, _, _, N, hN, hsize, hval⟩ :=
    HasGraphNetwork.family f hf
  let e := ((Equiv.sigmaEquivProd (Fin (2 ^ h)) I).sumCongr
    (Equiv.sigmaEquivProd (Fin (2 ^ h)) J)).symm
  obtain ⟨M, hM, _, hcon⟩ := N.exists_reindex hN e
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, M, hM, ?_, fun x y => ?_⟩
  · simp only [size, Nat.card_congr e]
    simpa only [pow_zero, one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, Nat.cast_id, size] using hsize
  · rw [hcon, show Sum.elim x y ∘ e.symm =
      Sum.elim (x ∘ Equiv.sigmaEquivProd _ _) (y ∘ Equiv.sigmaEquivProd _ _) by
      funext i
      cases i <;> rfl, hval]
    exact if_congr ⟨fun h => funext fun p => congrFun h ⟨p.1, p.2⟩,
      fun h => funext fun p => congrFun h (p.1, p.2)⟩ rfl rfl

end Cslib.Circuits.Frontier.Compiler
