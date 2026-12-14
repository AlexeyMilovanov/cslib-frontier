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

/-- Feed the outputs of a function-graph network into any weighted network. Both ends of the
join disappear from the exterior size, and each joined pair becomes one internal wire. -/
public theorem HasGraphNetwork.exists_postcompose {W F : Type} [Fintype W] [Fintype F]
    [DecidableEq F] (hf : HasGraphNetwork R f s) (B : OpenBitNetwork R (J ⊕ K) W F)
    (hB : B.Trivalent) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (M : OpenBitNetwork R (I ⊕ K) U G), M.Trivalent ∧
      M.size + 2 * Nat.card J ≤ s + B.size ∧
      M.volume + Nat.card J ≤ 3 * s + B.volume ∧
      ∀ x y, M.contraction (Sum.elim x y) = B.contraction (Sum.elim (f x) y) := by
  classical
  obtain ⟨V, E, _, _, _, A, hA, hs, hval⟩ := hf
  obtain ⟨A', hA', hvol, hreindex⟩ := A.exists_reindex hA (Equiv.sumComm J I)
  have hsize : A'.size = A.size := by simp only [size, Nat.card_sum, add_comm (Nat.card J)]
  have hvalA' (x : I → Bool) (z : J → Bool) :
      A'.contraction (Sum.elim z x) = if f x = z then 1 else 0 := by
    rw [hreindex, show Sum.elim z x ∘ (Equiv.sumComm J I).symm = Sum.elim x z by
      funext i
      cases i <;> rfl, hval]
  let := Fintype.ofFinite J
  obtain ⟨U, G, _, _, _, M, hM, hv, hm, hcon⟩ := exists_contract_pair A' B hA' hB
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, M, hM, ?_, ?_, fun x y => ?_⟩
  · rw [hm, hsize]
    exact Nat.add_le_add_right hs _
  · rw [hv, hvol]
    exact Nat.add_le_add_right (hA.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hs)) _
  · rw [hcon]
    change (∑ z : J → Bool, A'.contraction (Sum.elim z x) *
      B.contraction (Sum.elim z y)) = _
    rw [Finset.sum_eq_single (f x)]
    · simp only [hvalA', ite_true, one_mul]
    · intro z _ hz
      simp [hvalA', Ne.symm hz]
    · simp

/-- Composition adds the size budgets and removes the two sets of intermediate ports. -/
public theorem HasGraphNetwork.comp (hf : HasGraphNetwork R f s) (hg : HasGraphNetwork R g t) :
    HasGraphNetwork R (g ∘ f) (s + t - 2 * Nat.card J) := by
  obtain ⟨W, F, _, _, _, B, hB, ht, hBval⟩ := hg
  obtain ⟨U, G, _, _, _, M, hM, hs, _, hval⟩ := hf.exists_postcompose B hB
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, M, hM, by omega, fun x y => ?_⟩
  exact (hval x y).trans (hBval (f x) y)

/-- Pull back a scalar contraction along a bounded function graph. The original weights
and their multiplicities are preserved because the function has exactly one output per input. -/
public theorem HasGraphNetwork.exists_pullback {W F : Type} [Fintype W] [Fintype F]
    [DecidableEq F] (hf : HasGraphNetwork R f s) (N : OpenBitNetwork R J W F) (hn : N.Trivalent) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (M : OpenBitNetwork R I U G), M.Trivalent ∧ M.volume + Nat.card J ≤ 3 * s + N.volume ∧
      ∀ x, M.contraction x = N.contraction (f x) := by
  let j := Equiv.sumEmpty J Empty
  let i := Equiv.sumEmpty I Empty
  obtain ⟨B, hb, hvb, hcb⟩ := N.exists_reindex hn j
  obtain ⟨U, G, _, _, _, C, hC, _, hvC, hcC⟩ := hf.exists_postcompose B hb
  obtain ⟨M, hm, hvm, hcm⟩ := C.exists_reindex hC i.symm
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, M, hm, ?_, fun x => ?_⟩
  · rw [hvm, ← hvb]
    exact hvC
  · rw [hcm, show x ∘ i.symm.symm = Sum.elim x Empty.elim by
      funext a
      cases a with
      | inl a => rfl
      | inr a => exact a.elim, hcC, hcb]
    congr 1

/-- Relabel the input and output ports without changing the size budget. -/
public theorem HasGraphNetwork.reindex {I' J' : Type} [Finite I'] [Finite J']
    (hf : HasGraphNetwork R f s) (i : I' ≃ I) (j : J' ≃ J) :
    HasGraphNetwork R (fun x => f (x ∘ i.symm) ∘ j) s := by
  classical
  obtain ⟨V, E, _, _, _, N, hn, hs, hc⟩ := hf
  let e := i.sumCongr j
  obtain ⟨M, hm, _, hv⟩ := N.exists_reindex hn e
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, M, hm, ?_, fun x y => ?_⟩
  · simpa only [size, Nat.card_congr e] using hs
  · rw [hv, show Sum.elim x y ∘ e.symm = Sum.elim (x ∘ i.symm) (y ∘ j.symm) by
      funext a
      cases a <;> rfl, hc]
    exact if_congr ((j.symm.comp_symm_eq _ _).symm) rfl rfl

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

/-- Wiring can omit or repeat input bits, with no logical gates. The resulting graph network
has size linear in its exterior widths. -/
public theorem HasGraphNetwork.wiring (wire : J → I) :
    HasGraphNetwork R (fun x => x ∘ wire) (2 * Nat.card I + 4 * Nat.card J) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  let select := e ∘ wire ∘ d.symm
  let c := Circuit.wiring (fullSignature 2 Bool) select
  have hc := (HasGraphNetwork.of_circuit (R := R) c fullInterpretation
    (Circuit.fanInAtMost_wiring _ _)).reindex e d
  simpa only [c, select, Circuit.eval_wiring, Circuit.size_wiring, mul_zero, add_zero,
    Function.comp_def, Equiv.symm_apply_apply, Nat.card_eq_fintype_card] using hc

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
  have hm := (HasGraphNetwork.family f hf).reindex
    (Equiv.sigmaEquivProd (Fin (2 ^ h)) I).symm
    (Equiv.sigmaEquivProd (Fin (2 ^ h)) J).symm
  simp only [pow_zero, one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_id] at hm
  exact hm

end Cslib.Circuits.Frontier.Compiler

namespace Cslib.Circuits.Frontier.Compiler

open OpenBitNetwork

open scoped Classical in
/-- Iterating a function-graph transition realizes a deterministic left fold against a
terminal network. The bound includes the state wires between successive transitions. -/
public theorem HasGraphNetwork.exists_scan {R S I W F : Type} [CommSemiring R]
    [Finite S] [Finite I]
    [Fintype W] [Fintype F] [DecidableEq F]
    (step : (S → Bool) → (I → Bool) → (S → Bool)) {s : ℕ}
    (hs : HasGraphNetwork R (fun x => step (x ∘ Sum.inl) (x ∘ Sum.inr)) s)
    (B : OpenBitNetwork R S W F) (hB : B.Trivalent)
    (initial : S → Bool) (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S ≤ 3 * t * s + B.volume ∧
        ∀ x, N.contraction x =
          B.contraction ((List.ofFn fun i : Fin t => fun j => x (i, j)).foldl step initial) := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨V, E, _, _, _, A, hA, hAs, hAc⟩ := hs
  obtain ⟨A', hA', hA'v, hA'c⟩ := A.exists_reindex hA (Equiv.sumComm S (S ⊕ I))
  have hav (x : I → Bool) (z y : S → Bool) :
      A'.contraction (Sum.elim y (Sum.elim z x)) = if step z x = y then 1 else 0 := by
    rw [hA'c, show Sum.elim y (Sum.elim z x) ∘ (Equiv.sumComm S (S ⊕ I)).symm =
      Sum.elim (Sum.elim z x) y by
        funext q
        cases q <;> rfl, hAc]
    by_cases h : step z x = y
    · have h' : (fun a => step (a ∘ Sum.inl) (a ∘ Sum.inr)) (Sum.elim z x) = y := h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : (fun a => step (a ∘ Sum.inl) (a ∘ Sum.inr)) (Sum.elim z x) ≠ y := h
      rw [ite_eq_right h', ite_eq_right h]
  have hscan (n : ℕ) (z : S → Bool) (x : Fin n → I → Bool) :
      chainValue A' B n z x = B.contraction ((List.ofFn x).foldl step z) := by
    induction n generalizing z with
    | zero => simp [chainValue]
    | succ n ih =>
      rw [chainValue, Finset.sum_eq_single (step z (x 0))]
      · rw [hav, ite_eq_left rfl, one_mul, ih, List.ofFn_succ, List.foldl_cons]
      · intro y _ hne
        simp [hav, Ne.symm hne]
      · simp
  obtain ⟨U, G, _, _, _, N, hN, hNv, hNx⟩ := exists_chainValue A' B hA' hB initial t
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, N, hN, ?_, fun x => ?_⟩
  · rw [hNv, hA'v]
    have hvol := hA.volume_le_three_mul_size.trans (Nat.mul_le_mul_left 3 hAs)
    calc
      _ ≤ t * (3 * s) + B.volume := Nat.add_le_add_right (Nat.mul_le_mul_left t hvol) _
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm t 3]
  · rw [hNx, hscan]

end Cslib.Circuits.Frontier.Compiler
