/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PowerSubstitution
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Realizing a prescribed batch of tensors

A small batched realization can be repeated to cover a prescribed number of queries.
Attach unary pins to the unused rows and give those rows an input of weight one. The pins
leave each original local table intact under a bijection of its ports. This is needed when
the allowed tables at vertices of large arity are specified separately from the arity bound.

The construction uses the fixed-batch step of [OpenAI2026MatrixExponentNineFourths] in the
released companion at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
`OAI.LinearAlgebra.MatrixExponent.Diagonal.Broadcast`, theorem `repeat_trim`.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R I J V E : Type*} [CommSemiring R] [Finite I] [Finite J] [Finite V] [Finite E]
  (N : OpenBitNetwork R (I ⊕ J) V E) (fill : J → Bool)

/-- Fix the right exterior bits by adding one unary pin per bit. Each old tensor keeps
its arguments, with the old exterior bits supplied by the new internal wires. -/
private def attachPins : OpenBitNetwork R I (V ⊕ J) (E ⊕ J) where
  src := Sum.elim (Sum.inl ∘ N.src) (fun j => .inl (N.site (.inr j)))
  tgt := Sum.elim (Sum.inl ∘ N.tgt) Sum.inr
  site i := .inl (N.site (.inl i))
  tensor v α x := v.elim (fun v =>
    N.tensor v (α ∘ Sum.inl) (Sum.elim x (α ∘ Sum.inr)))
    (fun j => if α (.inr j) = fill j then 1 else 0)
  tensor_congr v α β h := by
    cases v with
    | inl v =>
      funext x
      simp only [Sum.elim_inl]
      rw [N.tensor_congr v (α ∘ Sum.inl) (β ∘ Sum.inl) (fun e he =>
        h (.inl e) (he.imp (congrArg Sum.inl) (congrArg Sum.inl)))]
      apply N.exterior_congr
      rintro (i | j) hj
      · rfl
      · exact h (.inr j) (.inl (congrArg Sum.inl hj))
    | inr j => simp only [Sum.elim_inr, h (.inr j) (.inr rfl)]
  exterior_congr v α x y h := by
    cases v with
    | inl v =>
      apply N.exterior_congr
      rintro (i | j) he
      · exact h i (congrArg Sum.inl he)
      · rfl
    | inr j => rfl

/-- An old exterior port at a pinned bit becomes the source port of its pin wire.
All other ports of old vertices keep their names and sides. -/
private def attachPinsPortEquiv (v : V) : N.Port v ≃ (N.attachPins fill).Port (.inl v) where
  toFun
    | ⟨.inl (.inl e), h⟩ => ⟨.inl (.inl (.inl e)), congrArg Sum.inl h⟩
    | ⟨.inl (.inr e), h⟩ => ⟨.inl (.inr (.inl e)), congrArg Sum.inl h⟩
    | ⟨.inr (.inl i), h⟩ => ⟨.inr i, congrArg Sum.inl h⟩
    | ⟨.inr (.inr j), h⟩ => ⟨.inl (.inl (.inr j)), congrArg Sum.inl h⟩
  invFun
    | ⟨.inl (.inl (.inl e)), h⟩ => ⟨.inl (.inl e), Sum.inl.inj h⟩
    | ⟨.inl (.inl (.inr j)), h⟩ => ⟨.inr (.inr j), Sum.inl.inj h⟩
    | ⟨.inl (.inr (.inl e)), h⟩ => ⟨.inl (.inr e), Sum.inl.inj h⟩
    | ⟨.inl (.inr (.inr j)), h⟩ => by
      change Sum.inr j = Sum.inl v at h
      cases h
    | ⟨.inr i, h⟩ => ⟨.inr (.inl i), Sum.inl.inj h⟩
  left_inv := by rintro ⟨(e | e) | (i | j), h⟩ <;> rfl
  right_inv := by
    rintro ⟨((e | j) | (e | j)) | i, h⟩
    · rfl
    · rfl
    · rfl
    · change Sum.inr j = Sum.inl v at h
      cases h
    · rfl

open scoped Classical in
/-- The normalized table at an old vertex is unchanged under the port relabelling.
This covers loops as well as arguments on different wires. -/
private theorem portTable_attachPins (v : V)
    (x : (N.attachPins fill).Port (.inl v) → Bool) :
    (N.attachPins fill).portTable (.inl v) x =
      N.portTable v (x ∘ N.attachPinsPortEquiv fill v) := by
  classical
  unfold portTable
  change N.tensor v _ _ = N.tensor v _ _
  refine congrArg₂ (N.tensor v) ?_ ?_
  · funext e
    by_cases hs : N.src e = v
    · simp only [attachPins, ne_eq, Function.comp_apply, Sum.elim_inl, hs, ↓reduceDIte,
        attachPinsPortEquiv, Sum.elim_inr, id_eq]
      rfl
    · by_cases ht : N.tgt e = v
      · simp only [attachPins, ne_eq, Function.comp_apply, Sum.elim_inl, Sum.inl.injEq, hs,
          ↓reduceDIte, ht, attachPinsPortEquiv, Sum.elim_inr, id_eq]
        rfl
      · simp [hs, ht, attachPins]
  · funext i
    rcases i with i | j
    · by_cases hi : N.site (.inl i) = v
      · simp only [attachPins, Sum.inl.injEq, ne_eq, Sum.elim_inl, hi, ↓reduceDIte,
          attachPinsPortEquiv, Sum.elim_inr, Function.comp_apply, id_eq]
        rfl
      · simp [hi, attachPins]
    · by_cases hj : N.site (.inr j) = v
      · simp only [attachPins, Sum.inl.injEq, ne_eq, Sum.elim_inr, Function.comp_apply, hj,
          ↓reduceDIte, attachPinsPortEquiv, Sum.elim_inl, id_eq]
        rfl
      · simp [hj, attachPins]

private def pinPortEquiv (j : J) : (N.attachPins fill).Port (.inr j) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.inl (.inr (.inr j)), rfl⟩
  left_inv := by
    rintro ⟨((e | j') | (e | j')) | i, h⟩
    · change Sum.inl (N.src e) = Sum.inr j at h
      cases h
    · change Sum.inl (N.site (.inr j')) = Sum.inr j at h
      cases h
    · change Sum.inl (N.tgt e) = Sum.inr j at h
      cases h
    · have he : j' = j := Sum.inr.inj h
      subst j'
      rfl
    · change Sum.inl (N.site (.inl i)) = Sum.inr j at h
      cases h
  right_inv u := by cases u; rfl

/-- Adding pins preserves a positive arity bound. Old vertices keep their arity and every
new vertex has exactly one port. -/
private theorem ArityLE.attachPins {u : ℕ} (hN : N.ArityLE u) (hu : 1 ≤ u) :
    (N.attachPins fill).ArityLE u := by
  rintro (v | j)
  · rw [← Nat.card_congr (N.attachPinsPortEquiv fill v)]
    exact hN v
  · rw [Nat.card_congr (N.pinPortEquiv fill j), Nat.card_unique]
    exact hu

/-- The original exposed bit becomes an internal wire and one unary vertex is added. -/
private theorem volume_attachPins : (N.attachPins fill).volume = N.volume + Nat.card J := by
  simp only [volume, Nat.card_sum]
  omega

/-- Summing the pin factors selects the specified assignment to the fixed bits. -/
private theorem contraction_attachPins [Fintype V] [Fintype E] [Fintype J]
    [DecidableEq E] [DecidableEq J]
    (x : I → Bool) :
    (N.attachPins fill).contraction x = N.contraction (Sum.elim x fill) := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply]
  rw [← (Equiv.sumArrowEquivProdArrow E J Bool).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  have product (γ : J → Bool) :
      (∏ v, (N.attachPins fill).tensor v
        ((Equiv.sumArrowEquivProdArrow E J Bool).symm (α, γ)) x) =
        (∏ v, N.tensor v α (Sum.elim x γ)) *
          ∏ j, if γ j = fill j then 1 else 0 := by
    rw [Fintype.prod_sum_type]
    rfl
  simp_rw [product, Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

universe uType

open scoped Classical in
/-- A realization of a small power gives a realization of a prescribed power. Repeat the
network until there are enough copies and pin the surplus copies at an input of weight one.
The vertex equivalence separates all the repeated original vertices from the added pins.
Each repeated vertex keeps its whole local table under a port bijection. Each pin has one port. -/
theorem exists_repeatAndTrim {R : Type*} {I V E : Type uType} [CommSemiring R] [Finite I]
    [Fintype V] [Fintype E] [DecidableEq E] {d e u C W : ℕ}
    (N : OpenBitNetwork R (Fin d × I) V E) (hN : N.ArityLE u)
    (hd : 0 < d) (he : d ≤ 2 * e) (hI : Nat.card I ≤ W) (hsize : N.volume ≤ C * W * d)
    (f : (I → Bool) → R) (pad : I → Bool) (hpad : f pad = 1)
    (hval : ∀ x, N.contraction x = ∏ i : Fin d, f (fun j => x (i, j))) :
    let r := e ⌈/⌉ d
    ∃ (V' E' : Type uType) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork R (Fin e × I) V' E')
      (vertices : (Fin r × V) ⊕ (Fin (r * d - e) × I) ≃ V'),
      M.ArityLE (max u 1) ∧ M.volume ≤ (3 * C + 3) * W * e ∧
        (∀ t v, ∃ ports : N.Port v ≃ M.Port (vertices (.inl (t, v))),
          ∀ z, M.portTable (vertices (.inl (t, v))) z = N.portTable v (z ∘ ports)) ∧
        (∀ p, ∃ port : M.Port (vertices (.inr p)),
          Nat.card (M.Port (vertices (.inr p))) = 1 ∧
            ∀ z, M.portTable (vertices (.inr p)) z = if z port = pad p.2 then 1 else 0) ∧
        ∀ x, M.contraction x = ∏ i : Fin e, f (fun j => x (i, j)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  intro r
  let k := r * d
  have coverage : e ≤ k := Nat.le_ceilDiv_mul hd
  have overshoot : k < e + d := Nat.ceilDiv_mul_lt hd
  have hcapacity : k ≤ 3 * e := by omega
  let lanes : Fin e ⊕ Fin (k - e) ≃ Fin r × Fin d :=
    finSumFinEquiv.trans ((finCongr (Nat.add_sub_of_le coverage)).trans finProdFinEquiv.symm)
  let legs : (Fin e × I) ⊕ (Fin (k - e) × I) ≃ Fin r × (Fin d × I) :=
    (Equiv.sumProdDistrib (Fin e) (Fin (k - e)) I).symm.trans
      ((lanes.prodCongr (Equiv.refl I)).trans (Equiv.prodAssoc (Fin r) (Fin d) I))
  let A := N.power (Fin r)
  let B := A.relabelExterior legs
  let pin : Fin (k - e) × I → Bool := fun p => pad p.2
  let M := B.attachPins pin
  have hB : B.ArityLE u := ArityLE.relabelExterior A legs (hN.power (T := Fin r))
  have ha : M.ArityLE (max u 1) :=
    ArityLE.attachPins B pin (fun v => (hB v).trans (le_max_left u 1)) (le_max_right u 1)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, Equiv.refl _, ha,
    ?_, ?_, ?_, fun x => ?_⟩
  · have hm : M.volume = r * N.volume + (k - e) * Nat.card I := by
      simp only [M, B, A, volume_attachPins, volume_relabelExterior, volume_power, Nat.card_fin,
        Nat.card_prod]
    rw [hm]
    calc
      _ ≤ r * (C * W * d) + k * W :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hsize)
          (Nat.mul_le_mul (Nat.sub_le _ _) hI)
      _ = (C + 1) * W * k := by dsimp [k]; ring
      _ ≤ (C + 1) * W * (3 * e) := Nat.mul_le_mul_left _ hcapacity
      _ = _ := by ring
  · intro t v
    let p₁ := A.relabelExteriorPortEquiv legs (t, v)
    let p₂ := B.attachPinsPortEquiv pin (t, v)
    refine ⟨(N.powerPortEquiv t v).trans (p₁.symm.trans p₂), fun z => ?_⟩
    let zA := z ∘ p₂ ∘ p₁.symm
    have hz : zA ∘ p₁ = z ∘ p₂ := by
      funext a
      exact congrArg (z ∘ p₂) (p₁.symm_apply_apply a)
    calc
      _ = B.portTable (t, v) (z ∘ p₂) := B.portTable_attachPins pin (t, v) z
      _ = A.portTable (t, v) zA := by
        rw [← hz]
        exact A.portTable_relabelExterior legs (t, v) zA
      _ = N.portTable v (zA ∘ N.powerPortEquiv t v) := N.portTable_power t v zA
      _ = _ := rfl
  · intro p
    refine ⟨⟨.inl (.inr (.inr p)), rfl⟩,
      (Nat.card_congr (B.pinPortEquiv pin p)).trans Nat.card_unique, fun z => ?_⟩
    simp only [portTable, attachPins, Equiv.refl_apply, reduceCtorEq, ↓reduceDIte,
      Sum.elim_inr, Sum.inr.injEq, M, pin]
    rfl
  · have hM : M.contraction x = A.contraction (Sum.elim x pin ∘ legs.symm) :=
      (B.contraction_attachPins pin x).trans (A.contraction_relabelExterior legs _)
    rw [hM, show A = N.power (Fin r) from rfl, contraction_power]
    simp_rw [hval]
    let factor (p : Fin r × Fin d) : R :=
      f (fun i => (Sum.elim x pin ∘ legs.symm) (p.1, p.2, i))
    calc
      _ = ∏ p : Fin r × Fin d, factor p := (Fintype.prod_prod_type factor).symm
      _ = ∏ p : Fin e ⊕ Fin (k - e), factor (lanes p) :=
        (Fintype.prod_equiv lanes _ _ fun _ => rfl).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        have hleft (p : Fin e) : factor (lanes (.inl p)) = f (fun i => x (p, i)) := by
          simp [factor, legs, Function.comp_def, Equiv.symm_apply_apply]
        have hright (p : Fin (k - e)) : factor (lanes (.inr p)) = 1 := by
          simpa [factor, legs, pin, Function.comp_def, Equiv.symm_apply_apply] using hpad
        simp_rw [hleft, hright]
        simp only [Finset.prod_const_one, mul_one]

end Cslib.Circuits.Frontier.OpenBitNetwork
