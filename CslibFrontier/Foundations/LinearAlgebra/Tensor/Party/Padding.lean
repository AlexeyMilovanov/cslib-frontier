/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Padding
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum

/-!
# Extending additive spectral points to new parties

A tensor `s` over the parties `I` sits among the tensors over `I ⊕ U` as `push Sum.inl s`, with
trivial legs at the new parties `U`. A restriction of a tensor `A` over `I ⊕ U` to `push Sum.inl s`
closes each new leg of `A` with a covector: `push Sum.inl s ≤ A` exactly when `s` is a restriction
of the *closure* `A.close v` for some covectors `v` (`Cslib.PartyTensor.push_inl_le_iff`). On
classes under mutual restriction, `push Sum.inl` is therefore a padding in the sense of
`Cslib.SemiringSpectrum.Padding` (`Cslib.PartyTensor.padding_pushInl`), and the abstract price
extension theorem applies.

Let `F` be an additive spectral point over `I`, over a field. Then an additive spectral point `G`
over `I ⊕ U` with `G (push Sum.inl s) = F s` for every `s` and with prescribed bounds
`G (X i) ≤ p i` exists if and only if the bounds pass the *product tests*: `F s ≤ ∏ k, p (w k)`
whenever `push Sum.inl s` is a restriction of `∏ k, X (w k)`
(`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff`). The *assisted cost*
`F.assisted A` is the supremum of `F s ^ (1 / m)` over `m > 0` and the restrictions
`push Sum.inl s ≤ A ^ m`; it is the least value at `A` of an extension of `F`
(`Cslib.PartyTensor.AdditiveSpectralPoint.isLeast_assisted`), so the product tests can be run on
assisted costs (`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff_assisted`).

`Cslib.PartyTensor.SpectralPoint.exists_extend` and
`Cslib.PartyTensor.SpectralPoint.exists_extend_keep` extend (not necessarily additive) spectral
points along `push Sum.inl`, keeping the value at one tensor and bounding the extension above;
here the extension is additive, keeps every value on the old parties, and the bounds are decided
exactly.

## Main definitions

* `Cslib.PartyTensor.close`: the closure of the new legs by covectors.
* `Cslib.PartyTensor.pushInl`: `push Sum.inl` on classes under mutual restriction.
* `Cslib.PartyTensor.AdditiveSpectralPoint.assisted`: the assisted cost.

## Main results

* `Cslib.PartyTensor.push_inl_le_iff`: restrictions to tensors with trivial new legs.
* `Cslib.PartyTensor.padding_pushInl`: `push Sum.inl` is a padding.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff`: the extension test by products.
* `Cslib.PartyTensor.AdditiveSpectralPoint.isLeast_assisted`,
  `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff_assisted`: assisted costs.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_of_slack`: finite tests with slack
  suffice.

## References

* [OpenAI2026MatrixExponentNineFourths], §5.2, Equation (5.3) and Theorem 5.1, p. 16 (the
  ordinary case, in exponentiated form)
* [OpenAI2026EuclideanSpectrum], §3.1, p. 11 (extensions keeping the values on tensors with
  trivial legs at the new party)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Spectral.Rank` (padding and closing, with another
  representation of tensors) and `OAI.LinearAlgebra.MatrixExponent.Prices.Tensor`
-/

public section

namespace Cslib.PartyTensor

open scoped NNReal

section Closure

variable {K : Type*} [CommSemiring K] {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  [DecidableEq U]

/-! ### Closing the new legs -/

/-- The *closure* of a tensor `A` over `I ⊕ U` by covectors `v u` on the legs of the new parties
`u : U`: the tensor over `I` with the legs of `A` at `I` whose entry at `x` is the sum, over the
index tuples `y` of the new parties, of `∏ u, v u (y u)` times the entry of `A` at `x` and `y`. -/
@[expose] def close (A : PartyTensor K (I ⊕ U)) (v : ∀ u, A.Index (.inr u) → K) :
    PartyTensor K I where
  Index i := A.Index (.inl i)
  entry x := ∑ y : ∀ u, A.Index (.inr u),
    (∏ u, v u (y u)) * A.entry ((Equiv.sumPiEquivProdPi A.Index).symm (x, y))

omit [Fintype I] [DecidableEq I] in
theorem close_entry (A : PartyTensor K (I ⊕ U)) (v : ∀ u, A.Index (.inr u) → K)
    (x : ∀ i, (A.close v).Index i) :
    (A.close v).entry x = ∑ y : ∀ u, A.Index (.inr u),
      (∏ u, v u (y u)) * A.entry ((Equiv.sumPiEquivProdPi A.Index).symm (x, y)) :=
  rfl

/-- Local maps on the legs of `I ⊕ U` act first on the legs of `U`, then on those of `I`. -/
private theorem LocalMap.eval_sum_type {α β : I ⊕ U → Type} [∀ q, Fintype (β q)]
    (L : LocalMap K β α) (f : (∀ q, β q) → K) (x : ∀ q, α q) :
    L.eval f x = LocalMap.eval (X := fun i => β (.inl i)) (Y := fun i => α (.inl i))
      ⟨fun i => L.matrix (.inl i)⟩
      (fun y => LocalMap.eval (X := fun u => β (.inr u)) (Y := fun u => α (.inr u))
        ⟨fun u => L.matrix (.inr u)⟩
        (fun z => f ((Equiv.sumPiEquivProdPi β).symm (y, z))) fun u => x (.inr u))
      fun i => x (.inl i) := by
  simp only [LocalMap.eval, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumPiEquivProdPi β) _ _ fun y => ?_
  rw [Prod.mk.eta, Equiv.symm_apply_apply, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- The tensor `t` with one-dimensional legs at the new parties `U`. -/
private def pad (U : Type) (t : PartyTensor K I) : PartyTensor K (I ⊕ U) where
  Index := Sum.elim t.Index fun _ => Unit
  fintype q := match q with
    | .inl i => inferInstanceAs (Fintype (t.Index i))
    | .inr _ => inferInstanceAs (Fintype Unit)
  decEq q := match q with
    | .inl i => inferInstanceAs (DecidableEq (t.Index i))
    | .inr _ => inferInstanceAs (DecidableEq Unit)
  entry x := t.entry fun i => x (.inl i)

/-- An index tuple of `pad U t` from one of `t`. -/
private def padIndex {t : PartyTensor K I} (x : ∀ i, t.Index i) : ∀ q, (pad U t).Index q
  | .inl i => x i
  | .inr _ => ()

omit [CommSemiring K] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] in
private theorem padIndex_eq {t : PartyTensor K I} (x : ∀ q, (pad U t).Index q) :
    padIndex (U := U) (fun i => x (.inl i)) = x :=
  funext fun q => by cases q <;> rfl

/-- The padded tensor is the push-forward along `Sum.inl`. -/
private theorem antisymmRel_pad (t : PartyTensor K I) :
    AntisymmRel (· ≤ ·) (pad U t) (push Sum.inl t) := by
  constructor
  · refine le_of_entry_eq (fun q => match q with
      | .inl _ => fun a j => (Sum.inl_injective j.property).symm ▸ a
      | .inr _ => fun _ j => (Sum.inl_ne_inr j.property).elim) fun x => ?_
    rfl
  · refine le_of_entry_eq (fun q => match q with
      | .inl i => fun b => b ⟨i, rfl⟩
      | .inr _ => fun _ => ()) fun x => ?_
    rfl

/-- Restrictions to a padded tensor close the new legs with covectors. -/
private theorem pad_le_iff {s : PartyTensor K I} {A : PartyTensor K (I ⊕ U)} :
    pad U s ≤ A ↔ ∃ v, s ≤ A.close v := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun u => L.matrix (.inr u) (), ⟨fun i => L.matrix (.inl i)⟩, funext fun x => ?_⟩
    exact (LocalMap.eval_sum_type L A.entry (padIndex x)).symm.trans (congrFun hL _)
  · rintro ⟨v, L, hL⟩
    refine ⟨⟨fun q => match q with
      | .inl i => L.matrix i
      | .inr u => Matrix.of fun _ => v u⟩, funext fun x => ?_⟩
    rw [LocalMap.eval_sum_type]
    exact congrFun hL (fun i => x (.inl i))

/-- Restrictions to `push Sum.inl s` close the new legs with covectors: `push Sum.inl s ≤ A`
exactly when `s` is a restriction of a closure of `A`. -/
theorem push_inl_le_iff {s : PartyTensor K I} {A : PartyTensor K (I ⊕ U)} :
    push Sum.inl s ≤ A ↔ ∃ v, s ≤ A.close v := by
  rw [← pad_le_iff]
  exact ⟨(antisymmRel_pad s).1.trans, (antisymmRel_pad s).2.trans⟩

omit [Fintype I] [DecidableEq I] in
private theorem close_pad_entry (t : PartyTensor K I) (v : ∀ u, (pad U t).Index (.inr u) → K)
    (x : ∀ i, ((pad U t).close v).Index i) :
    ((pad U t).close v).entry x = (∏ u, v u ()) * t.entry x :=
  haveI : Unique (∀ u, (pad U t).Index (.inr u)) := inferInstanceAs (Unique (U → Unit))
  Fintype.sum_unique _

variable [Nonempty I]

private theorem pad_le_pad_iff {s t : PartyTensor K I} : pad U s ≤ pad U t ↔ s ≤ t := by
  rw [pad_le_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine hv.trans (le_of_map (fun i _ => if i = Classical.arbitrary I then ∏ u, v u () else 1)
      (fun _ a => a) fun x => (close_pad_entry t v x).trans ?_)
    rw [Finset.prod_ite_eq']
    simp
  · intro h
    refine ⟨fun _ _ => 1, h.trans (le_of_entry_eq (fun _ a => a) fun x => ?_)⟩
    exact ((close_pad_entry t _ x).trans (by simp)).symm

omit [Nonempty I] in
private theorem antisymmRel_pad_mul (s t : PartyTensor K I) :
    AntisymmRel (· ≤ ·) (pad U (s * t)) (pad U s * pad U t) := by
  constructor
  · refine le_of_entry_eq (fun q => match q with
      | .inl _ => fun a => a
      | .inr _ => fun _ => ((), ())) fun x => ?_
    rfl
  · refine le_of_entry_eq (fun q => match q with
      | .inl _ => fun a => a
      | .inr _ => fun _ => ()) fun x => ?_
    rfl

omit [Nonempty I] in
private theorem antisymmRel_pad_one :
    AntisymmRel (· ≤ ·) (pad U (1 : PartyTensor K I)) 1 := by
  constructor
  · exact le_of_entry_eq (fun _ _ => ()) fun _ => rfl
  · refine le_of_entry_eq (fun q => match q with
      | .inl _ => fun _ => ()
      | .inr _ => fun _ => ()) fun x => ?_
    rfl

private theorem pad_directSum_le (s t : PartyTensor K I) :
    pad U (s.directSum t) ≤ (pad U s).directSum (pad U t) := by
  obtain ⟨v, w, h, hv, hw⟩ := le_directSum_iff_exists_add.1 (le_refl (s.directSum t))
  exact le_directSum_iff_exists_add.2 ⟨fun x => v fun i => x (.inl i),
    fun x => w fun i => x (.inl i), fun x => h _, pad_le_pad_iff.2 hv, pad_le_pad_iff.2 hw⟩

omit [Nonempty I] in
private theorem exists_of_pad_le_directSum {s : PartyTensor K I} {x y : PartyTensor K (I ⊕ U)}
    (h : pad U s ≤ x.directSum y) :
    ∃ a b, pad U a ≤ x ∧ pad U b ≤ y ∧ s ≤ a.directSum b := by
  obtain ⟨v, w, hvw, hv, hw⟩ := le_directSum_iff_exists_add.1 h
  have key (v : (∀ q, (pad U s).Index q) → K) :
      pad U (s.withEntry fun z => v (padIndex z)) ≤ (pad U s).withEntry v :=
    le_of_entry_eq (s := pad U (s.withEntry fun z => v (padIndex z)))
      (t := (pad U s).withEntry v) (fun _ c => c) fun z => congrArg v (padIndex_eq z)
  exact ⟨_, _, (key v).trans hv, (key w).trans hw,
    le_directSum_iff_exists_add.2 ⟨_, _, fun z => hvw (padIndex z), le_rfl, le_rfl⟩⟩

omit [Nonempty I] in
private theorem close_pad_mul_le (a : PartyTensor K I) (x : PartyTensor K (I ⊕ U))
    (v : ∀ u, (pad U a * x).Index (.inr u) → K) :
    (pad U a * x).close v ≤ a * x.close fun u y => v u ((), y) := by
  refine le_of_entry_eq (fun _ c => c) fun y => ?_
  change ∑ z, _ = a.entry (fun i => (y i).1) * ∑ z, _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.punitProd _) _ _ fun z => ?_
  have hx : (fun q => ((Equiv.sumPiEquivProdPi (pad U a * x).Index).symm (y, z) q).2) =
      (Equiv.sumPiEquivProdPi x.Index).symm (fun i => (y i).2, fun u => (z u).2) :=
    funext fun q => by cases q <;> rfl
  change (∏ u, v u (z u)) * (a.entry (fun i => (y i).1) *
    x.entry (fun q => ((Equiv.sumPiEquivProdPi (pad U a * x).Index).symm (y, z) q).2)) = _
  rw [hx, mul_left_comm]
  rfl

/-! ### The padding on classes -/

/-- `push Sum.inl` on classes of tensors under mutual restriction: the class of a tensor over
`I` among the classes over `I ⊕ U`. -/
@[expose] def pushInl (U : Type) [Fintype U] [DecidableEq U] :
    Antisymmetrization (PartyTensor K I) (· ≤ ·) →
      Antisymmetrization (PartyTensor K (I ⊕ U)) (· ≤ ·) :=
  Quotient.map (push Sum.inl) fun _ _ h => ⟨push_le_push _ h.1, push_le_push _ h.2⟩

omit [Nonempty I] in
theorem pushInl_toAntisymmetrization (t : PartyTensor K I) :
    pushInl U (toAntisymmetrization (· ≤ ·) t) = toAntisymmetrization (· ≤ ·) (push Sum.inl t) :=
  rfl

omit [Nonempty I] in
private theorem pushInl_eq (t : PartyTensor K I) :
    pushInl U (toAntisymmetrization (· ≤ ·) t) = toAntisymmetrization (· ≤ ·) (pad U t) :=
  ((toAntisymmetrization_eq _ _ _).2 (antisymmRel_pad t)).symm

/-- `push Sum.inl` is a padding of the restriction semirings: on classes it preserves `0`, `1`,
products and the order in both directions, it is subadditive, and restrictions of padded classes
to sums and to products with a padded factor split. -/
theorem padding_pushInl : SemiringSpectrum.Padding (pushInl (K := K) (I := I) U) where
  apply_zero := by
    change pushInl U (toAntisymmetrization (· ≤ ·) (0 : PartyTensor K I)) =
      toAntisymmetrization (· ≤ ·) (0 : PartyTensor K (I ⊕ U))
    rw [pushInl_eq]
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_zero_of_entry_eq_zero fun _ => rfl)
  apply_one := by
    rw [← toAntisymmetrization_one, pushInl_eq]
    exact (toAntisymmetrization_eq _ _ _).2 antisymmRel_pad_one
  le_iff s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    rw [pushInl_eq, pushInl_eq, toAntisymmetrization_le_toAntisymmetrization_iff,
      toAntisymmetrization_le_toAntisymmetrization_iff]
    exact pad_le_pad_iff
  apply_mul s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    rw [← toAntisymmetrization_mul, pushInl_eq, pushInl_eq, pushInl_eq,
      ← toAntisymmetrization_mul]
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_pad_mul _ _)
  apply_add_le s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    rw [← toAntisymmetrization_directSum, pushInl_eq, pushInl_eq, pushInl_eq,
      ← toAntisymmetrization_directSum]
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (pad_directSum_le _ _)
  exists_of_le_add {s x y} h := by
    induction s using Antisymmetrization.ind
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    rw [pushInl_eq, ← toAntisymmetrization_directSum,
      toAntisymmetrization_le_toAntisymmetrization_iff] at h
    obtain ⟨a, b, ha, hb, hab⟩ := exists_of_pad_le_directSum h
    refine ⟨toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b, ?_, ?_, ?_⟩
    · rw [pushInl_eq]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 ha
    · rw [pushInl_eq]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hb
    · rw [← toAntisymmetrization_directSum]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hab
  exists_of_le_mul {s a x} h := by
    induction s using Antisymmetrization.ind
    induction a using Antisymmetrization.ind with | _ a
    induction x using Antisymmetrization.ind with | _ x
    rw [pushInl_eq, pushInl_eq, ← toAntisymmetrization_mul,
      toAntisymmetrization_le_toAntisymmetrization_iff, pad_le_iff] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨toAntisymmetrization (· ≤ ·) (x.close fun u y => v u ((), y)), ?_, ?_⟩
    · rw [pushInl_eq]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (pad_le_iff.2 ⟨_, le_rfl⟩)
    · rw [← toAntisymmetrization_mul]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (hv.trans (close_pad_mul_le _ _ _))

end Closure

/-! ### Extending additive spectral points -/

namespace AdditiveSpectralPoint

variable {K : Type*} [Field K] {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
  [DecidableEq U] [Nonempty I]

/-- The extensions of `F` along `push Sum.inl`, as ring homomorphisms on classes. -/
private theorem extends_iff (G : AdditiveSpectralPoint K (I ⊕ U)) (F : AdditiveSpectralPoint K I) :
    (∀ s, G (push Sum.inl s) = F s) ↔ ∀ s, G.toRingHom (pushInl U s) = F.toRingHom s :=
  ⟨fun h s => by
    induction s using Antisymmetrization.ind
    exact h _, fun h s => h (toAntisymmetrization (· ≤ ·) s)⟩

private theorem apply_prod {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (G : AdditiveSpectralPoint K J) {n : ℕ} (b : Fin n → PartyTensor K J) :
    G (prod b) = ∏ k, G (b k) := by
  rw [apply_eq, toAntisymmetrization_prod, _root_.map_prod]

/-- The product tests by lists of classes are the product tests by finite families of tensors. -/
private theorem tests_iff (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∀ w : List ι, ∀ s, pushInl U s ≤ (w.map fun i => toAntisymmetrization (· ≤ ·) (X i)).prod →
      F.toRingHom s ≤ (w.map p).prod) ↔
    ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      push Sum.inl s ≤ prod (fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
  have key (n : ℕ) (w : Fin n → ι) :
      ((List.ofFn w).map fun i => toAntisymmetrization (· ≤ ·) (X i)).prod =
        toAntisymmetrization (· ≤ ·) (prod fun k => X (w k)) := by
    rw [List.map_ofFn, List.prod_ofFn, toAntisymmetrization_prod]
    rfl
  have keyp (n : ℕ) (w : Fin n → ι) : ((List.ofFn w).map p).prod = ∏ k, p (w k) := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  constructor
  · intro h n w s hs
    have hl := h (List.ofFn w) (toAntisymmetrization (· ≤ ·) s) (by
      rw [key]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hs)
    rwa [keyp] at hl
  · intro h l s hs
    induction s using Antisymmetrization.ind with | _ s
    obtain ⟨n, w, rfl⟩ : ∃ (n : ℕ) (w : Fin n → ι), List.ofFn w = l := ⟨_, _, List.ofFn_get l⟩
    rw [key] at hs
    rw [keyp]
    exact h n w s (toAntisymmetrization_le_toAntisymmetrization_iff.1 hs)

/-- **The price extension test** [OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16,
the ordinary case in exponentiated form].
Let `F` be an additive spectral point over the parties `I`, over a field. An additive spectral
point `G` over `I ⊕ U` with `G (push Sum.inl s) = F s` for every tensor `s` over `I` and with
`G (X i) ≤ p i` for every `i` exists if and only if `F s ≤ ∏ k, p (w k)` whenever
`push Sum.inl s` is a restriction of a product `∏ k, X (w k)` of finitely many of the `X i`,
repetitions allowed. -/
theorem exists_extension_iff (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      push Sum.inl s ≤ prod (fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
  rw [← tests_iff, ← (padding_pushInl (U := U)).extension_iff zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone']
  exact ⟨fun ⟨G, he, hb⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩,
    fun ⟨g, hg, he, hb⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩⟩

variable (U) in
/-- Every additive spectral point extends to new parties
[OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16, with no bounds]. -/
theorem exists_extension (F : AdditiveSpectralPoint K I) :
    ∃ G : AdditiveSpectralPoint K (I ⊕ U), ∀ s, G (push Sum.inl s) = F s := by
  obtain ⟨g, hg, he⟩ := (padding_pushInl (K := K) (I := I) (U := U)).exists_extension
    zero_le_antisymmetrization (fun _ => one_le_antisymmetrization)
    exists_antisymmetrization_le_natCast F.toRingHom F.monotone'
  exact ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he⟩

/-- **Finite tests with slack suffice.** If for every finite set `L` of indices and every
`ε > 0` some extension of `F` has `G (X i) ≤ p i + ε` for `i ∈ L`, then some extension of `F` has
`G (X i) ≤ p i` for every `i`. -/
theorem exists_extension_of_slack (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0)
    (h : ∀ (L : Finset ι) (ε : ℝ≥0), 0 < ε → ∃ G : AdditiveSpectralPoint K (I ⊕ U),
      (∀ s, G (push Sum.inl s) = F s) ∧ ∀ i ∈ L, G (X i) ≤ p i + ε) :
    ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i := by
  obtain ⟨g, hg, he, hb⟩ := (padding_pushInl (U := U)).exists_extension_of_slack
    zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' (fun i => toAntisymmetrization (· ≤ ·) (X i)) p fun L ε hε => by
      obtain ⟨G, he, hb⟩ := h L ε hε
      exact ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩
  exact ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩

/-! ### Assisted costs -/

/-- The *assisted cost* of a tensor `A` over `I ⊕ U` relative to `F`: the supremum of
`F s ^ (1 / m)` over `m > 0` and the tensors `s` over `I` with `push Sum.inl s ≤ A ^ m`
[OpenAI2026MatrixExponentNineFourths, §5.2, Equation (5.3), p. 16]. -/
noncomputable def assisted (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) : ℝ≥0 :=
  sSup {r | ∃ (m : ℕ) (s : PartyTensor K I), 0 < m ∧ push Sum.inl s ≤ A ^ m ∧
    r = F s ^ (m : ℝ)⁻¹}

private theorem assisted_eq (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) :
    F.assisted A =
      SemiringSpectrum.assisted (pushInl U) F.toRingHom (toAntisymmetrization (· ≤ ·) A) := by
  unfold assisted SemiringSpectrum.assisted
  congr 1
  ext r
  constructor
  · rintro ⟨m, s, hm, hs, rfl⟩
    refine ⟨m, toAntisymmetrization (· ≤ ·) s, hm, ?_, rfl⟩
    rw [pushInl_toAntisymmetrization, ← toAntisymmetrization_pow]
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2 hs
  · rintro ⟨m, s, hm, hs, rfl⟩
    induction s using Antisymmetrization.ind with | _ s
    rw [pushInl_toAntisymmetrization, ← toAntisymmetrization_pow,
      toAntisymmetrization_le_toAntisymmetrization_iff] at hs
    exact ⟨m, s, hm, hs, rfl⟩

/-- The assisted cost of `A` is the least value at `A` of an extension of `F` to new parties
[OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16]. -/
theorem isLeast_assisted (F : AdditiveSpectralPoint K I) (A : PartyTensor K (I ⊕ U)) :
    IsLeast {r | ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} (F.assisted A) := by
  have hset : {r | ∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} = {r | ∃ g : Antisymmetrization (PartyTensor K (I ⊕ U)) (· ≤ ·) →+* ℝ≥0,
        Monotone g ∧ (∀ s, g (pushInl U s) = F.toRingHom s) ∧
        g (toAntisymmetrization (· ≤ ·) A) = r} := by
    ext r
    exact ⟨fun ⟨G, he, hA⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hA⟩,
      fun ⟨g, hg, he, hA⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hA⟩⟩
  rw [hset, assisted_eq]
  exact (padding_pushInl (U := U)).isLeast_assisted zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' _

/-- The assisted cost of a tensor with trivial new legs is the value of `F`. -/
theorem assisted_push_inl (F : AdditiveSpectralPoint K I) (s : PartyTensor K I) :
    F.assisted (push Sum.inl s : PartyTensor K (I ⊕ U)) = F s := by
  rw [assisted_eq, ← pushInl_toAntisymmetrization]
  exact (padding_pushInl (U := U)).assisted_apply zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast F.toRingHom
    F.monotone' _

/-- **The price extension test by assisted costs** [OpenAI2026MatrixExponentNineFourths, §5.2,
Theorem 5.1, p. 16]: the bounds `G (X i) ≤ p i` are attained by one extension of `F` if and only
if the assisted cost of every finite product of the `X i` is at most the product of the bounds. -/
theorem exists_extension_iff_assisted (F : AdditiveSpectralPoint K I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : AdditiveSpectralPoint K (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι), F.assisted (prod fun k => X (w k)) ≤ ∏ k, p (w k) := by
  constructor
  · rintro ⟨G, he, hb⟩ n w
    refine ((F.isLeast_assisted _).2 ⟨G, he, rfl⟩).trans ?_
    rw [apply_prod]
    exact Finset.prod_le_prod fun k _ => hb (w k)
  · intro h
    refine (F.exists_extension_iff X p).2 fun n w s hs => ?_
    obtain ⟨G, he, hA⟩ := (F.isLeast_assisted (prod fun k => X (w k))).1
    rw [← he]
    exact (G.monotone hs).trans (hA.trans_le (h n w))

end AdditiveSpectralPoint

end Cslib.PartyTensor
