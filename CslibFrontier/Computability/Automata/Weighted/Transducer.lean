/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.Rat
public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Length-preserving weighted transducers, DFA embeddings, and average-preserving series

This module extends `Cslib.Automata.Weighted.Rep` with three reusable constructions from the
automata-theoretic treatment of digital images [CulikKari1997] (Handbook of Formal Languages,
Vol. 3, Ch. 10, pp. 599–616):

1. **Deterministic automata as weighted automata (`Rep.ofDA`):** embeds any finite-state
   `Cslib.Automata.DA.FinAcc` as a `{0, 1}`-valued linear representation over any semiring `F`,
   connecting bi-level automata images to weighted automata.
2. **Average-preserving series and representations (`Series.IsAveragePreserving`,
   `Rep.IsAveragePreserving`):** the division-free scaling condition
   `∑ a, f (w ++ [a]) = |Ω| * f w` and its eigenvector witness `∑ a, r.mu a *ᵥ r.gam = |Ω| • r.gam`
   ensuring consistency across subdivision levels.
3. **Length-preserving weighted finite transducers (WFTs):** represented directly as
   `Rep F (Σ × Γ) P` without introducing a parallel automaton structure. A WFT acts on series by
   summing `T(u, v) * f(u)` over equal-length input words `u`. We prove closure of
   WFA-realizable series under WFT application (`Rep.applyRep_series`), closure and
   compositionality under WFT composition (`Rep.compTransducer_series`,
   `Rep.applySeries_compTransducer`), and preservation of `Rep.IsAveragePreserving` under
   output-balanced transducers (`Rep.IsAveragePreserving.applyRep`).

## Main definitions

* `Cslib.Automata.Weighted.Rep.ofDA`: embed a finite-state `DA.FinAcc` into `Rep`.
* `Cslib.Automata.Weighted.Series.IsAveragePreserving`: division-free average-preserving series.
* `Cslib.Automata.Weighted.Rep.IsAveragePreserving`: eigenvector condition for an
  average-preserving linear representation.
* `Cslib.Automata.Weighted.Rep.applySeries`: action of a length-preserving WFT on a series.
* `Cslib.Automata.Weighted.Rep.applyRep`: product WFA realizing the WFT image of a WFA.
* `Cslib.Automata.Weighted.Rep.compTransducer`: composition of two length-preserving WFTs.
* `Cslib.Automata.Weighted.Rep.idTransducer`: single-state identity WFT.
* `Cslib.Automata.Weighted.Rep.IsOutputBalanced`: column-sum condition for WFTs preserving
  `Rep.IsAveragePreserving`.

## Main results

* `Cslib.Automata.Weighted.Rep.ofDA_series`: `Rep.ofDA M` realizes the `{0, 1}` indicator of
  `Acceptor.Accepts M`.
* `Cslib.Automata.Weighted.Series.IsAveragePreserving.sum_append_ofFn`: multi-level subdivision
  sum identity across arbitrary depth `d`.
* `Cslib.Automata.Weighted.Series.IsAveragePreserving.eq_of_eq_on_length`: uniqueness of coarser
  resolutions from a finer resolution over an integral domain with `(|Ω| : K) ≠ 0`.
* `Cslib.Automata.Weighted.Series.IsAveragePreserving.zero`, `add`, `smul`, `sum`, `shift`:
  closure of average-preserving series under linear combinations and left shifts.
* `Cslib.Automata.Weighted.Rep.IsAveragePreserving.series`,
  `Cslib.Automata.Weighted.Rep.IsAveragePreserving.of_tail`: every average-preserving WFA realizes
  an average-preserving series, and conversely any WFA whose state suffix series are all
  average-preserving is itself average-preserving.
* `Cslib.Automata.Weighted.Rep.applyRep_series`: WFA-realizable series are closed under
  length-preserving WFT transformations.
* `Cslib.Automata.Weighted.Rep.compTransducer_series`,
  `Cslib.Automata.Weighted.Rep.applySeries_compTransducer`: WFT composition semantics and operator
  compositionality.
* `Cslib.Automata.Weighted.Rep.IsAveragePreserving.applyRep`: output-balanced WFTs between
  same-size alphabets preserve `Rep.IsAveragePreserving`.

## References

* [K. Culik II and J. Kari, *Digital Images and Formal Languages*][CulikKari1997],
  Vol. 3, Ch. 10, pp. 599–616.
-/

public section

namespace Cslib.Automata.Weighted

open Finset Matrix

section OfDA

variable {F Ω Q : Type*} [Semiring F]

/-- Embed a deterministic finite acceptor `M` as a `{0, 1}`-valued linear representation
over `F`. -/
@[expose] def Rep.ofDA [DecidableEq Q] (M : DA.FinAcc Q Ω) [DecidablePred (· ∈ M.accept)] :
    Rep F Ω Q where
  lam q := if q = M.start then 1 else 0
  mu a := Matrix.of fun q q' => if M.tr q a = q' then 1 else 0
  gam q := if q ∈ M.accept then 1 else 0

/-- The suffix vector of `Rep.ofDA M` at state `q` is the `{0, 1}` acceptance indicator from `q`. -/
theorem Rep.ofDA_tail [Fintype Q] [DecidableEq Q] (M : DA.FinAcc Q Ω)
    [DecidablePred (· ∈ M.accept)] (w : List Ω) (q : Q) :
    (Rep.ofDA (F := F) M).tail w q = if M.mtr q w ∈ M.accept then 1 else 0 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, ih]
    simp only [Rep.ofDA, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rfl

/-- `Rep.ofDA M` realizes the `{0, 1}` indicator series of the language accepted by `M`. -/
theorem Rep.ofDA_series [Fintype Q] [DecidableEq Q] (M : DA.FinAcc Q Ω)
    [DecidablePred (· ∈ M.accept)] (w : List Ω) :
    (Rep.ofDA (F := F) M).series w = if Acceptor.Accepts M w then 1 else 0 := by
  rw [Rep.series]
  simp only [dotProduct, Rep.ofDA_tail]
  simp only [Rep.ofDA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

end OfDA

section AveragePreserving

variable {F Ω Q Q₁ Q₂ : Type*} [CommRing F]

/-- A series `f : List Ω → F` is *average-preserving* if summing `f` over all one-letter extensions
of any word `w` equals `|Ω| * f w`. Stated division-free so it applies over any commutative ring;
over a field with `(|Ω| : F) ≠ 0`, this is equivalent to `f w = |Ω|⁻¹ * ∑ a, f (w ++ [a])`
(`Series.isAveragePreserving_iff_inv_mul`). -/
@[expose] def Series.IsAveragePreserving [Fintype Ω] (f : Series F Ω) : Prop :=
  ∀ w : List Ω, ∑ a : Ω, f (w ++ [a]) = (Fintype.card Ω : F) * f w

/-- Over a field where `(|Ω| : F) ≠ 0`, `Series.IsAveragePreserving` is equivalent to each value
being the arithmetic average of its one-letter children. -/
theorem Series.isAveragePreserving_iff_inv_mul {K : Type*} [Field K] [Fintype Ω]
    [NeZero (Fintype.card Ω : K)] (f : Series K Ω) :
    f.IsAveragePreserving ↔
      ∀ w : List Ω, (Fintype.card Ω : K)⁻¹ * ∑ a : Ω, f (w ++ [a]) = f w := by
  have hne : (Fintype.card Ω : K) ≠ 0 := NeZero.ne _
  refine ⟨fun h w => by rw [h w, inv_mul_cancel_left₀ hne], fun h w => ?_⟩
  have hw := congrArg ((Fintype.card Ω : K) * ·) (h w)
  simpa [mul_inv_cancel_left₀ hne] using hw

/-- Multi-level consistency: for an average-preserving series, summing over all depth-`d`
extensions of `w` multiplies `f w` by `|Ω| ^ d`. -/
theorem Series.IsAveragePreserving.sum_append_ofFn [Fintype Ω] {f : Series F Ω}
    (hf : f.IsAveragePreserving) (w : List Ω) (d : ℕ) :
    ∑ v : Fin d → Ω, f (w ++ List.ofFn v) = (Fintype.card Ω : F) ^ d * f w := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Ω).symm _
      (fun p : Ω × (Fin d → Ω) => f ((w ++ [p.1]) ++ List.ofFn p.2))
      (fun u => by
        simp only [Fin.consEquiv_symm_apply, List.append_assoc, List.singleton_append]
        rw [List.ofFn_succ]; rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [ih]
    rw [← Finset.mul_sum, hf w, pow_succ']
    ring

/-- Uniqueness of coarser levels: over an integral domain with `(|Ω| : K) ≠ 0`, two
average-preserving series that agree on all words of length `k` agree on every word of length
`≤ k`. -/
theorem Series.IsAveragePreserving.eq_of_eq_on_length {K : Type*} [CommRing K] [IsDomain K]
    [Fintype Ω] [NeZero (Fintype.card Ω : K)] {f g : Series K Ω}
    (hf : f.IsAveragePreserving) (hg : g.IsAveragePreserving) {k : ℕ}
    (hk : ∀ u : List Ω, u.length = k → f u = g u) {w : List Ω} (hw : w.length ≤ k) :
    f w = g w := by
  have hpow : (Fintype.card Ω : K) ^ (k - w.length) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  apply mul_left_cancel₀ hpow
  rw [← hf.sum_append_ofFn w (k - w.length), ← hg.sum_append_ofFn w (k - w.length)]
  refine Finset.sum_congr rfl fun v _ => hk (w ++ List.ofFn v) ?_
  simp only [List.length_append, List.length_ofFn]
  omega

/-- The zero series is average-preserving. -/
theorem Series.IsAveragePreserving.zero [Fintype Ω] : (0 : Series F Ω).IsAveragePreserving := by
  intro w
  simp

/-- The sum of two average-preserving series is average-preserving. -/
theorem Series.IsAveragePreserving.add [Fintype Ω] {f g : Series F Ω}
    (hf : f.IsAveragePreserving) (hg : g.IsAveragePreserving) :
    (f + g).IsAveragePreserving := by
  intro w
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf w, hg w, mul_add]

/-- Any scalar multiple of an average-preserving series is average-preserving. -/
theorem Series.IsAveragePreserving.smul [Fintype Ω] (c : F) {f : Series F Ω}
    (hf : f.IsAveragePreserving) : (c • f).IsAveragePreserving := by
  intro w
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf w]
  ring

/-- Any finite sum of average-preserving series is average-preserving. -/
theorem Series.IsAveragePreserving.sum [Fintype Ω] {ι : Type*} (s : Finset ι)
    {f : ι → Series F Ω} (h : ∀ i ∈ s, (f i).IsAveragePreserving) :
    (∑ i ∈ s, f i).IsAveragePreserving := by
  intro w
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => h i hi w

/-- Left word shift preserves `Series.IsAveragePreserving`. -/
theorem Series.IsAveragePreserving.shift [Fintype Ω] (u : List Ω) {f : Series F Ω}
    (hf : f.IsAveragePreserving) : Series.IsAveragePreserving (fun w => f (u ++ w)) := by
  intro w
  simpa only [List.append_assoc] using hf (u ++ w)

/-- A linear representation `r` is *average-preserving* if its final vector `r.gam` is an
eigenvector of `∑ a, r.mu a` with eigenvalue `|Ω|` ([CulikKari1997]). -/
@[expose] def Rep.IsAveragePreserving [Fintype Ω] [Fintype Q] (r : Rep F Ω Q) : Prop :=
  ∑ a : Ω, r.mu a *ᵥ r.gam = (Fintype.card Ω : F) • r.gam

/-- Helper: suffix vectors of an average-preserving representation sum to `|Ω|` times the parent
suffix vector. -/
private theorem Rep.IsAveragePreserving.sum_tail_append_singleton [Fintype Ω] [Fintype Q]
    {r : Rep F Ω Q} (hr : r.IsAveragePreserving) (w : List Ω) :
    ∑ a : Ω, r.tail (w ++ [a]) = (Fintype.card Ω : F) • r.tail w := by
  induction w with
  | nil => simpa [Rep.tail, Rep.IsAveragePreserving] using hr
  | cons b w ih =>
    simp only [List.cons_append, Rep.tail, ← Matrix.mulVec_sum, ih, Matrix.mulVec_smul]

/-- Every average-preserving weighted finite automaton realizes an average-preserving series. -/
theorem Rep.IsAveragePreserving.series [Fintype Ω] [Fintype Q] {r : Rep F Ω Q}
    (hr : r.IsAveragePreserving) : r.series.IsAveragePreserving := by
  intro w
  simp only [Rep.series, ← dotProduct_sum, hr.sum_tail_append_singleton w, dotProduct_smul,
    smul_eq_mul]

/-- Conversely, a linear representation whose state suffix series `fun w => r.tail w q` are all
average-preserving satisfies `Rep.IsAveragePreserving`. -/
theorem Rep.IsAveragePreserving.of_tail [Fintype Ω] [Fintype Q] {r : Rep F Ω Q}
    (h : ∀ q : Q, Series.IsAveragePreserving (fun w => r.tail w q)) :
    r.IsAveragePreserving := by
  ext q
  simpa [Rep.tail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h q []

/-- The sum of two average-preserving representations is average-preserving. -/
theorem Rep.IsAveragePreserving.add [Fintype Ω] [Fintype Q₁] [Fintype Q₂]
    {r₁ : Rep F Ω Q₁} {r₂ : Rep F Ω Q₂}
    (h₁ : r₁.IsAveragePreserving) (h₂ : r₂.IsAveragePreserving) :
    (r₁.add r₂).IsAveragePreserving := by
  ext q
  simp only [Rep.add, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases q with
  | inl q₁ => simpa [Finset.sum_apply] using congrFun h₁ q₁
  | inr q₂ => simpa [Finset.sum_apply] using congrFun h₂ q₂

/-- Scaling an average-preserving representation preserves the property. -/
theorem Rep.IsAveragePreserving.smul [Fintype Ω] [Fintype Q] {r : Rep F Ω Q}
    (c : F) (hr : r.IsAveragePreserving) : (r.smul c).IsAveragePreserving :=
  hr

/-- Left word shift (subimage zoom) preserves `Rep.IsAveragePreserving`. -/
theorem Rep.IsAveragePreserving.shift [Fintype Ω] [Fintype Q] {r : Rep F Ω Q}
    (u : List Ω) (hr : r.IsAveragePreserving) : (r.shift u).IsAveragePreserving :=
  hr

/-- Pulling back along a bijection of alphabets preserves `Rep.IsAveragePreserving`. -/
theorem Rep.IsAveragePreserving.comap_equiv {Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Fintype Q]
    (e : Ω' ≃ Ω) {r : Rep F Ω Q} (hr : r.IsAveragePreserving) :
    (r.comap e).IsAveragePreserving := by
  change ∑ a : Ω', r.mu (e a) *ᵥ r.gam = (Fintype.card Ω' : F) • r.gam
  rw [Fintype.sum_equiv e _ (fun a => r.mu a *ᵥ r.gam) (fun _ => rfl), Fintype.card_congr e]
  exact hr

end AveragePreserving

section Transducer

variable {F Ω₁ Ω₂ Ω₃ P P₁ P₂ Q : Type*} [CommRing F]

/-- The linear operator on series induced by a length-preserving weighted finite transducer
`T : Rep F (Ω₁ × Ω₂) P` ([CulikKari1997]): at output word `v`, it sums
`T(u, v) * f(u)` over all input words `u` of the same length as `v`. -/
@[expose] def Rep.applySeries [Fintype Ω₁] [Fintype P]
    (T : Rep F (Ω₁ × Ω₂) P) (f : Series F Ω₁) : Series F Ω₂ :=
  fun v => ∑ u : Fin v.length → Ω₁, T.series ((List.ofFn u).zip v) * f (List.ofFn u)

/-- If `T.series (u.zip v)` vanishes for every equal-length `u ≠ u₀`, then `T.applySeries f v`
reduces to the single term `T.series (u₀.zip v) * f u₀`. -/
theorem Rep.applySeries_eq_of_unique [Fintype Ω₁] [Fintype P]
    (T : Rep F (Ω₁ × Ω₂) P) (f : Series F Ω₁) {u₀ : List Ω₁} {v : List Ω₂}
    (hlen : u₀.length = v.length)
    (hzero : ∀ u : List Ω₁, u.length = v.length → u ≠ u₀ → T.series (u.zip v) = 0) :
    T.applySeries f v = T.series (u₀.zip v) * f u₀ := by
  rw [Rep.applySeries]
  let target : Fin v.length → Ω₁ := fun i => u₀[i.val]'(by omega)
  have htarget : List.ofFn target = u₀ :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [target]
  rw [Finset.sum_eq_single target]
  · rw [htarget]
  · intro u _ hne
    have hneq : List.ofFn u ≠ u₀ := fun h => hne <| funext fun i => by
      have hi : i.val < u₀.length := by omega
      have hget := congrArg (fun l => l[i.val]?) h
      simp only [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn u).length),
        List.getElem?_eq_getElem hi, Option.some.injEq, List.getElem_ofFn] at hget
      exact hget
    rw [hzero (List.ofFn u) List.length_ofFn hneq, zero_mul]
  · exact fun h => absurd (Finset.mem_univ target) h

/-- Product weighted automaton realizing the image of `A` under a length-preserving WFT `T`. -/
@[expose] def Rep.applyRep [Fintype Ω₁] (T : Rep F (Ω₁ × Ω₂) P) (A : Rep F Ω₁ Q) :
    Rep F Ω₂ (P × Q) where
  lam pq := T.lam pq.1 * A.lam pq.2
  mu b := Matrix.of fun pq pq' => ∑ a : Ω₁, T.mu (a, b) pq.1 pq'.1 * A.mu a pq.2 pq'.2
  gam pq := T.gam pq.1 * A.gam pq.2

/-- Bilinear Fubini identity factoring a Kronecker transition step over two state spaces. -/
private theorem sum_kronecker_bilinear {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (a : ι₁ → κ₁ → F) (b : ι₂ → κ₁ → F) (c : ι₁ → κ₂ → F) (d : ι₂ → κ₂ → F) :
    (∑ p : ι₁, ∑ q : ι₂, (∑ x : κ₁, a p x * b q x) * ∑ y : κ₂, c p y * d q y) =
      ∑ x : κ₁, ∑ y : κ₂, (∑ p : ι₁, a p x * c p y) * (∑ q : ι₂, b q x * d q y) := by
  have hl : (∑ p : ι₁, ∑ q : ι₂, (∑ x : κ₁, a p x * b q x) * ∑ y : κ₂, c p y * d q y) =
      ∑ z : (ι₁ × ι₂) × (κ₁ × κ₂),
        a z.1.1 z.2.1 * c z.1.1 z.2.2 * (b z.1.2 z.2.1 * d z.1.2 z.2.2) := by
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hr : (∑ x : κ₁, ∑ y : κ₂, (∑ p : ι₁, a p x * c p y) * (∑ q : ι₂, b q x * d q y)) =
      ∑ z : (κ₁ × κ₂) × (ι₁ × ι₂),
        a z.2.1 z.1.1 * c z.2.1 z.1.2 * (b z.2.2 z.1.1 * d z.2.2 z.1.2) := by
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hl, hr]
  exact Fintype.sum_equiv (Equiv.prodComm (ι₁ × ι₂) (κ₁ × κ₂)) _ _ fun _ => rfl

/-- Suffix vector invariant for `Rep.applyRep`. -/
theorem Rep.applyRep_tail [Fintype Ω₁] [Fintype P] [Fintype Q]
    (T : Rep F (Ω₁ × Ω₂) P) (A : Rep F Ω₁ Q) (v : List Ω₂) (pq : P × Q) :
    (T.applyRep A).tail v pq =
      ∑ u : Fin v.length → Ω₁, T.tail ((List.ofFn u).zip v) pq.1 * A.tail (List.ofFn u) pq.2 := by
  induction v generalizing pq with
  | nil => simp [Rep.tail, Rep.applyRep]
  | cons b v ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ih]
    simp only [Rep.applyRep, Matrix.of_apply]
    rw [sum_kronecker_bilinear (fun p' a => T.mu (a, b) pq.1 p') (fun q' a => A.mu a pq.2 q')
      (fun p' u => T.tail ((List.ofFn u).zip v) p') (fun q' u => A.tail (List.ofFn u) q')]
    symm
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (v.length + 1) => Ω₁).symm _
      (fun x : Ω₁ × (Fin v.length → Ω₁) =>
        (∑ p' : P, T.mu (x.1, b) pq.1 p' * T.tail ((List.ofFn x.2).zip v) p') *
          (∑ q' : Q, A.mu x.1 pq.2 q' * A.tail (List.ofFn x.2) q'))
      (fun u => by
        rw [List.ofFn_succ, List.zip_cons_cons, Rep.tail, Rep.tail]
        rfl)).trans (Fintype.sum_prod_type _)

/-- **Closure under WFT application** ([CulikKari1997]): applying a length-preserving
weighted finite transducer `T` to a WFA-realizable series `A.series` yields the series realized
by the product WFA `T.applyRep A`. -/
theorem Rep.applyRep_series [Fintype Ω₁] [Fintype P] [Fintype Q]
    (T : Rep F (Ω₁ × Ω₂) P) (A : Rep F Ω₁ Q) (v : List Ω₂) :
    (T.applyRep A).series v = T.applySeries A.series v := by
  rw [Rep.series]
  simp only [Rep.applySeries, dotProduct, Fintype.sum_prod_type, Rep.applyRep_tail]
  simp only [Rep.applyRep, Rep.series, dotProduct]
  have h := sum_kronecker_bilinear (F := F)
    (fun p (_ : Unit) => T.lam p) (fun q (_ : Unit) => A.lam q)
    (fun p (u : Fin v.length → Ω₁) => T.tail ((List.ofFn u).zip v) p)
    (fun q (u : Fin v.length → Ω₁) => A.tail (List.ofFn u) q)
  simpa using h

/-- Bounded-dimension rational series are closed under length-preserving WFT application, with
dimension multiplying by the transducer's state count. -/
theorem RatLe.applySeries [Fintype Ω₁] [Fintype P] (T : Rep F (Ω₁ × Ω₂) P)
    {n : ℕ} {f : Series F Ω₁} (hf : RatLe n f) :
    RatLe (Fintype.card P * n) (T.applySeries f) := by
  obtain ⟨Q, _, A, hQ, rfl⟩ := hf
  let e : P × Q ≃ Fin (Fintype.card (P × Q)) := Fintype.equivFin (P × Q)
  refine ⟨Fin (Fintype.card (P × Q)), inferInstance, (T.applyRep A).reindex e,
    by simpa [Fintype.card_prod] using Nat.mul_le_mul_left _ hQ, ?_⟩
  rw [Rep.reindex_series]
  exact funext (T.applyRep_series A)

/-- Composition of two length-preserving weighted finite transducers: `T₁` maps `Ω₁` to `Ω₂` and
`T₂` maps `Ω₂` to `Ω₃`; `T₂.compTransducer T₁` maps `Ω₁` to `Ω₃`. -/
@[expose] def Rep.compTransducer [Fintype Ω₂]
    (T₂ : Rep F (Ω₂ × Ω₃) P₂) (T₁ : Rep F (Ω₁ × Ω₂) P₁) : Rep F (Ω₁ × Ω₃) (P₁ × P₂) where
  lam p := T₁.lam p.1 * T₂.lam p.2
  mu ac := Matrix.of fun p p' => ∑ b : Ω₂, T₁.mu (ac.1, b) p.1 p'.1 * T₂.mu (b, ac.2) p.2 p'.2
  gam p := T₁.gam p.1 * T₂.gam p.2

/-- Suffix vector invariant for `Rep.compTransducer` on equal-length word pairs. -/
private theorem Rep.compTransducer_tail [Fintype Ω₂] [Fintype P₁] [Fintype P₂]
    (T₂ : Rep F (Ω₂ × Ω₃) P₂) (T₁ : Rep F (Ω₁ × Ω₂) P₁)
    {u : List Ω₁} {w : List Ω₃} (hlen : u.length = w.length) (p : P₁ × P₂) :
    (T₂.compTransducer T₁).tail (u.zip w) p =
      ∑ v : Fin u.length → Ω₂,
        T₁.tail (u.zip (List.ofFn v)) p.1 * T₂.tail ((List.ofFn v).zip w) p.2 := by
  induction u generalizing w p with
  | nil =>
    cases w with
    | nil => simp [Rep.tail, Rep.compTransducer]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases w with
    | nil => simp at hlen
    | cons c w =>
      have hlen' : u.length = w.length := by simpa using hlen
      rw [List.zip_cons_cons, Rep.tail]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ih hlen']
      simp only [Rep.compTransducer, Matrix.of_apply]
      rw [sum_kronecker_bilinear (fun p₁' b => T₁.mu (a, b) p.1 p₁')
        (fun p₂' b => T₂.mu (b, c) p.2 p₂')
        (fun p₁' v => T₁.tail (u.zip (List.ofFn v)) p₁')
        (fun p₂' v => T₂.tail ((List.ofFn v).zip w) p₂')]
      symm
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (u.length + 1) => Ω₂).symm _
        (fun x : Ω₂ × (Fin u.length → Ω₂) =>
          (∑ p₁' : P₁, T₁.mu (a, x.1) p.1 p₁' * T₁.tail (u.zip (List.ofFn x.2)) p₁') *
            (∑ p₂' : P₂, T₂.mu (x.1, c) p.2 p₂' * T₂.tail ((List.ofFn x.2).zip w) p₂'))
        (fun v => by
          rw [List.ofFn_succ, List.zip_cons_cons, List.zip_cons_cons, Rep.tail, Rep.tail]
          rfl)).trans (Fintype.sum_prod_type _)

/-- **WFT composition semantics** ([CulikKari1997]): on equal-length word pairs `(u, w)`,
the composed transducer sums `T₁(u, v) * T₂(v, w)` over all intermediate words `v` of that
length. -/
theorem Rep.compTransducer_series [Fintype Ω₂] [Fintype P₁] [Fintype P₂]
    (T₂ : Rep F (Ω₂ × Ω₃) P₂) (T₁ : Rep F (Ω₁ × Ω₂) P₁)
    {u : List Ω₁} {w : List Ω₃} (hlen : u.length = w.length) :
    (T₂.compTransducer T₁).series (u.zip w) =
      ∑ v : Fin u.length → Ω₂,
        T₁.series (u.zip (List.ofFn v)) * T₂.series ((List.ofFn v).zip w) := by
  rw [Rep.series]
  simp only [dotProduct, Fintype.sum_prod_type, Rep.compTransducer_tail T₂ T₁ hlen]
  simp only [Rep.compTransducer, Rep.series, dotProduct]
  have h := sum_kronecker_bilinear (F := F)
    (fun p₁ (_ : Unit) => T₁.lam p₁) (fun p₂ (_ : Unit) => T₂.lam p₂)
    (fun p₁ (v : Fin u.length → Ω₂) => T₁.tail (u.zip (List.ofFn v)) p₁)
    (fun p₂ (v : Fin u.length → Ω₂) => T₂.tail ((List.ofFn v).zip w) p₂)
  simpa using h

/-- **Operator compositionality of WFTs** ([CulikKari1997]): applying the composed
transducer `T₂.compTransducer T₁` to any series `f` agrees with applying `T₁` followed by `T₂`. -/
theorem Rep.applySeries_compTransducer [Fintype Ω₁] [Fintype Ω₂] [Fintype P₁] [Fintype P₂]
    (T₂ : Rep F (Ω₂ × Ω₃) P₂) (T₁ : Rep F (Ω₁ × Ω₂) P₁) (f : Series F Ω₁) (w : List Ω₃) :
    (T₂.compTransducer T₁).applySeries f w = T₂.applySeries (T₁.applySeries f) w := by
  simp only [Rep.applySeries]
  calc
    ∑ u : Fin w.length → Ω₁,
        (T₂.compTransducer T₁).series ((List.ofFn u).zip w) * f (List.ofFn u)
      = ∑ u : Fin w.length → Ω₁, ∑ v : Fin w.length → Ω₂,
          T₂.series ((List.ofFn v).zip w) *
            (T₁.series ((List.ofFn u).zip (List.ofFn v)) * f (List.ofFn u)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Rep.compTransducer_series T₂ T₁ List.length_ofFn, Finset.sum_mul]
          generalize hm : (List.ofFn u).length = m
          obtain rfl : m = w.length := hm ▸ List.length_ofFn
          exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ v : Fin w.length → Ω₂, T₂.series ((List.ofFn v).zip w) *
          ∑ u : Fin (List.ofFn v).length → Ω₁,
            T₁.series ((List.ofFn u).zip (List.ofFn v)) * f (List.ofFn u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
          generalize hm : (List.ofFn v).length = m
          obtain rfl : m = w.length := hm ▸ List.length_ofFn
          rfl

/-- The single-state identity weighted finite transducer on `Ω₁`. -/
@[expose] def Rep.idTransducer [DecidableEq Ω₁] : Rep F (Ω₁ × Ω₁) Unit where
  lam _ := 1
  mu ab := Matrix.of fun _ _ => if ab.1 = ab.2 then 1 else 0
  gam _ := 1

/-- `Rep.idTransducer` assigns `1` to diagonal word pairs and `0` otherwise. -/
theorem Rep.idTransducer_series [DecidableEq Ω₁] {u v : List Ω₁} (hlen : u.length = v.length) :
    (Rep.idTransducer (F := F)).series (u.zip v) = if u = v then 1 else 0 := by
  have htail : ∀ {u v : List Ω₁}, u.length = v.length →
      (Rep.idTransducer (F := F)).tail (u.zip v) () = if u = v then 1 else 0 := by
    intro u
    induction u with
    | nil =>
      intro v hlen
      cases v with
      | nil => simp [Rep.tail, Rep.idTransducer]
      | cons _ _ => simp at hlen
    | cons a u ih =>
      intro v hlen
      cases v with
      | nil => simp at hlen
      | cons b v =>
        rw [List.zip_cons_cons, Rep.tail]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique]
        rw [ih (by simpa using hlen)]
        simp only [Rep.idTransducer, Matrix.of_apply, List.cons.injEq]
        by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv]
  simpa [Rep.series, Rep.idTransducer, dotProduct] using htail hlen

/-- Applying `Rep.idTransducer` leaves every series unchanged. -/
theorem Rep.applySeries_idTransducer [Fintype Ω₁] [DecidableEq Ω₁]
    (f : Series F Ω₁) (v : List Ω₁) :
    (Rep.idTransducer (F := F)).applySeries f v = f v := by
  rw [Rep.applySeries_eq_of_unique _ _ (u₀ := v) rfl fun u hu hne => by
    rw [Rep.idTransducer_series hu]; simp [hne]]
  rw [Rep.idTransducer_series rfl]
  simp

/-- A length-preserving WFT `T : Rep F (Ω₁ × Ω₂) P` is *output-balanced* if for every input letter
`a`, summing its output transition matrices against `T.gam` fixes `T.gam`. -/
@[expose] def Rep.IsOutputBalanced [Fintype Ω₂] [Fintype P] (T : Rep F (Ω₁ × Ω₂) P) : Prop :=
  ∀ a : Ω₁, ∑ b : Ω₂, T.mu (a, b) *ᵥ T.gam = T.gam

/-- An output-balanced WFT between alphabets of equal cardinality preserves
`Rep.IsAveragePreserving`. -/
theorem Rep.IsAveragePreserving.applyRep [Fintype Ω₁] [Fintype Ω₂] [Fintype P] [Fintype Q]
    {T : Rep F (Ω₁ × Ω₂) P} {A : Rep F Ω₁ Q}
    (hcard : Fintype.card Ω₁ = Fintype.card Ω₂)
    (hT : T.IsOutputBalanced) (hA : A.IsAveragePreserving) :
    (T.applyRep A).IsAveragePreserving := by
  ext ⟨p, q⟩
  simp only [Rep.applyRep, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hfactor :
      (∑ b : Ω₂, ∑ pq' : P × Q,
        (∑ a : Ω₁, T.mu (a, b) p pq'.1 * A.mu a q pq'.2) * (T.gam pq'.1 * A.gam pq'.2)) =
      ∑ a : Ω₁, (∑ b : Ω₂, (T.mu (a, b) *ᵥ T.gam) p) * (A.mu a *ᵥ A.gam) q := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor]
  have hT' : ∀ a : Ω₁, ∑ b : Ω₂, (T.mu (a, b) *ᵥ T.gam) p = T.gam p := fun a => by
    simpa [Finset.sum_apply] using congrFun (hT a) p
  simp_rw [hT']
  rw [← Finset.mul_sum]
  have hA' : ∑ a : Ω₁, (A.mu a *ᵥ A.gam) q = (Fintype.card Ω₁ : F) * A.gam q := by
    simpa [Finset.sum_apply] using congrFun hA q
  rw [hA', hcard]
  ring

end Transducer

end Cslib.Automata.Weighted
