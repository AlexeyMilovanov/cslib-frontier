/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.ResidualPower
public import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribed distances for a midpoint extension

Adjoin one midpoint label. Prescribe its distances to itself and the two endpoints
and keep all old distances. In this step toward midpoint extension (#8623), we insert
midpoints one coordinate at a time. Linked settings give flat rectangles, so averaging
their slices preserves the prescribed distances.

For a finite alphabet, a homogeneous grid with suitable one- and two-coordinate data
gives a single extension in every power. The proof uses the residual table construction
on the grid. This last result assumes the homogeneous grid as input.

## Main definitions

* `MidpointLinked` and `midpointLinkLength` specify the constrained pairs and lengths.
* `HadamardClass.midpointPowerTables` collects realizations of those constraints in one power.

## Main results

* `dist_sq_midpoint_slices_of_linked` computes the distance after averaging.
* `HadamardClass.PowerRealizable.nonempty_midpointPowerTables` and
  `HadamardClass.isCompact_midpointPowerTables` give existence and compactness at fixed power.
* `HadamardClass.exists_powerRealizable_midpoint_of_homogeneousGrid` recovers a full extension.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, 24 November 2026,
  product.tex, lines 369–390 and 410–415][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0

variable {A : Type*}

/-- Old labels are linked to each other. The new midpoint label is linked to itself and to
the endpoints of its segment. -/
@[expose] def MidpointLinked (a b : A) : Option A → Option A → Prop
  | some _, some _ | none, none => True
  | some x, none | none, some x => x = a ∨ x = b

/-- Every letter is linked to itself. -/
theorem MidpointLinked.refl {a b : A} (x : Option A) : MidpointLinked a b x x := by
  cases x <;> trivial

/-- The linked-letter relation is symmetric. -/
theorem MidpointLinked.symm {a b : A} {x y : Option A} (h : MidpointLinked a b x y) :
    MidpointLinked a b y x := by
  cases x <;> cases y <;> exact h

/-- Prescribed distances of linked labels in the midpoint extension. Values on unlinked pairs
are unused. -/
@[expose] noncomputable def midpointLinkLength (d : A → A → ℝ) (a b : A) :
    Option A → Option A → ℝ
  | some x, some y => d x y
  | none, none => 0
  | some _, none | none, some _ => d a b / 2

/-- Averaging two slices of a flat quadrilateral preserves their separation. -/
theorem dist_sq_midpoint_slices_of_flat {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {p q r s : X} (h : quadDefect p r s q = 0) :
    dist (mid p r) (mid q s) ^ 2 = dist p q ^ 2 := by
  have hdist := dist_sq_of_quadDefect_eq_zero h (s := 1 / 2) (t := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (isPointAt_mid p r) (isPointAt_mid q s)
  simpa using hdist

/-- In the midpoint extension, averaging slices at linked settings preserves the prescribed
distance of any linked pair in the remaining coordinates. -/
theorem dist_sq_midpoint_slices_of_linked {X J I : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [Fintype J] [Fintype I] {d : A → A → ℝ} {a b : A}
    (g : (J → Option A) → (I → Option A) → X)
    (hg : ∀ u v x y, (∀ j, MidpointLinked a b (u j) (v j)) →
      (∀ i, MidpointLinked a b (x i) (y i)) →
      dist (g u x) (g v y) ^ 2 =
        (∑ j, midpointLinkLength d a b (u j) (v j) ^ 2) +
          ∑ i, midpointLinkLength d a b (x i) (y i) ^ 2)
    {u v : J → Option A} (huv : ∀ j, MidpointLinked a b (u j) (v j))
    {x y : I → Option A} (hxy : ∀ i, MidpointLinked a b (x i) (y i)) :
    dist (mid (g u x) (g v x)) (mid (g u y) (g v y)) ^ 2 =
      ∑ i, midpointLinkLength d a b (x i) (y i) ^ 2 := by
  let L (s t : J → Option A) := ∑ j, midpointLinkLength d a b (s j) (t j) ^ 2
  let R (s t : I → Option A) := ∑ i, midpointLinkLength d a b (s i) (t i) ^ 2
  change ∀ u v x y, (∀ j, MidpointLinked a b (u j) (v j)) →
    (∀ i, MidpointLinked a b (x i) (y i)) → dist (g u x) (g v y) ^ 2 = L u v + R x y at hg
  have h0 (s : J → Option A) (t : I → Option A) : L s s = 0 ∧ R t t = 0 := by
    rw [← add_eq_zero_iff_of_nonneg (show 0 ≤ L s s from sum_nonneg fun _ _ => sq_nonneg _)
      (show 0 ≤ R t t from sum_nonneg fun _ _ => sq_nonneg _)]
    simpa using (hg s s t t (fun j => .refl _) (fun i => .refl _)).symm
  have h₁ (s : J → Option A) : dist (g s x) (g s y) ^ 2 = R x y := by
    rw [hg _ _ _ _ (fun _ => .refl _) hxy, (h0 s x).1, zero_add]
  have h₂ (t : I → Option A) : dist (g u t) (g v t) ^ 2 = L u v := by
    rw [hg _ _ _ _ huv (fun _ => .refl _), (h0 u t).2, add_zero]
  have hyx (i : I) := (hxy i).symm
  have hrev : R y x = R x y := by
    have h : dist (g u y) (g u x) ^ 2 = L u u + R y x := hg u u y x (fun _ => .refl _) hyx
    rw [(h0 u x).1, zero_add, dist_comm, h₁] at h
    exact h.symm
  have hflat : quadDefect (g u x) (g v x) (g v y) (g u y) = 0 := by
    unfold quadDefect
    rw [dist_comm (g v y) (g u y), dist_comm (g u y) (g u x), dist_comm (g v x) (g u y),
      h₁, h₁, h₂, h₂, hg u v x y huv hxy, hg u v y x huv hyx]
    rw [hrev]
    ring
  rw [dist_sq_midpoint_slices_of_flat hflat, h₁]

namespace HadamardClass

variable {M : HadamardClass} {d : A → A → ℝ}

private theorem dist_sq_insert_midpoint {X B : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (d : A → A → ℝ) (a b : A) (g : B → A → X) (u v : B) (R : ℝ)
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (hu : dist (g u a) (g u b) ^ 2 = d a b ^ 2)
    (hv : dist (g v a) (g v b) ^ 2 = d a b ^ 2)
    (hcross : ∀ x y, dist (g u x) (g v y) ^ 2 = R + d x y ^ 2)
    (x y : Option A) (hxy : MidpointLinked a b x y) :
    dist (x.elim (mid (g u a) (g u b)) (g u)) (y.elim (mid (g v a) (g v b)) (g v)) ^ 2 =
      R + midpointLinkLength d a b x y ^ 2 := by
  have hflat : quadDefect (g u a) (g u b) (g v b) (g v a) = 0 := by
    unfold quadDefect
    rw [dist_comm (g v b) (g v a), dist_comm (g v a) (g u a), hu, hv, hcross, hcross,
      hcross, hcross, hself, hself, hsymm b a]
    ring
  have hrect {p q : X} {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hp : IsPointAt (g u a) (g u b) s p) (hq : IsPointAt (g v a) (g v b) t q) :
      dist p q ^ 2 = R + (s - t) ^ 2 * d a b ^ 2 := by
    rw [dist_sq_of_quadDefect_eq_zero hflat hs.1 hs.2 ht.1 ht.2 hp hq, hu,
      hcross, hcross, hcross, hself, hsymm b a]
    ring
  have atStart (w : B) : IsPointAt (g w a) (g w b) 0 (g w a) := by
    intro z
    simp
  have atEnd (w : B) : IsPointAt (g w a) (g w b) 1 (g w b) := by
    intro z
    simp
  cases x <;> cases y
  · simpa [midpointLinkLength] using hrect (by norm_num) (by norm_num)
      (isPointAt_mid (g u a) (g u b)) (isPointAt_mid (g v a) (g v b))
  · rcases hxy with rfl | rfl
    · simp only [Option.elim, midpointLinkLength]
      rw [hrect (by norm_num) (by norm_num) (isPointAt_mid _ _) (atStart v)]
      ring
    · simp only [Option.elim, midpointLinkLength]
      rw [hrect (by norm_num) (by norm_num) (isPointAt_mid _ _) (atEnd v)]
      ring
  · rcases hxy with rfl | rfl
    · simp only [Option.elim, midpointLinkLength]
      rw [hrect (by norm_num) (by norm_num) (atStart u) (isPointAt_mid _ _)]
      ring
    · simp only [Option.elim, midpointLinkLength]
      rw [hrect (by norm_num) (by norm_num) (atEnd u) (isPointAt_mid _ _)]
      ring
  · exact hcross _ _

private theorem exists_linked_midpoint_mixed_power (h : M.PowerRealizable d)
    (a b : A) (n m : ℕ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (f : (Fin n → Option A) → (Fin m → A) → Y), M.Mem Y ∧
      ∀ u v x y, (∀ i, MidpointLinked a b (u i) (v i)) →
        dist (f u x) (f v y) ^ 2 =
          (∑ i, midpointLinkLength d a b (u i) (v i) ^ 2) + ∑ i, d (x i) (y i) ^ 2 := by
  obtain ⟨Z, _, z, hZ, hz⟩ := h.allowed
  have hself (x : A) : d x x = 0 := by rw [← hz, dist_self]
  have hsymm (x y : A) : d x y = d y x := by rw [← hz, ← hz, dist_comm]
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      exact ⟨Z, _, fun _ _ => z a, hZ, by simp⟩
    | succ m =>
      obtain ⟨Y, _, f, hY, hf⟩ := h.allowed_pow (m + 1) (by omega)
      refine ⟨Y, _, fun _ => f, hY, fun u v x y _ => ?_⟩
      rw [hf, powTable, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      simp
  | succ n ih =>
    obtain ⟨Y, _, f, hY, hf⟩ := ih (m + 1)
    have := M.cat0 Y hY
    let g : ((Fin n → Option A) × (Fin m → A)) → A → Y :=
      fun w c => f w.1 (Fin.cons c w.2)
    refine ⟨Y, _, fun u x => (u 0).elim (mid (g (Fin.tail u, x) a) (g (Fin.tail u, x) b))
      (g (Fin.tail u, x)), hY, fun u v x y huv => ?_⟩
    let L := fun (u v : Fin n → Option A) => ∑ i, midpointLinkLength d a b (u i) (v i) ^ 2
    let R := L (Fin.tail u) (Fin.tail v) + ∑ i, d (x i) (y i) ^ 2
    have hselfLen (w : Option A) : midpointLinkLength d a b w w = 0 := by
      cases w <;> simp [midpointLinkLength, hself]
    have own (u : Fin n → Option A) (x : Fin m → A) :
        dist (g (u, x) a) (g (u, x) b) ^ 2 = d a b ^ 2 := by
      change dist (f u (Fin.cons a x)) (f u (Fin.cons b x)) ^ 2 = _
      rw [hf _ _ _ _ (fun i => MidpointLinked.refl (u i)), Fin.sum_univ_succ]
      simp [hselfLen, Fin.cons_zero, Fin.cons_succ, hself]
    have cross (c e : A) : dist (g (Fin.tail u, x) c) (g (Fin.tail v, y) e) ^ 2 =
        R + d c e ^ 2 := by
      change dist (f (Fin.tail u) (Fin.cons c x)) (f (Fin.tail v) (Fin.cons e y)) ^ 2 =
        R + d c e ^ 2
      rw [hf (Fin.tail u) (Fin.tail v) _ _ (fun i => huv i.succ), Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, R, L]
      ring
    rw [dist_sq_insert_midpoint d a b g (Fin.tail u, x) (Fin.tail v, y) R hself hsymm
      (own _ _) (own _ _) cross (u 0) (v 0) (huv 0), Fin.sum_univ_succ]
    simp only [R, L, Fin.tail]
    ring

/-- All distance tables of the words in one finite power which agree on linked pairs and
have a realization in the class. -/
@[expose] def midpointPowerTables (M : HadamardClass) (d : A → A → ℝ) (a b : A) (n : ℕ) :
    Set ((Fin n → Option A) → (Fin n → Option A) → ℝ) :=
  {t | M.Allowed t ∧ ∀ u v, (∀ i, MidpointLinked a b (u i) (v i)) →
    t u v = powTable (midpointLinkLength d a b) n u v}

/-- The finite midpoint construction supplies a table at every dimension. -/
theorem PowerRealizable.nonempty_midpointPowerTables (h : M.PowerRealizable d)
    (a b : A) (n : ℕ) : (M.midpointPowerTables d a b n).Nonempty := by
  obtain ⟨Y, _, f, hY, hf⟩ := exists_linked_midpoint_mixed_power h a b n 0
  let x : Fin 0 → A := Fin.elim0
  refine ⟨_, allowed_dist hY (fun u => f u x), fun u v huv => ?_⟩
  rw [← Real.sqrt_sq dist_nonneg, hf _ _ _ _ huv]
  simp [powTable]

open Filter Topology in
/-- The admissible distance tables on the vertices of each finite power form a compact set.
Closedness follows from pointed ultralimits. For the uniform bound, every word is linked to the
constant word at the first endpoint. -/
theorem isCompact_midpointPowerTables [Finite A] (M : HadamardClass) (d : A → A → ℝ)
    (a b : A) (n : ℕ) : IsCompact (M.midpointPowerTables d a b n) := by
  let o : Fin n → Option A := fun _ => some a
  let L := powTable (midpointLinkLength d a b) n
  have anchor (u : Fin n → Option A) (i : Fin n) : MidpointLinked a b (u i) (o i) := by
    cases u i with
    | none => exact Or.inl rfl
    | some _ => trivial
  have hclosed : IsClosed (M.midpointPowerTables d a b n) := by
    apply IsSeqClosed.isClosed
    intro ts t hts ht
    have heval u v := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht u) v
    refine ⟨allowed_of_tendsto (fun k => (hts k).1) heval, fun u v huv => ?_⟩
    have hconst (k : ℕ) : ts k u v = L u v := (hts k).2 u v huv
    exact tendsto_nhds_unique (heval u v) (by simpa only [hconst] using
      (tendsto_const_nhds (x := L u v) : Tendsto (fun _ : ℕ => L u v) atTop _))
  apply (isCompact_Icc (a := 0) (b := fun u v => L u o + L o v)).of_isClosed_subset hclosed
  intro t ht
  obtain ⟨Y, _, f, _, hf⟩ := ht.1
  refine ⟨fun u v => hf u v ▸ dist_nonneg, fun u v => ?_⟩
  have htri := dist_triangle (f u) (f o) (f v)
  simpa only [hf, ht.2 u o (anchor u), ht.2 o v (fun i => (anchor v i).symm)] using htri

open HomGrid in
/-- The last step toward midpoint extension (#8623). In a homogeneous grid with one
odd argument, it suffices to match the linked lengths and have nonpositive diagonal
cross terms on transitions to the first endpoint. -/
theorem exists_powerRealizable_midpoint_of_homogeneousGrid [Finite A]
    (a b : A) {D : Option A × Option A → ℝ}
    {B : (Option A × Option A) → (Option A × Option A) → ℝ}
    (h : HomGrid.RealizedIn M D B)
    (hodd : ∀ t t', B (Prod.swap t) t' = -B t t')
    (hone : ∀ x y, MidpointLinked a b x y → √(D (x, y)) = midpointLinkLength d a b x y)
    (htwo : ∀ x, B (x, some a) (x, some a) ≤ 0) :
    ∃ d' : Option A → Option A → ℝ, M.PowerRealizable d' ∧
      ∀ x y, MidpointLinked a b x y → d' x y = midpointLinkLength d a b x y := by
  let := Fintype.ofFinite A
  have hodd' (s t : Option A × Option A) : B s (Prod.swap t) = -B s t := by
    obtain ⟨Y, _, f, -, hf⟩ := h 2
    have he := hf ![s.1, t.1] ![s.2, t.2]
    rw [dist_comm, hf] at he
    simp only [gramSq, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sum_filter, not_lt_zero, ↓reduceIte, Fin.lt_one_iff, Nat.reduceAdd,
      zero_add, sum_ite_eq', mem_univ, Prod.mk.eta] at he
    rw [h.realized.D_comm s.2 s.1, h.realized.D_comm t.2 t.1,
      show B (s.2, s.1) (t.2, t.1) = -B s (Prod.swap t) from hodd s (Prod.swap t)] at he
    linarith
  obtain ⟨v, hv, _⟩ := h.realized.exists_vectors hodd hodd'
  have same (x : Option A) : v (some a) = v x := by
    have hdiag := htwo x
    rw [hv, real_inner_self_eq_norm_sq] at hdiag
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiag (sq_nonneg _))))
  refine ⟨_, h.powerRealizable hv, fun x y hxy => ?_⟩
  rw [resid, ← same y, ← same x, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, hone x y hxy]

end HadamardClass

end Cslib.CAT0
