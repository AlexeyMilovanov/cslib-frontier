/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.Hanf

/-!
# Threshold Hanf locality for bounded-ball finite structures

In `CslibFrontier.Logics.FirstOrder.Locality.Hanf`, Hanf's theorem requires a bijection between
two finite structures matching points with isomorphic radius-`R` neighborhoods (so every
neighborhood type occurs with the exact same multiplicity). On bounded-degree (more generally,
bounded-ball) finite structures, exact multiplicity agreement is not needed: agreement up to a
finite threshold `t` exceeding `n * B` (where `B` bounds the cardinality of every radius-`R`
single-point ball in `M`, with `R = (3 ^ n - 1) / 2`) already implies that Duplicator wins the
`n`-round Ehrenfeucht–Fraïssé game (when `M` is nonempty), and hence that the two structures
satisfy the same relational first-order sentences of quantifier rank at most `n`
[GiammarresiRestivoSeibertThomas1996], [GiammarresiRestivo1997], [Libkin2004].

## Main definitions

* `Cslib.Logic.FO.Locality.ThresholdHanf`: threshold-`t` agreement on radius-`R` singleton
  neighborhood isomorphism counts between two structures.

## Main results

* `Cslib.Logic.FO.Locality.ThresholdHanf.symm`, `Cslib.Logic.FO.Locality.ThresholdHanf.mono`:
  symmetry and downward monotonicity in the radius.
* `Cslib.Logic.FO.Locality.ThresholdHanf.of_refinement`: threshold-`t` agreement on a refining
  invariant implies `ThresholdHanf`.
* `Cslib.Logic.FO.Locality.ThresholdHanf.duplicatorWins`,
  `Cslib.Logic.FO.Locality.ThresholdHanf.realize_sentence_iff`: threshold Hanf locality for
  Ehrenfeucht–Fraïssé games and relational first-order sentences on bounded-ball finite structures.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 4
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO.Locality

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-! ### Threshold arithmetic and fiber-sum helpers -/

private theorem min_sum_eq_of_forall_min_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, min (f i) t = min (g i) t) :
    min (∑ i ∈ s, f i) t = min (∑ i ∈ s, g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    omega

private theorem ncard_eq_sum_fibers {α Q : Type*} [Finite α]
    (κ : α → Q) (S : Set α) (good : Finset Q)
    (hS : ∀ x, x ∈ S ↔ κ x ∈ good) :
    S.ncard = ∑ q ∈ good, ({x : α | κ x = q}).ncard := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : ∀ T : Set α, T.ncard = (Finset.univ.filter fun x => x ∈ T).card := fun T => by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  rw [hcard S]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp [hS]
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-! ### Threshold Hanf equivalence -/

variable (L) in
/-- Two `L`-structures `M` and `N` are **threshold-`t` Hanf-equivalent at radius `R`** when
every radius-`R` singleton neighborhood isomorphism class has the same extended cardinality
(`Set.encard : Set _ → ℕ∞`) up to threshold `t` in `M` and in `N`. Using `Set.encard` assigns
cardinality `⊤` rather than `0` to infinite classes, so the predicate remains faithful on infinite
structures as well as finite ones. -/
def ThresholdHanf (R t : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  (∀ c : M, min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.encard) (t : ℕ∞) =
            min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.encard) (t : ℕ∞)) ∧
  (∀ d : N, min ({x : M | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => x)}.encard) (t : ℕ∞) =
            min ({y : N | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => y)}.encard) (t : ℕ∞))

theorem thresholdHanf_iff {R t : ℕ} :
    ThresholdHanf L R t M N ↔
      (∀ c : M,
          min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.encard) (t : ℕ∞) =
          min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.encard) (t : ℕ∞)) ∧
      (∀ d : N,
          min ({x : M | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => x)}.encard) (t : ℕ∞) =
          min ({y : N | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => y)}.encard) (t : ℕ∞)) :=
  Iff.rfl

private theorem min_encard_eq_iff_ncard {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {u : Set β} {t : ℕ} :
    min s.encard (t : ℕ∞) = min u.encard (t : ℕ∞) ↔ min s.ncard t = min u.ncard t := by
  rw [← (Set.toFinite s).cast_ncard_eq, ← (Set.toFinite u).cast_ncard_eq]
  exact ENat.natCast_inj

/-- On finite structures, `ThresholdHanf` agrees with comparing truncated `Set.ncard` counts. -/
theorem thresholdHanf_iff_ncard [Finite M] [Finite N] {R t : ℕ} :
    ThresholdHanf L R t M N ↔
      (∀ c : M, min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.ncard) t =
                min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.ncard) t) ∧
      (∀ d : N, min ({x : M | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => x)}.ncard) t =
                min ({y : N | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => y)}.ncard) t) := by
  simp only [thresholdHanf_iff, min_encard_eq_iff_ncard]

theorem ThresholdHanf.symm {R t : ℕ} (h : ThresholdHanf L R t M N) : ThresholdHanf L R t N M :=
  ⟨fun d => (h.2 d).symm, fun c => (h.1 c).symm⟩

/-- One direction of `ThresholdHanf.of_refinement`: comparing counts of points with radius-`R`
neighborhood isomorphic to a center `c : M`. -/
private theorem min_ncard_nbhdIso_of_refinement {Q : Type*} [Finite M] [Finite N]
    {R t : ℕ} (κM : M → Q) (κN : N → Q)
    (hMN : ∀ (x : M) (y : N), κM x = κN y →
      NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y))
    (hcnt : ∀ q : Q, min ({x : M | κM x = q}.ncard) t = min ({y : N | κN y = q}.ncard) t)
    (c : M) :
    min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.ncard) t =
    min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.ncard) t := by
  have : Nonempty M := ⟨c⟩
  by_cases ht : t = 0
  · simp [ht]
  classical
  let _ := Fintype.ofFinite M
  let good : Finset Q := (Finset.univ.filter fun x : M =>
    NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)).image κM
  have hgood : ∀ q : Q, q ∈ good ↔
      ∃ x : M, κM x = q ∧ NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x) := fun q => by
    simp only [good, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, hq⟩ => ⟨x, hq, hx⟩, fun ⟨x, hq, hx⟩ => ⟨x, hx, hq⟩⟩
  have hM : ∀ x : M, NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x) ↔ κM x ∈ good := by
    intro x
    rw [hgood]
    refine ⟨fun hx => ⟨x, rfl, hx⟩, fun ⟨x₀, hq, hx₀⟩ => ?_⟩
    have hpos : 0 < ({x' : M | κM x' = κM x}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨x, rfl⟩
    have hmin := hcnt (κM x)
    have hNpos : 0 < ({y : N | κN y = κM x}).ncard := by omega
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).1 hNpos
    exact hx₀.trans ((hMN x₀ y (hq.trans hy.symm)).trans (hMN x y hy.symm).symm)
  have hN : ∀ y : N, NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y) ↔ κN y ∈ good := by
    intro y
    rw [hgood]
    constructor
    · intro hy
      have hpos : 0 < ({y' : N | κN y' = κN y}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨y, rfl⟩
      have hmin := hcnt (κN y)
      have hMpos : 0 < ({x : M | κM x = κN y}).ncard := by omega
      obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hMpos
      exact ⟨x₀, hx₀, hy.trans (hMN x₀ y hx₀).symm⟩
    · rintro ⟨x₀, hq, hx₀⟩
      exact hx₀.trans (hMN x₀ y hq)
  rw [ncard_eq_sum_fibers κM _ good hM, ncard_eq_sum_fibers κN _ good hN]
  exact min_sum_eq_of_forall_min_eq good _ _ t fun q _ => hcnt q

/-- If invariants `κM : M → Q` and `κN : N → Q` refine radius-`R` neighborhood isomorphism across
`M` and `N` and have equal fiber counts up to threshold `t`, then `M` and `N` are threshold-`t`
Hanf-equivalent at radius `R`. -/
theorem ThresholdHanf.of_refinement {Q : Type*} [Finite M] [Finite N]
    {R t : ℕ} (κM : M → Q) (κN : N → Q)
    (hMN : ∀ (x : M) (y : N), κM x = κN y →
      NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y))
    (hcnt : ∀ q : Q, min ({x : M | κM x = q}.ncard) t = min ({y : N | κN y = q}.ncard) t) :
    ThresholdHanf L R t M N := by
  refine thresholdHanf_iff_ncard.2 ⟨min_ncard_nbhdIso_of_refinement κM κN hMN hcnt, fun d => ?_⟩
  exact (min_ncard_nbhdIso_of_refinement κN κM
    (fun y x h => letI : Nonempty M := ⟨x⟩; (hMN x y h.symm).symm)
    (fun q => (hcnt q).symm) d).symm

/-- Radius-`R` singleton neighborhood equivalence on `M`, used for downward monotonicity. -/
private def nbhdSetoid (R : ℕ) : Setoid M where
  r x y := NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
  iseqv := ⟨fun _ => NbhdIso.refl _ _,
    fun {x _} h => letI : Nonempty M := ⟨x⟩; h.symm,
    fun h₁ h₂ => h₁.trans h₂⟩

/-- Downward monotonicity of threshold Hanf equivalence in the radius. -/
theorem ThresholdHanf.mono [Finite M] [Finite N]
    {d R t : ℕ} (hdR : d ≤ R) (h : ThresholdHanf L R t M N) :
    ThresholdHanf L d t M N := by
  rw [thresholdHanf_iff_ncard] at h
  by_cases ht : t = 0
  · exact thresholdHanf_iff_ncard.2 ⟨fun _ => by simp [ht], fun _ => by simp [ht]⟩
  let Q := Quotient (nbhdSetoid (L := L) (M := M) R)
  let κM : M → Q := Quotient.mk _
  have hmatch : ∀ y : N, ∃ x : M, NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => x) := by
    intro y
    have hpos : 0 < ({y' : N | NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => y')}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨y, NbhdIso.refl _ _⟩
    have hmin := h.2 y
    have hMpos : 0 < ({x : M | NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => x)}).ncard := by
      omega
    exact (Set.ncard_pos (Set.toFinite _)).1 hMpos
  classical
  let κN : N → Q := fun y => Quotient.mk _ (hmatch y).choose
  refine ThresholdHanf.of_refinement κM κN (fun x y hxy => ?_) fun q => ?_
  · have : Nonempty N := ⟨y⟩
    exact ((Quotient.exact hxy).trans (hmatch y).choose_spec.symm).mono hdR
  · induction q using Quotient.inductionOn with
    | h c =>
      have : Nonempty M := ⟨c⟩
      have hMset : {x : M | κM x = Quotient.mk _ c} =
          {x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)} := by
        ext x
        exact ⟨fun hx => letI : Nonempty M := ⟨x⟩; (Quotient.exact hx).symm,
          fun hx => Quotient.sound hx.symm⟩
      have hNset : {y : N | κN y = Quotient.mk _ c} =
          {y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)} := by
        ext y
        have : Nonempty N := ⟨y⟩
        constructor
        · intro hy
          have : Nonempty M := ⟨(hmatch y).choose⟩
          exact (Quotient.exact hy).symm.trans (hmatch y).choose_spec.symm
        · intro hy
          exact Quotient.sound ((hmatch y).choose_spec.symm.trans hy.symm)
      rw [hMset, hNset]
      exact h.1 c

/-! ### Threshold Hanf locality for Ehrenfeucht–Fraïssé games -/

private theorem ncard_ball_le_of_forall [Finite M] {s B : ℕ}
    (hB : ∀ x : M, (ball L (fun _ : Fin 1 => x) s).ncard ≤ B) :
    ∀ {k : ℕ} (a : Fin k → M), (ball L a s).ncard ≤ k * B
  | 0, a => by
    have : ball L a s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ h =>
      let ⟨i, _⟩ := mem_ball.1 h; Fin.elim0 i
    simp [this]
  | k + 1, a => by
    rw [← Fin.snoc_init_self a, ball_snoc, Nat.succ_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ncard_ball_le_of_forall hB _) (hB _))

/-- One forth move in the threshold-Hanf game: given a radius-`(3d + 1)` neighborhood isomorphism
between `k`-tuples `a` and `b`, threshold-`t` agreement at radius `d`, and
`(ball L a (2d + 1)).ncard < t`, every move `c : M` has a matching move `c' : N` extending the
neighborhood isomorphism at radius `d`. -/
private theorem threshold_step [Finite M] [Finite N]
    {k d t : ℕ} {a : Fin k → M} {b : Fin k → N}
    (hball : (ball L a (2 * d + 1)).ncard < t)
    (hH : ThresholdHanf L d t M N)
    (hab : NbhdIso L (3 * d + 1) a b) (c : M) :
    ∃ c' : N, NbhdIso L d (Fin.snoc a c : Fin (k + 1) → M)
      (Fin.snoc b c' : Fin (k + 1) → N) := by
  have : Nonempty M := ⟨c⟩
  obtain ⟨h, Hh⟩ := nbhdIso_iff.1 hab
  set S := ball L a (2 * d + 1)
  set T := ball L b (2 * d + 1)
  by_cases hc : c ∈ S
  · refine ⟨h c, ?_⟩
    have hr := Hh.restrict (x := (Fin.snoc a c : Fin (k + 1) → M)) (l := 2 * d + 1) (d := d)
      (Fin.lastCases (by simpa using hc) fun j => by
        simpa using ball_mono (by omega) (mem_ball_self a 0 j))
      (by omega)
    rw [Fin.comp_snoc, show h ∘ a = b from funext Hh.map_tuple] at hr
    exact hr.nbhdIso
  · set AM : Set M := {x : M | NbhdIso L d (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}
    set AN : Set N := {y : N | NbhdIso L d (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}
    have hST : IsNbhdIso L (2 * d + 1) a b h := Hh.mono (by omega)
    have hnbhd : ∀ x ∈ S, NbhdIso L d (fun _ : Fin 1 => x) (fun _ : Fin 1 => h x) := fun x hx =>
      (Hh.restrict (x := fun _ : Fin 1 => x) (l := 2 * d + 1) (fun _ => hx) (by omega)).nbhdIso
    have hST_bij : Set.BijOn h S T := hST.bijOn
    have hbij : Set.BijOn h (S ∩ AM) (T ∩ AN) := by
      simpa only [← Set.inter_assoc, Set.inter_self] using
        hST_bij.inter_mapsTo (s₂ := S ∩ AM) (t₂ := AN)
          (fun x hx => hx.2.trans (hnbhd x hx.1))
          (fun x hx => ⟨hx.1, hx.2.trans (hnbhd x hx.1).symm⟩)
    have hEqInt : (S ∩ AM).ncard = (T ∩ AN).ncard := hbij.ncard_eq
    have hcount := (thresholdHanf_iff_ncard.1 hH).1 c
    have hposDiff : 0 < (AN \ T).ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard AM S
      have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard AN T
      rw [Set.inter_comm AM S] at h1
      rw [Set.inter_comm AN T] at h2
      have hcMem : c ∈ AM \ S := ⟨NbhdIso.refl d _, hc⟩
      have hMdiff : 0 < (AM \ S).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨c, hcMem⟩
      have hSle : (S ∩ AM).ncard ≤ S.ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      change min AM.ncard t = min AN.ncard t at hcount
      omega
    obtain ⟨c', hc'AN, hc'T⟩ := (Set.ncard_pos (Set.toFinite _)).1 hposDiff
    obtain ⟨h₂, H₂⟩ := nbhdIso_iff.1 hc'AN
    refine ⟨c', (Hh.mono (by omega)).snoc H₂
      (fun i => lt_of_not_ge fun h' => hc (mem_ball.2 ⟨i, h'⟩))
      (fun i => lt_of_not_ge fun h' => hc'T (mem_ball.2 ⟨i, h'⟩))⟩

/-- Threshold Hanf locality for the `m`-round game from `k`-tuples with `k + m ≤ n`. -/
private theorem ThresholdHanf.duplicatorWins_aux [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    {n B t : ℕ}
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) ((3 ^ n - 1) / 2)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N) :
    ∀ {m k : ℕ}, k + m ≤ n → ∀ {a : Fin k → M} {b : Fin k → N},
      NbhdIso L ((3 ^ m - 1) / 2) a b → DuplicatorWins L m a b
  | 0, _, _, _, _, hab => duplicatorWins_zero.2 hab.partialIso
  | m + 1, k, hmk, a, b, hab => by
    have hP := hab.partialIso
    rw [hanf_radius_succ] at hab
    set d := (3 ^ m - 1) / 2
    have hpow : 3 ^ m ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hdR : d ≤ (3 ^ n - 1) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1)
    have hball_a : (ball L a (2 * d + 1)).ncard < t := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hempty : ball L a (2 * d + 1) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ h =>
          let ⟨i, _⟩ := mem_ball.1 h; Fin.elim0 i
        rw [hempty, Set.ncard_empty]
        omega
      · have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        have hpow2 : 3 ^ (m + 2) ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have h2dR : 2 * d + 1 ≤ (3 ^ n - 1) / 2 := by
          have : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
          omega
        have hBMd : ∀ x : M, (ball L (fun _ : Fin 1 => x) (2 * d + 1)).ncard ≤ B := fun x =>
          (Set.ncard_le_ncard (ball_mono h2dR) (Set.toFinite _)).trans (hB_M x)
        have hkB : k * B < t := lt_of_le_of_lt (Nat.mul_le_mul_right B (by omega)) hT
        exact lt_of_le_of_lt (ncard_ball_le_of_forall hBMd a) hkB
    have hball_b : (ball L b (2 * d + 1)).ncard < t := by
      obtain ⟨h, Hh⟩ := nbhdIso_iff.1 hab
      have hST : IsNbhdIso L (2 * d + 1) a b h := Hh.mono (by omega)
      exact hST.bijOn.ncard_eq ▸ hball_a
    have hHd : ThresholdHanf L d t M N := hH.mono hdR
    refine duplicatorWins_succ.2 ⟨hP, fun c => ?_, fun c' => ?_⟩
    · obtain ⟨c', hc'⟩ := threshold_step hball_a hHd hab c
      exact ⟨c', duplicatorWins_aux hB_M hT hH (by omega) hc'⟩
    · obtain ⟨c, hc⟩ := threshold_step hball_b hHd.symm hab.symm c'
      exact ⟨c, duplicatorWins_aux hB_M hT hH (by omega) hc.symm⟩

/-- **Threshold Hanf locality for Ehrenfeucht–Fraïssé games**: if `M` is finite and nonempty, `N`
is finite, every radius-`R` single-point ball in `M` has size at most `B` (where
`R = (3 ^ n - 1) / 2`), and `M` and `N` agree up to threshold `t > n * B` on all radius-`R`
singleton neighborhood counts, then Duplicator wins the `n`-round Ehrenfeucht–Fraïssé game.
Nonemptiness of `N` and agreement on nullary relations follow from `Nonempty M` and `0 < t`. -/
theorem ThresholdHanf.duplicatorWins [Finite M] [Finite N] [Nonempty M]
    {n B t : ℕ}
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) ((3 ^ n - 1) / 2)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N) :
    DuplicatorWins L n (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  obtain ⟨c₀⟩ := ‹Nonempty M›
  have hMpos : 0 < ({x : M | NbhdIso L ((3 ^ n - 1) / 2) (fun _ : Fin 1 => c₀)
      (fun _ : Fin 1 => x)}).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨c₀, NbhdIso.refl _ _⟩
  have hmin := (thresholdHanf_iff_ncard.1 hH).1 c₀
  have hNpos : 0 < ({y : N | NbhdIso L ((3 ^ n - 1) / 2) (fun _ : Fin 1 => c₀)
      (fun _ : Fin 1 => y)}).ncard := by omega
  obtain ⟨d₀, hcd⟩ := (Set.ncard_pos (Set.toFinite _)).1 hNpos
  have : Nonempty N := ⟨d₀⟩
  obtain ⟨h, Hh⟩ := nbhdIso_iff.1 hcd
  have h0 : NbhdIso L ((3 ^ n - 1) / 2) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
    have hr := Hh.restrict (x := (Fin.elim0 : Fin 0 → M)) (l := 0) (d := (3 ^ n - 1) / 2)
      (fun i => Fin.elim0 i) (by omega)
    rw [Subsingleton.elim (h ∘ Fin.elim0) Fin.elim0] at hr
    exact hr.nbhdIso
  exact hH.duplicatorWins_aux hB_M hT (by omega) h0

/-- **Threshold Hanf locality for sentences**: under the hypotheses of
`ThresholdHanf.duplicatorWins`, `M` and `N` satisfy the same first-order sentences of quantifier
rank at most `n` over a relational language. -/
theorem ThresholdHanf.realize_sentence_iff [L.IsRelational] [Finite M] [Finite N]
    [Nonempty M] {n B t : ℕ}
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) ((3 ^ n - 1) / 2)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N)
    {φ : L.Sentence} (hφ : quantifierRank φ ≤ n) :
    M ⊨ φ ↔ N ⊨ φ :=
  (hH.duplicatorWins hB_M hT).realize_iff hφ

/-! ### Checked boundary and non-vacuity examples -/

private theorem ball_empty_zero {α : Type*} [Language.empty.Structure α] (a : α) :
    ball Language.empty (fun _ : Fin 1 => a) 0 = {a} := by
  ext x
  rw [mem_ball_const, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, eq_comm]
  rfl

private theorem nbhdIso_empty_zero {α : Type w} {β : Type w'}
    [Language.empty.Structure α] [Language.empty.Structure β] (c : α) (y : β) :
    NbhdIso Language.empty 0 (fun _ : Fin 1 => c) (fun _ : Fin 1 => y) := by
  refine IsNbhdIso.nbhdIso (h := fun _ => y) ⟨?_, fun _ => rfl, fun R _ _ => R.elim⟩
  rw [ball_empty_zero c, ball_empty_zero y]
  exact Set.bijOn_singleton.2 rfl

/-- Infinite structures are not threshold-`1` Hanf-equivalent to the empty structure. -/
private example :
    letI : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
    letI : FirstOrder.Language.empty.Structure Empty := FirstOrder.Language.emptyStructure
    ¬ ThresholdHanf FirstOrder.Language.empty 0 1 ℕ Empty := by
  let : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
  let : FirstOrder.Language.empty.Structure Empty := FirstOrder.Language.emptyStructure
  intro h
  have h0 := (thresholdHanf_iff.1 h).1 0
  have hM : {x : ℕ | NbhdIso FirstOrder.Language.empty 0
      (fun _ : Fin 1 => (0 : ℕ)) (fun _ : Fin 1 => x)} = Set.univ :=
    Set.eq_univ_of_forall fun x => nbhdIso_empty_zero 0 x
  have hN : {y : Empty | NbhdIso FirstOrder.Language.empty 0
      (fun _ : Fin 1 => (0 : ℕ)) (fun _ : Fin 1 => y)} = ∅ :=
    Set.eq_empty_of_isEmpty _
  rw [hM, hN, Set.infinite_univ.encard_eq, Set.encard_empty] at h0
  simp at h0

/-- Non-isomorphic finite structures of cardinalities `2` and `3` agree at threshold `2` and
disagree at threshold `3`. -/
private example :
    letI : FirstOrder.Language.empty.Structure (Fin 2) := FirstOrder.Language.emptyStructure
    letI : FirstOrder.Language.empty.Structure (Fin 3) := FirstOrder.Language.emptyStructure
    ThresholdHanf FirstOrder.Language.empty 0 2 (Fin 2) (Fin 3) ∧
      ¬ ThresholdHanf FirstOrder.Language.empty 0 3 (Fin 2) (Fin 3) := by
  let : FirstOrder.Language.empty.Structure (Fin 2) := FirstOrder.Language.emptyStructure
  let : FirstOrder.Language.empty.Structure (Fin 3) := FirstOrder.Language.emptyStructure
  have hset : ∀ {α β : Type} [Language.empty.Structure α] [Language.empty.Structure β] (a : α),
      {x : β | NbhdIso Language.empty 0 (fun _ : Fin 1 => a) (fun _ : Fin 1 => x)} = Set.univ :=
    fun a => Set.eq_univ_of_forall fun x => nbhdIso_empty_zero a x
  refine ⟨?_, fun h => ?_⟩
  · rw [thresholdHanf_iff_ncard]
    simp [hset]
  · have h0 := (thresholdHanf_iff_ncard.1 h).1 0
    simp [hset] at h0

end Cslib.Logic.FO.Locality
