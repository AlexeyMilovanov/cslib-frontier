/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Probability.KWiseIndependent.Moments
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting hidden values with disjoint hits

For a fixed family of signed terms of width at most `m`, a uniformly random array chooses
one value per address. The counting lemma bounds the number of arrays for which every
active term has a hit and `m * H` active terms have pairwise disjoint hit sets.

## Main results

* `Cslib.Complexity.HiddenValues.card_disjoint_hits_le` bounds the number of such arrays
  by `|Ω| * (1 / 2) ^ H`.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} {V : A → Type*}

/-- A conjunction of positive and negative queries to addresses. -/
structure Term (V : A → Type*) where
  /-- Pairs required to be present. -/
  pos : Finset (Σ a, V a)
  /-- Pairs required to be absent. -/
  neg : Finset (Σ a, V a)

/-- All positive pairs match the array, regardless of enablement. -/
@[expose] def Term.Active (t : Term V) (X : ∀ a, V a) : Prop :=
  ∀ p ∈ t.pos, X p.1 = p.2

/-- Present pairs must match the array at an enabled address. Negative pairs forbid this. -/
@[expose] def Term.Holds (t : Term V) (X : ∀ a, V a) (enabled : A → Bool) : Prop :=
  (∀ p ∈ t.pos, enabled p.1 = true ∧ X p.1 = p.2) ∧
  (∀ p ∈ t.neg, ¬ (enabled p.1 = true ∧ X p.1 = p.2))

open Classical in
/-- Addresses with a matching negative pair, regardless of enablement. -/
@[expose] noncomputable def Term.hits (t : Term V) (X : ∀ a, V a) : Finset A :=
  (t.neg.filter fun p => X p.1 = p.2).image Sigma.fst

open Classical in
/-- The addresses queried in either sign. -/
@[expose] noncomputable def Term.addresses (t : Term V) : Finset A :=
  t.pos.image Sigma.fst ∪ t.neg.image Sigma.fst

theorem Term.mem_hits {t : Term V} {X : ∀ a, V a} {a : A} :
    a ∈ t.hits X ↔ (⟨a, X a⟩ : Σ i, V i) ∈ t.neg := by
  classical
  constructor
  · intro h
    obtain ⟨⟨b, y⟩, hby, rfl⟩ := mem_image.mp h
    obtain ⟨hneg, hX⟩ := mem_filter.mp hby
    change X b = y at hX
    subst y
    exact hneg
  · intro h
    exact mem_image.mpr ⟨⟨a, X a⟩, mem_filter.mpr ⟨h, rfl⟩, rfl⟩

open Classical in
theorem Term.card_addresses_le (t : Term V) : #t.addresses ≤ #t.pos + #t.neg :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem Term.mem_addresses {t : Term V} {a : A} :
    a ∈ t.addresses ↔ (∃ p ∈ t.pos, p.1 = a) ∨ (∃ p ∈ t.neg, p.1 = a) := by
  classical
  simp [Term.addresses]

theorem Term.mem_addresses_of_mem_pos {t : Term V} {p : Σ a, V a} (hp : p ∈ t.pos) :
    p.1 ∈ t.addresses :=
  Term.mem_addresses.mpr (.inl ⟨p, hp, rfl⟩)

theorem Term.mem_addresses_of_mem_neg {t : Term V} {p : Σ a, V a} (hp : p ∈ t.neg) :
    p.1 ∈ t.addresses :=
  Term.mem_addresses.mpr (.inr ⟨p, hp, rfl⟩)

theorem Term.Holds.active {t : Term V} {X : ∀ a, V a} {e : A → Bool} (h : t.Holds X e) :
    t.Active X :=
  fun p hp => (h.1 p hp).2

theorem Term.Holds.disabled_of_mem_hits {t : Term V} {X : ∀ a, V a} {e : A → Bool}
    (h : t.Holds X e) {a : A} (ha : a ∈ t.hits X) : e a = false :=
  Bool.eq_false_iff.mpr fun he => h.2 ⟨a, X a⟩ (Term.mem_hits.mp ha) ⟨he, rfl⟩

theorem Term.Holds.of_agree {t : Term V} {X : ∀ a, V a} {e e' : A → Bool}
    (h : t.Holds X e) (he : ∀ a ∈ t.addresses, e' a = e a) : t.Holds X e' := by
  classical
  constructor
  · intro p hp
    rw [he _ (mem_union_left _ (mem_image_of_mem Sigma.fst hp))]
    exact h.1 p hp
  · intro p hp
    rw [he _ (mem_union_right _ (mem_image_of_mem Sigma.fst hp))]
    exact h.2 p hp

/-- At least `k` active terms in `F` have pairwise disjoint hit sets. -/
@[expose] def HasDisjointHits (F : Finset (Term V)) (k : ℕ) (X : ∀ a, V a) : Prop :=
  ∃ s : Finset (Term V), s ⊆ F ∧ k ≤ #s ∧ (∀ t ∈ s, t.Active X) ∧
    (s : Set (Term V)).Pairwise fun t u => Disjoint (t.hits X) (u.hits X)

section Counting

variable {F : Finset (Term V)} {X Y : ∀ a, V a} {m : ℕ}

/-- A term qualifies given the unknown set `U` when its positive queries are known and
correct, and its negative queries have no known match. -/
private def Qualifies (t : Term V) (X : ∀ a, V a) (U : Finset A) : Prop :=
  (∀ p ∈ t.pos, p.1 ∉ U ∧ X p.1 = p.2) ∧
  (∀ p ∈ t.neg, p.1 ∉ U → X p.1 ≠ p.2)

private def FirstQualifying (t : F) (X : ∀ a, V a) (U : Finset A) : Prop :=
  Qualifies t.val X U ∧
  ∀ u : F, Qualifies u.val X U → F.equivFin t ≤ F.equivFin u

private theorem Qualifies.transfer {t : Term V} {U : Finset A} (h : Qualifies t X U)
    (hXY : ∀ a ∉ U, X a = Y a) : Qualifies t Y U := by
  refine ⟨fun p hp => ⟨(h.1 p hp).1, (hXY _ (h.1 p hp).1).symm.trans (h.1 p hp).2⟩, ?_⟩
  intro p hp hnot
  rw [← hXY _ hnot]
  exact h.2 p hp hnot

private theorem FirstQualifying.unique {t u : F} {U : Finset A}
    (ht : FirstQualifying t X U) (hu : FirstQualifying u Y U)
    (hXY : ∀ a ∉ U, X a = Y a) : t = u :=
  F.equivFin.injective (le_antisymm
    (ht.2 u (hu.1.transfer fun a ha => (hXY a ha).symm))
    (hu.2 t (ht.1.transfer hXY)))

open Classical in
/-- `Recoverable F m X idx U` witnesses that starting from unknown set `U`,
repeatedly picking the first qualifying term recovers `X` on `U` using `idx`. -/
private inductive Recoverable (F : Finset (Term V)) (m : ℕ) (X : ∀ a, V a)
    (idx : A → Fin m) : Finset A → Prop
  | empty : Recoverable F m X idx ∅
  | step {t : F} {U : Finset A}
      (hf : FirstQualifying t X U)
      (hinter : t.val.addresses ∩ U = t.val.hits X)
      (hidx : ∀ a ∈ t.val.hits X,
        ∃ hit : (⟨a, X a⟩ : Σ j, V j) ∈ t.val.neg,
          (t.val.neg.equivFin ⟨_, hit⟩).val = (idx a).val)
      (hrest : Recoverable F m X idx (U \ t.val.hits X)) :
      Recoverable F m X idx U

private theorem Recoverable.unique {idx : A → Fin m} {U : Finset A}
    (hx : Recoverable F m X idx U) (hy : Recoverable F m Y idx U)
    (hXY : ∀ a ∉ U, X a = Y a) : X = Y := by
  classical
  induction hx with
  | empty => exact funext fun a => hXY a (by simp)
  | @step t U hf hinter hidx hrest ih =>
    cases hy with
    | empty => exact funext fun a => hXY a (by simp)
    | @step u _ hf' hinter' hidx' hrest' =>
      have htu : t = u := hf.unique hf' hXY
      subst u
      have hhits : t.val.hits X = t.val.hits Y := hinter.symm.trans hinter'
      have hagree : ∀ a ∈ t.val.hits X, X a = Y a := by
        intro a ha
        obtain ⟨hitX, hX⟩ := hidx a ha
        obtain ⟨hitY, hY⟩ := hidx' a (hhits ▸ ha)
        have heq := t.val.neg.equivFin.injective (Fin.ext (hX.trans hY.symm))
        simpa using congrArg Subtype.val heq
      rw [← hhits] at hrest'
      refine ih hrest' fun a ha => ?_
      by_cases hmem : a ∈ t.val.hits X
      · exact hagree a hmem
      · exact hXY a fun hU => ha (mem_sdiff.mpr ⟨hU, hmem⟩)

private theorem Recoverable.congr {idx idx' : A → Fin m} {U : Finset A}
    (hx : Recoverable F m X idx U) (h : ∀ a ∈ U, idx a = idx' a) :
    Recoverable F m X idx' U := by
  classical
  induction hx with
  | empty => exact .empty
  | @step t U hf hinter hidx hrest ih =>
    refine .step hf hinter (fun a ha => ?_) (ih fun a ha => h a (mem_sdiff.mp ha).1)
    obtain ⟨hit, heq⟩ := hidx a ha
    have haU : a ∈ U := (mem_inter.mp (hinter.symm ▸ ha)).2
    exact ⟨hit, heq.trans (congrArg Fin.val (h a haU))⟩

private theorem first_eligible {E : Finset A} {k : ℕ} (hE : #E < k)
    (hdisj : HasDisjointHits F k X) :
    ∃ t : F, t.val.Active X ∧ Disjoint (t.val.hits X) E ∧
      ∀ u : F, u.val.Active X → Disjoint (u.val.hits X) E → F.equivFin t ≤ F.equivFin u := by
  classical
  let s := univ.filter fun t : F => t.val.Active X ∧ Disjoint (t.val.hits X) E
  have hs : s.Nonempty := by
    obtain ⟨fam, hfam, hcard, hact, hpair⟩ := hdisj
    by_contra hn
    have hmeet : ∀ t ∈ fam, ∃ a ∈ E, a ∈ t.hits X := by
      intro t ht
      have hnd : ¬ Disjoint (t.hits X) E := fun hd =>
        hn ⟨⟨t, hfam ht⟩, mem_filter.mpr ⟨mem_univ _, hact t ht, hd⟩⟩
      obtain ⟨a, ha1, ha2⟩ := not_disjoint_iff.mp hnd
      exact ⟨a, ha2, ha1⟩
    choose f hfE hfhit using fun t : fam => hmeet t.val t.property
    have hinj : Function.Injective (fun t : fam => (⟨f t, hfE t⟩ : E)) := by
      intro t u heq
      by_contra hne
      have hdis := hpair t.property u.property (fun h => hne (Subtype.ext h))
      have hf : f t = f u := congrArg Subtype.val heq
      exact disjoint_left.mp hdis (hfhit t) (hf ▸ hfhit u)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    omega
  obtain ⟨t, ht, hmin⟩ := s.exists_min_image F.equivFin hs
  obtain ⟨_, ha, hd⟩ := mem_filter.mp ht
  exact ⟨t, ha, hd, fun u hu hd' => hmin u (mem_filter.mpr ⟨mem_univ _, hu, hd'⟩)⟩

/-- Greedily choose `r` terms whose hits avoid all addresses of previously chosen terms. -/
private theorem greedy_recoverable {H : ℕ} (hm : 0 < m)
    (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ m)
    (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hh : ∀ t ∈ F, t.Active X → (t.hits X).Nonempty)
    (hdisj : HasDisjointHits F (m * H) X) :
    ∀ r : ℕ, ∀ E : Finset A, #E + m * r ≤ m * H →
      ∃ (J : Finset A) (idx : A → Fin m),
        r ≤ #J ∧ Disjoint J E ∧ Recoverable F m X idx J := by
  classical
  intro r
  induction r with
  | zero =>
    intro E _
    exact ⟨∅, fun _ => ⟨0, hm⟩, by simp, disjoint_empty_left E, .empty⟩
  | succ r ih =>
    intro E hE
    have hlt : #E < m * H := by
      rw [Nat.mul_succ] at hE
      omega
    obtain ⟨t, ha, hd, hmin⟩ := first_eligible hlt hdisj
    have hwidth := hw _ t.property
    have haddr : #t.val.addresses ≤ m := t.val.card_addresses_le.trans hwidth
    have hE' : #(E ∪ t.val.addresses) + m * r ≤ m * H := by
      have hu := card_union_le E t.val.addresses
      rw [Nat.mul_succ] at hE
      omega
    obtain ⟨J', idx', hcard', hdisj', hrec'⟩ := ih (E ∪ t.val.addresses) hE'
    let B := t.val.hits X
    have hBne : B.Nonempty := hh _ t.property ha
    have hBsub : B ⊆ t.val.addresses := fun a haB =>
      mem_union_right _ (mem_image_of_mem Sigma.fst (Term.mem_hits.mp haB))
    have hBJ' : Disjoint B J' :=
      disjoint_of_subset_left hBsub (disjoint_union_right.mp hdisj').2.symm
    let idx : A → Fin m := fun a =>
      if h : a ∈ B then
        let hit := Term.mem_hits.mp h
        ⟨(t.val.neg.equivFin ⟨_, hit⟩).val,
          (t.val.neg.equivFin ⟨_, hit⟩).isLt.trans_le (by omega)⟩
      else idx' a
    refine ⟨B ∪ J', idx, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hBJ']
      have := card_pos.mpr hBne
      omega
    · exact disjoint_union_left.mpr ⟨hd, (disjoint_union_right.mp hdisj').1⟩
    · have hinter : t.val.addresses ∩ (B ∪ J') = B := by
        ext a
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨haA, haB | haJ'⟩
          · exact haB
          · exact (disjoint_left.mp (disjoint_union_right.mp hdisj').2 haJ' haA).elim
        · intro haB
          exact ⟨hBsub haB, Or.inl haB⟩
      have hqual : FirstQualifying t X (B ∪ J') := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro p hp
          refine ⟨?_, ha p hp⟩
          rw [mem_union]
          rintro (hpB | hpJ')
          · have hneg := Term.mem_hits.mp hpB
            rw [ha p hp] at hneg
            exact disjoint_left.mp (hc _ t.property) hp hneg
          · exact disjoint_left.mp (disjoint_union_right.mp hdisj').2 hpJ'
              (mem_union_left _ (mem_image_of_mem Sigma.fst hp))
        · intro p hp hnot hX
          apply hnot
          refine mem_union_left _ (Term.mem_hits.mpr ?_)
          rcases p with ⟨a, y⟩
          change X a = y at hX
          subst y
          exact hp
        · intro u hu
          have huAct : u.val.Active X := fun p hp => (hu.1 p hp).2
          have huDisj : Disjoint (u.val.hits X) E := by
            refine disjoint_left.mpr fun a haU haE => ?_
            have haBJ : a ∈ B ∪ J' := by
              by_contra hnot
              exact hu.2 ⟨a, X a⟩ (Term.mem_hits.mp haU) hnot rfl
            rcases mem_union.mp haBJ with haB | haJ'
            · exact disjoint_left.mp hd haB haE
            · exact disjoint_left.mp (disjoint_union_right.mp hdisj').1 haJ' haE
          exact hmin u huAct huDisj
      have hidx : ∀ a ∈ B, ∃ hit : (⟨a, X a⟩ : Σ j, V j) ∈ t.val.neg,
          (t.val.neg.equivFin ⟨_, hit⟩).val = (idx a).val := by
        intro a haB
        exact ⟨Term.mem_hits.mp haB, by simp [idx, haB]⟩
      have hsdiff : (B ∪ J') \ B = J' := union_sdiff_cancel_left hBJ'
      refine .step hqual hinter hidx ?_
      rw [hsdiff]
      refine hrec'.congr fun a haJ' => ?_
      have hnotB : a ∉ B := disjoint_right.mp hBJ' haJ'
      simp [idx, hnotB]

variable [Fintype A] [DecidableEq A] [∀ a, Fintype (V a)]

private theorem card_fiber_le (J : Finset A) (idx : A → Fin m) (S : Finset (∀ a, V a))
    (hS : ∀ X ∈ S, Recoverable F m X idx J) :
    (S.card : ℝ) ≤ Fintype.card (∀ a, V a) * ∏ a ∈ J, (Fintype.card (V a) : ℝ)⁻¹ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, _⟩
  · simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  let res : S → ∀ a : ↥(Jᶜ), V a.val := fun Y a => Y.val a.val
  have hinj : Function.Injective res := fun Y Z heq => Subtype.ext <|
    (hS _ Y.property).unique (hS _ Z.property) fun a ha =>
      congrFun heq ⟨a, mem_compl.mpr ha⟩
  have hc := Fintype.card_le_of_injective res hinj
  rw [Fintype.card_coe, Fintype.card_pi, ← prod_subtype (Jᶜ) (fun _ => Iff.rfl)
    (fun a => Fintype.card (V a))] at hc
  have hm' := Nat.mul_le_mul_right (∏ a ∈ J, Fintype.card (V a)) hc
  rw [prod_compl_mul_prod] at hm'
  have hpos : 0 < ∏ a ∈ J, (Fintype.card (V a) : ℝ) :=
    prod_pos fun a _ => Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨X₀ a⟩)
  rw [prod_inv_distrib, le_mul_inv_iff₀ hpos, Fintype.card_pi]
  exact_mod_cast hm'

private theorem card_fixed_J_le (J : Finset A) (S : Finset (∀ a, V a))
    (hS : ∀ X ∈ S, ∃ idx : A → Fin m, Recoverable F m X idx J) :
    (S.card : ℝ) ≤ Fintype.card (∀ a, V a) *
      ∏ a ∈ J, ((m : ℝ) * (Fintype.card (V a) : ℝ)⁻¹) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, _⟩
  · simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  let ext (f : ↥J → Fin m) (a : A) : Fin m :=
    if h : a ∈ J then f ⟨a, h⟩ else (hS X₀ (by assumption)).choose a
  have hcov : ∀ X ∈ S, ∃ f ∈ (univ : Finset (↥J → Fin m)),
      X ∈ S.filter fun Y => Recoverable F m Y (ext f) J := by
    intro X hX
    obtain ⟨idx, hrec⟩ := hS X hX
    refine ⟨fun a => idx a.val, mem_univ _, mem_filter.mpr ⟨hX, ?_⟩⟩
    exact hrec.congr fun a ha => by simp [ext, ha]
  have hcard := card_le_sum_card hcov
  have hsum : (∑ f : ↥J → Fin m,
      ((S.filter fun Y => Recoverable F m Y (ext f) J).card : ℝ)) ≤
      Fintype.card (∀ a, V a) * ∏ a ∈ J, ((m : ℝ) * (Fintype.card (V a) : ℝ)⁻¹) := by
    calc
      _ ≤ ∑ _f : ↥J → Fin m,
          (Fintype.card (∀ a, V a) : ℝ) * ∏ a ∈ J, (Fintype.card (V a) : ℝ)⁻¹ :=
        sum_le_sum fun f _ => card_fiber_le J (ext f) _ fun Y hY => (mem_filter.mp hY).2
      _ = (Fintype.card (↥J → Fin m) : ℝ) *
          ((Fintype.card (∀ a, V a) : ℝ) * ∏ a ∈ J, (Fintype.card (V a) : ℝ)⁻¹) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ = _ := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow,
          prod_mul_distrib, prod_const, mul_left_comm]
  exact (Nat.cast_le.mpr hcard).trans (by simpa only [Nat.cast_sum] using hsum)

private theorem geometric_tail_le (H N : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ Icc H N, (1 / 4 : ℝ) ^ h ≤ (1 / 2 : ℝ) ^ H := by
  by_cases hle : H ≤ N
  · have hg := geom_sum_Ico_le_of_lt_one (m := H) (n := N + 1) (x := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
    have hIcc : Ico H (N + 1) = Icc H N := by ext k; simp only [mem_Ico, mem_Icc]; omega
    rw [hIcc] at hg
    refine hg.trans ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hH
    have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
    rw [pow_add, pow_add, pow_one, pow_one, div_le_iff₀ (by norm_num)]
    linarith
  · rw [Icc_eq_empty hle, sum_empty]
    positivity

/-- Lemma 4.3 (Disjoint hits): For any fixed family of terms of width at most `m ≥ 1`, none
containing a query both positively and negatively, suppose `m * λ ≤ 1 / 4`. For any `H : ℕ`,
the fraction of arrays where every active term has a hit and `m * H` active terms have
pairwise disjoint hit sets is at most `(1 / 2) ^ H`. -/
theorem card_disjoint_hits_le {H : ℕ} (hm : 1 ≤ m) (B : Finset (∀ a, V a))
    (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ m)
    (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hh : ∀ X ∈ B, ∀ t ∈ F, t.Active X → (t.hits X).Nonempty)
    (hdisj : ∀ X ∈ B, HasDisjointHits F (m * H) X)
    (hsmall : (m : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) ≤ 1 / 4) :
    (B.card : ℝ) ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ H := by
  classical
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [pow_zero, mul_one]
    exact_mod_cast B.card_le_univ
  let w : A → ℝ := fun a => (m : ℝ) * (Fintype.card (V a) : ℝ)⁻¹
  have hw_nonneg : ∀ a ∈ (univ : Finset A), 0 ≤ w a := fun a _ => by unfold w; positivity
  have hw_sum : ∑ a ∈ (univ : Finset A), w a ≤ 1 / 4 := by
    simpa only [w, ← mul_sum] using hsmall
  let badJ : Finset (Finset A) := univ.filter fun J : Finset A => H ≤ #J
  have hcov : ∀ X ∈ B, ∃ J ∈ badJ,
      X ∈ B.filter fun Y => ∃ idx : A → Fin m, Recoverable F m Y idx J := by
    intro X hX
    obtain ⟨J, idx, hJH, _, hrec⟩ :=
      greedy_recoverable hm hw hc (hh X hX) (hdisj X hX) H ∅ (by simp)
    exact ⟨J, mem_filter.mpr ⟨mem_univ _, hJH⟩, mem_filter.mpr ⟨hX, idx, hrec⟩⟩
  have hcard := Nat.cast_le (α := ℝ).mpr (card_le_sum_card hcov)
  rw [Nat.cast_sum] at hcard
  refine hcard.trans ?_
  calc
    ∑ J ∈ badJ, ((B.filter fun Y => ∃ idx : A → Fin m, Recoverable F m Y idx J).card : ℝ)
      ≤ ∑ J ∈ badJ, (Fintype.card (∀ a, V a) : ℝ) * ∏ a ∈ J, w a :=
        sum_le_sum fun J _ => card_fixed_J_le J _ fun Y hY => (mem_filter.mp hY).2
    _ = Fintype.card (∀ a, V a) * ∑ J ∈ badJ, ∏ a ∈ J, w a := by rw [mul_sum]
    _ ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ H := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpart : ∑ J ∈ badJ, ∏ a ∈ J, w a =
            ∑ h ∈ Icc H (Fintype.card A), ∑ J ∈ powersetCard h (univ : Finset A), ∏ a ∈ J, w a := by
          rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc H (Fintype.card A))
            (fun J hJ => mem_Icc.mpr ⟨(mem_filter.mp hJ).2, card_le_univ J⟩)]
          refine sum_congr rfl fun h hh' => ?_
          congr 1
          ext J
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          have hHle : H ≤ h := (mem_Icc.mp hh').1
          exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨hc ▸ hHle, hc⟩⟩
        rw [hpart]
        refine (sum_le_sum fun h _ => ?_).trans (geometric_tail_le H (Fintype.card A) hH)
        have hfac : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
        have hsym := Cslib.Probability.factorial_mul_sum_powersetCard_prod_le univ w hw_nonneg h
        have hnonneg : 0 ≤ ∑ J ∈ powersetCard h (univ : Finset A), ∏ a ∈ J, w a :=
          sum_nonneg fun J _ => prod_nonneg fun a _ => hw_nonneg a (mem_univ a)
        exact (le_mul_of_one_le_left hnonneg hfac).trans
          (hsym.trans (pow_le_pow_left₀ (sum_nonneg hw_nonneg) hw_sum h))

end Counting

end Cslib.Complexity.HiddenValues
