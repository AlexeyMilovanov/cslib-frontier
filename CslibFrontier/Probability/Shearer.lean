/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Divergence
import Mathlib.Tactic.Linarith

/-!
# Shearer's lemma and Han's inequality

Let `P` be the law of a tuple `X = (X_i)_{i ∈ ι}` of random variables with finite alphabets, and
for a finite set `s` of coordinates write `X_s` for the restriction to `s`, whose law is
`P.map s.restrict`. For a family `S j`, `j ∈ J`, of coordinate sets covering every coordinate at
least `k` times, **Shearer's lemma** states `k H(X) ≤ ∑ j, H(X_{S j})`. Taking the sets
`univ.erase i` gives **Han's inequality** `(n - 1) H(X) ≤ ∑ i, H(X_{-i})`, and averaging over
subsets of fixed size gives the full monotone chain of averages (`han_chain_powersetCard`,
[CoverThomas2006], Theorem 17.6.1); taking singletons gives subadditivity `H(X) ≤ ∑ i, H(X_i)`.

The proof orders the coordinates and uses the chain rule
`H(X_s) = ∑ i ∈ s, H(X_i | X_{j ∈ s, j < i})` together with the fact that conditioning on more
coordinates cannot increase entropy (`conditionalEntropy_map_fst_ge`).

Applied to the uniform distribution on a finite set of tuples, Shearer's lemma bounds its size
by the sizes of its projections: `|A| ^ k ≤ ∏ j, |A restricted to S j|`. For `α i = Bool` this
is the original statement of Chung, Graham, Frankl and Shearer about families of sets.

## Main results

* `Cslib.Probability.PMF.entropy_map_restrict_eq_sum`: the chain rule over ordered coordinates.
* `Cslib.Probability.PMF.mul_entropy_le_sum_entropy_map_restrict`: Shearer's lemma.
* `Cslib.Probability.PMF.sub_one_mul_entropy_le_sum_entropy_map_restrict_erase`: Han's
  inequality (top step comparing sizes `n - 1` and `n`).
* `Cslib.Probability.PMF.han_chain_powersetCard`: Han's full monotone chain over `powersetCard k`.
* `Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval`: subadditivity of entropy.
* `Cslib.Finset.card_pow_le_prod_card_image_restrict`: Shearer's lemma for counting.

## References

* [F. R. K. Chung, R. L. Graham, P. Frankl, J. B. Shearer, *Some intersection theorems for
  ordered sets and graphs*][ChungGrahamFranklShearer1986]
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006],
  Theorems 2.5.1 (chain rule), 2.6.6 (independence bound on entropy) and 17.6.1 (Han's
  inequality chain).
-/

public section

open Finset

namespace Cslib.Probability.PMF

variable {ι : Type*} {α : ι → Type*} [∀ i, Finite (α i)]

/-- Conditioning a coordinate on a larger set of coordinates cannot increase its entropy. -/
theorem conditionalEntropy_map_restrict_le (P : PMF (∀ i, α i)) {s t : Finset ι}
    (hst : s ⊆ t) (i : ι) :
    conditionalEntropy (P.map fun x => (t.restrict x, x i)) ≤
      conditionalEntropy (P.map fun x => (s.restrict x, x i)) := by
  have h := conditionalEntropy_map_fst_ge (P.map fun x => (t.restrict x, x i))
    (Finset.restrict₂ hst)
  rwa [PMF.map_comp] at h

/-- Restricting a tuple to `insert a s` records exactly its restriction to `s` and its value at
`a`, when `a ∉ s`. -/
private theorem entropy_map_restrict_insert [DecidableEq ι] (P : PMF (∀ i, α i))
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    entropy (P.map (insert a s).restrict) =
      entropy (P.map s.restrict) + conditionalEntropy (P.map fun x => (s.restrict x, x a)) := by
  let split (y : ∀ i : ↥(insert a s), α i) : (∀ i : ↥s, α i) × α a :=
    (fun i => y ⟨i, mem_insert_of_mem i.property⟩, y ⟨a, mem_insert_self a s⟩)
  have hsplit : Function.Injective split := fun y z hyz => funext fun ⟨i, hi⟩ => by
    rcases mem_insert.mp hi with rfl | hi
    · exact congrArg Prod.snd hyz
    · exact congrFun (congrArg Prod.fst hyz) ⟨i, hi⟩
  have hfst : (P.map fun x => (s.restrict x, x a)).map Prod.fst = P.map s.restrict := by
    rw [PMF.map_comp]
    rfl
  have hmap : P.map (fun x => (s.restrict x, x a)) = (P.map (insert a s).restrict).map split := by
    rw [PMF.map_comp]
    rfl
  rw [conditionalEntropy, hfst, hmap, entropy_map_of_injective _ hsplit]
  ring

/-- **The chain rule** over linearly ordered coordinates ([CoverThomas2006], Theorem 2.5.1): the
entropy of the restriction to `s` is the sum, over `i ∈ s`, of the entropy of `X_i` given the
earlier coordinates of `s`. -/
theorem entropy_map_restrict_eq_sum [LinearOrder ι] (P : PMF (∀ i, α i)) (s : Finset ι) :
    entropy (P.map s.restrict) =
      ∑ i ∈ s, conditionalEntropy (P.map fun x => ((s.filter (· < i)).restrict x, x i)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    rw [sum_empty]
    exact entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ =>
      funext fun i => absurd i.property (notMem_empty _)
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hself : (insert a s).filter (· < a) = s := by
      ext i
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hia⟩ => h.resolve_left (ne_of_lt hia), fun hi => ⟨.inr hi, hlt i hi⟩⟩
    rw [entropy_map_restrict_insert P ha, sum_insert ha, ih, add_comm, hself]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [filter_insert, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (hlt i hi).le)]

/-- The restriction of a tuple to all coordinates carries the tuple's entropy. -/
theorem entropy_map_restrict_univ [Fintype ι] (P : PMF (∀ i, α i)) :
    entropy (P.map (univ : Finset ι).restrict) = entropy P :=
  entropy_map_of_injective _ fun _ _ hxy => funext fun i => congrFun hxy ⟨i, mem_univ i⟩

/-- **Shearer's lemma**: if every coordinate lies in at least `k` of the sets `S j`, then `k`
times the entropy of the tuple is at most the sum of the entropies of its restrictions to the
sets `S j`. -/
theorem mul_entropy_le_sum_entropy_map_restrict [Finite ι] [DecidableEq ι] {J : Type*}
    [Fintype J] (P : PMF (∀ i, α i)) (S : J → Finset ι) {k : ℕ}
    (hk : ∀ i, k ≤ #{j | i ∈ S j}) :
    k * entropy P ≤ ∑ j, entropy (P.map (S j).restrict) := by
  let := Fintype.ofFinite ι
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let h (i : ι) := conditionalEntropy (P.map fun x => ((univ.filter (· < i)).restrict x, x i))
  calc (k : ℝ) * entropy P
    _ = ∑ i, (k : ℝ) * h i := by
      rw [← entropy_map_restrict_univ, entropy_map_restrict_eq_sum, mul_sum]
    _ ≤ ∑ i, (#{j | i ∈ S j} : ℝ) * h i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hk i)
        (conditionalEntropy_nonneg _)
    _ = ∑ j, ∑ i ∈ S j, h i := by
      rw [sum_comm' (t' := univ) (s' := fun i => univ.filter fun j => i ∈ S j) (by simp)]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j, entropy (P.map (S j).restrict) := sum_le_sum fun j _ => by
      rw [entropy_map_restrict_eq_sum]
      exact sum_le_sum fun i _ =>
        conditionalEntropy_map_restrict_le P (filter_subset_filter _ (subset_univ _)) i

/-- **Han's inequality**: for `n` coordinates, `n - 1` times the entropy of the tuple is at most
the sum of the entropies of the tuples with one coordinate deleted (the top step of
[CoverThomas2006], Theorem 17.6.1; see `han_chain_powersetCard` for the full chain). -/
theorem sub_one_mul_entropy_le_sum_entropy_map_restrict_erase [Fintype ι] [DecidableEq ι]
    (P : PMF (∀ i, α i)) :
    ((Fintype.card ι : ℝ) - 1) * entropy P ≤
      ∑ i, entropy (P.map (univ.erase i).restrict) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · rw [hcard, Nat.cast_zero, zero_sub, neg_one_mul]
    exact (neg_nonpos.mpr (entropy_nonneg P)).trans (sum_nonneg fun _ _ => entropy_nonneg _)
  have h := mul_entropy_le_sum_entropy_map_restrict P (fun i => univ.erase i)
    (k := Fintype.card ι - 1) fun i => by
      have hf : (univ.filter fun j => i ∈ univ.erase j) = univ.erase i := by
        ext
        simp [eq_comm]
      rw [hf, card_erase_of_mem (mem_univ i), card_univ]
  rwa [Nat.cast_sub hcard, Nat.cast_one] at h

private lemma sum_powersetCard_erase [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (k : ℕ) :
    ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) =
      ((Fintype.card ι - k : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, f S := by
  have hsig : ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) =
      ∑ x ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).sigma (fun T => T),
        f (x.1.erase x.2) := by
    rw [Finset.sum_sigma']
  have hbij :
      ∑ x ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).sigma (fun T => T),
          f (x.1.erase x.2) =
        ∑ y ∈ ((Finset.univ : Finset ι).powersetCard k).sigma (fun S => Finset.univ \ S),
          f y.1 := by
    refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun q => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨T, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        not_false_eq_true, and_true] at hp ⊢
      rw [Finset.card_erase_of_mem hp.2]
      omega
    · rintro ⟨S, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ] at hq ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1], Finset.mem_insert_self j S⟩
    · rintro ⟨T, j⟩ hp
      simp only [Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · rintro ⟨S, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_sdiff] at hq
      exact Sigma.ext (Finset.erase_insert hq.2.2) (heq_of_eq rfl)
  have hsig2 :
      ∑ y ∈ ((Finset.univ : Finset ι).powersetCard k).sigma (fun S => Finset.univ \ S),
          f y.1 =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∑ _j ∈ Finset.univ \ S, f S :=
    (Finset.sum_sigma' (s := (Finset.univ : Finset ι).powersetCard k)
      (t := fun S => Finset.univ \ S) (f := fun S _ => f S)).symm
  rw [hsig, hbij, hsig2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : (Finset.univ \ S).card = Fintype.card ι - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      (Finset.mem_powersetCard.mp hS).2]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]

private lemma han_term_le [Finite ι] [DecidableEq ι] (P : PMF (∀ i, α i)) {k : ℕ}
    {T : Finset ι} (hT : T.card = k + 1) :
    (k : ℝ) * entropy (P.map T.restrict) ≤ ∑ j ∈ T, entropy (P.map (T.erase j).restrict) := by
  let Q : PMF (∀ i : ↥T, α i) := P.map T.restrict
  have hhan := sub_one_mul_entropy_le_sum_entropy_map_restrict_erase Q
  rw [Fintype.card_coe, hT, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hhan
  have hcongr (j : ↥T) :
      entropy (Q.map (Finset.univ.erase j).restrict) =
        entropy (P.map (T.erase j.val).restrict) := by
    have hcomp : Q.map (Finset.univ.erase j).restrict =
        P.map ((Finset.univ.erase j).restrict ∘ T.restrict) := by
      rw [PMF.map_comp]
    rw [hcomp]
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Function.comp_apply, funext_iff, Finset.restrict, Subtype.forall, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff]
    exact ⟨fun h i ⟨hij, hiT⟩ => h i hiT hij, fun h i hiT hij => h i ⟨hij, hiT⟩⟩
  simp_rw [hcongr] at hhan
  rwa [← Finset.sum_coe_sort T fun j => entropy (P.map (T.erase j).restrict)]

/-- **Full Han's inequality chain ([CoverThomas2006], Theorem 17.6.1):** for `1 ≤ k` and
`k + 1 ≤ |ι|`, the average per-coordinate entropy over size-`(k + 1)` subsets is at most that
over size-`k` subsets. -/
theorem han_chain_powersetCard [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card ι) :
    (∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), entropy (P.map T.restrict)) /
        ((k + 1 : ℝ) * (Nat.choose (Fintype.card ι) (k + 1) : ℝ)) ≤
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard k, entropy (P.map S.restrict)) /
        ((k : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ)) := by
  classical
  have hsum_le :
      (k : ℝ) * ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), entropy (P.map T.restrict) ≤
        ((Fintype.card ι - k : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, entropy (P.map S.restrict) := by
    rw [Finset.mul_sum, ← sum_powersetCard_erase (fun A => entropy (P.map A.restrict)) k]
    exact Finset.sum_le_sum fun T hT => han_term_le P (Finset.mem_powersetCard.mp hT).2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk_pos : (0 : ℝ) < (Fintype.card ι - k : ℕ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - k)
  have hch_k : (0 : ℝ) < Nat.choose (Fintype.card ι) k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card ι)
  have hid : (k + 1 : ℝ) * (Nat.choose (Fintype.card ι) (k + 1) : ℝ) =
      ((Fintype.card ι - k : ℕ) : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ) := by
    have hnat : (k + 1) * Nat.choose (Fintype.card ι) (k + 1) =
        (Fintype.card ι - k) * Nat.choose (Fintype.card ι) k := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    exact_mod_cast hnat
  rw [hid, div_le_div_iff₀ (mul_pos hnk_pos hch_k) (mul_pos hk_pos hch_k)]
  nlinarith

/-- **Subadditivity of entropy**: the entropy of a tuple is at most the sum of the entropies of
its coordinates ([CoverThomas2006], Theorem 2.6.6). -/
theorem entropy_le_sum_entropy_map_eval [Fintype ι] (P : PMF (∀ i, α i)) :
    entropy P ≤ ∑ i, entropy (P.map fun x => x i) := by
  classical
  have h := mul_entropy_le_sum_entropy_map_restrict P (fun i => {i}) (k := 1) fun i => by
    have hf : (univ.filter fun j => i ∈ ({j} : Finset ι)) = {i} := by
      ext
      simp [eq_comm]
    rw [hf, card_singleton]
  have heval (i : ι) :
      entropy (P.map ({i} : Finset ι).restrict) = entropy (P.map fun x => x i) := by
    have hmap : P.map (fun x => x i) =
        (P.map ({i} : Finset ι).restrict).map (fun y => y ⟨i, mem_singleton_self i⟩) := by
      rw [PMF.map_comp]
      rfl
    rw [hmap]
    refine (entropy_map_of_injective _ fun _ _ hyz => funext fun ⟨_, hj⟩ => ?_).symm
    obtain rfl := mem_singleton.mp hj
    exact hyz
  simpa only [Nat.cast_one, one_mul, heval] using h

end Cslib.Probability.PMF

namespace Cslib.Finset

open Cslib.Probability.PMF

variable {ι : Type*} {α : ι → Type*} [∀ i, Finite (α i)]

/-- **Shearer's lemma for counting**: if every coordinate lies in at least `k ≥ 1` of the sets
`S j`, the `k`-th power of the size of a finite set of tuples is at most the product of the sizes
of its restrictions to the sets `S j`. For Boolean coordinates this bounds a family of sets by
its traces. -/
theorem card_pow_le_prod_card_image_restrict [Finite ι] [DecidableEq ι]
    [∀ i, DecidableEq (α i)] {J : Type*} [Fintype J] (A : Finset (∀ i, α i))
    (S : J → Finset ι) {k : ℕ} (hk0 : 0 < k) (hk : ∀ i, k ≤ #{j | i ∈ S j}) :
    #A ^ k ≤ ∏ j, #(A.image (S j).restrict) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [zero_pow hk0.ne']
  have h := (entropy_uniformOfFinset A hA ▸
    mul_entropy_le_sum_entropy_map_restrict (uniformOfFinset A hA) S hk).trans
      (sum_le_sum fun j _ => entropy_le_logb_card_of_support_subset _ (by
        rw [PMF.support_map, Finset.coe_image]
        exact Set.image_mono fun x hx => (mem_support_uniformOfFinset_iff hA x).mp hx))
  have himage (j : J) : 0 < #(A.image (S j).restrict) := (hA.image _).card_pos
  rw [← Real.logb_pow, ← Real.logb_prod _ _ (fun j _ => by exact_mod_cast (himage j).ne')] at h
  exact_mod_cast (Real.logb_le_logb (b := 2) (by norm_num)
    (by exact_mod_cast pow_pos hA.card_pos k)
    (prod_pos fun j _ => by exact_mod_cast himage j)).mp h

end Cslib.Finset
