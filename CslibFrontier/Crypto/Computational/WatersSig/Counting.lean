/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Waters (2005) Standard-Model Signatures: Integer-Programming Counting Bounds

This module establishes the combinatorial and probabilistic core of Waters' abort-free CDH
reduction (Waters, EUROCRYPT 2005): for query bound `Q`, modulus `m ≥ 2 * Q`, and range `K > n`,
evaluating `F(M) = x' + ∑_{M[i]=true} x_i - k * m` over uniform
`(k, x', x) : Fin K × Fin m × (Fin n → Fin m)` satisfies `F(M*) = 0` and `∀ M ∈ queried, F(M) ≠ 0`
with probability at least `1 / (2 * K * m)`, and `F(M) = 0` in `ℤ` agrees with `0` modulo `p`
whenever `K * m ≤ p`.

## Main definitions

* `Cslib.Crypto.Waters.watersFNatSum`, `Cslib.Crypto.Waters.watersF`: unsigned sum and signed
  Waters integer-programming exponent `F(M)`.
* `Cslib.Crypto.Waters.watersJ`, `Cslib.Crypto.Waters.watersJMod`: field-level and natural
  modular Waters mask sums `J(M)`.

## Main results

* `Cslib.Crypto.Waters.watersFNatSum_lt`, `Cslib.Crypto.Waters.watersF_intCast_eq_zero_iff`:
  magnitude bound `< (n + 1) * m` and zero-equivalence modulo `p ≥ K * m`.
* `Cslib.Crypto.Waters.prob_watersF_eq_zero`, `Cslib.Crypto.Waters.prob_watersF_pair_eq_zero_le`:
  exact single-message hit probability `1 / (K * m)` and pairwise collision bound `1 / (K * m * m)`.
* `Cslib.Crypto.Waters.inv_le_prob_watersGood`: union-bound lower bound `1 / (2 * K * m)` on the
  abort-free good event `F(M*) = 0 ∧ ∀ M ∈ queried, F(M) ≠ 0`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Cslib.Probability
open scoped ENNReal

/-- Unsigned Waters sum `x' + ∑_{M[i]=true} x_i` on natural coefficients. -/
@[expose] def watersFNatSum (x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℕ :=
  x' + (msg.zip xs).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0

/-- Signed Waters exponent `F(M) = x' + ∑_{M[i]=true} x_i - k * m` in `ℤ`. -/
@[expose] def watersF (m k x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℤ :=
  (watersFNatSum x' xs msg : ℤ) - (k : ℤ) * (m : ℤ)

/-- Waters field mask `J(M) = y' + ∑_{M[i]=true} y_i` in `ZMod p`. -/
@[expose] def watersJ {p : ℕ} (y' : ZMod p) (ys : List (ZMod p)) (msg : List Bool) : ZMod p :=
  (msg.zip ys).foldl (fun acc t => if t.1 then acc + t.2 else acc) y'

/-- Natural Waters mask sum `(y' + ∑_{M[i]=true} y_i) % p`. -/
@[expose] def watersJMod (y' : ℕ) (ys : List ℕ) (p : ℕ) (msg : List Bool) : ℕ :=
  (msg.zip ys).foldl (fun acc t => if t.1 then (acc + t.2) % p else acc) (y' % p)

/-- Congruence connecting natural `watersJMod` to `ZMod p` arithmetic in `watersJ`. -/
theorem watersJMod_cast_eq {p : ℕ} (y' : ℕ) (ys : List ℕ) (msg : List Bool) :
    (watersJMod y' ys p msg : ZMod p) =
      watersJ (y' : ZMod p) (ys.map (Nat.cast : ℕ → ZMod p)) msg := by
  have gen : ∀ (acc : ℕ) (m : List Bool) (y : List ℕ),
      (((m.zip y).foldl (fun (a : ℕ) (t : Bool × ℕ) =>
          if t.1 then (a + t.2) % p else a) (acc % p) : ℕ) : ZMod p) =
        (m.zip (y.map (Nat.cast : ℕ → ZMod p))).foldl
          (fun a t => if t.1 then a + t.2 else a) (acc : ZMod p) := by
    intro acc m y
    induction m generalizing acc y with
    | nil => simp [ZMod.natCast_mod]
    | cons b m ih =>
      cases y with
      | nil => simp [ZMod.natCast_mod]
      | cons v y =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        cases b
        · exact ih acc y
        · have h := ih ((acc % p + v) % p) y
          rw [Nat.mod_mod_of_dvd _ (dvd_refl p)] at h
          simp only [↓reduceIte, h]
          congr 1
          simp only [Nat.cast_add, ZMod.natCast_mod]
  exact gen y' msg ys

private theorem foldl_nat_waters_le (m init : ℕ) (msg : List Bool) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < m) :
    (msg.zip xs).foldl (fun acc p => if p.1 then acc + p.2 else acc) init ≤
      init + xs.length * (m - 1) := by
  induction msg generalizing init xs with
  | nil => simp
  | cons b msg ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hx : x < m := hxs x List.mem_cons_self
      have hxs' : ∀ y ∈ xs, y < m := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      cases b with
      | false => exact (ih init xs hxs').trans (by omega)
      | true =>
        simp only [↓reduceIte]
        have := ih (init + x) xs hxs'
        omega

/-- Every prefix/total value of `watersFNatSum` on coefficients below `m` is `< (n + 1) * m`. -/
theorem watersFNatSum_lt {m n x' : ℕ} (hx' : x' < m) (xs : List ℕ)
    (hlen : xs.length = n) (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFNatSum x' xs msg < (n + 1) * m := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hx'
  have hfold := foldl_nat_waters_le m 0 msg xs hxs
  unfold watersFNatSum
  rw [hlen] at hfold
  have hmul : n * (m - 1) + m ≤ (n + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.sub_le m 1)) m
  omega

/-- When `K * m ≤ p`, modular vanishing `(watersF m k x' xs msg : ZMod p) = 0` is equivalent to
exact integer vanishing `watersF m k x' xs msg = 0`. -/
theorem watersF_intCast_eq_zero_iff {p n K m k x' : ℕ} (hp : K * m ≤ p)
    (hk : k < K) (hnK : n < K) (hx' : x' < m) (xs : List ℕ) (hlen : xs.length = n)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    (watersF m k x' xs msg : ZMod p) = 0 ↔ watersF m k x' xs msg = 0 := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hx'
  constructor
  · intro hz
    have hsum := watersFNatSum_lt hx' xs hlen hxs msg
    have hdvd : (p : ℤ) ∣ watersF m k x' xs msg :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    rcases hdvd with ⟨c, hc⟩
    have hpos : watersF m k x' xs msg < (p : ℤ) := by
      have h1 : (watersFNatSum x' xs msg : ℤ) < ((n + 1 : ℕ) : ℤ) * (m : ℤ) := by
        exact_mod_cast hsum
      have h2 : ((n + 1 : ℕ) : ℤ) * (m : ℤ) ≤ (K : ℤ) * (m : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right m hnK
      have h3 : (K : ℤ) * (m : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      unfold watersF
      have : 0 ≤ (k : ℤ) * (m : ℤ) := by positivity
      linarith
    have hneg : -(p : ℤ) < watersF m k x' xs msg := by
      have h1 : (k : ℤ) * (m : ℤ) < (K : ℤ) * (m : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hk hm
      have h3 : (K : ℤ) * (m : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      unfold watersF
      have : (0 : ℤ) ≤ watersFNatSum x' xs msg := Nat.cast_nonneg _
      linarith
    have hp_pos : (0 : ℤ) < p := by
      have : 0 < K * m := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) hm
      exact_mod_cast Nat.lt_of_lt_of_le this hp
    rw [hc] at hpos hneg
    have hc0 : c = 0 := by
      by_contra hne
      rcases Int.lt_trichotomy c 0 with hcneg | rfl | hcpos
      · have hle : (p : ℤ) * c ≤ -(p : ℤ) := by nlinarith
        linarith
      · exact hne rfl
      · have hge : (p : ℤ) ≤ (p : ℤ) * c := by nlinarith
        linarith
    rw [hc, hc0, mul_zero]
  · intro h
    simp [h]

private theorem watersF_eq_zero_iff_unique {n K m : ℕ} (hm : 0 < m)
    (k : Fin K) (x' : Fin m) (x : Fin n → Fin m) (msg : List Bool) :
    let R := (msg.zip (List.ofFn fun i => (x i).val)).foldl
      (fun acc p => if p.1 then acc + p.2 else acc) 0
    watersF m k.val x'.val (List.ofFn fun i => (x i).val) msg = 0 ↔
      x'.val = (m - R % m) % m ∧ k.val = (x'.val + R) / m := by
  intro R
  have hdef : watersF m k.val x'.val (List.ofFn fun i => (x i).val) msg = 0 ↔
      x'.val + R = k.val * m := by
    unfold watersF watersFNatSum
    omega
  rw [hdef]
  constructor
  · intro heq
    have hmod : (x'.val + R) % m = 0 := by rw [heq, Nat.mul_mod_left]
    have hx' : x'.val = (m - R % m) % m := by
      by_cases hr : R % m = 0
      · have hxmod : x'.val % m = 0 := by
          have hadd := Nat.add_mod x'.val R m
          rw [hr, add_zero, Nat.mod_mod] at hadd
          rw [← hadd, hmod]
        rw [Nat.mod_eq_of_lt x'.isLt] at hxmod
        simp [hr, hxmod]
      · have hxmod : (x'.val + R % m) % m = 0 := by
          have hadd := Nat.add_mod x'.val R m
          rw [Nat.mod_eq_of_lt x'.isLt] at hadd
          rw [← hadd]
          exact hmod
        have hsum2 : x'.val + R % m = m := by
          have h1 : x'.val + R % m < 2 * m := by
            have := Nat.mod_lt R hm
            omega
          have h2 : 0 < x'.val + R % m := by omega
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hxmod
          have ht1 : t = 1 := by
            rcases t with _ | _ | t <;> simp_all
            nlinarith
          rw [ht, ht1, mul_one]
        have hlt : m - R % m < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
    refine ⟨hx', ?_⟩
    rw [heq, Nat.mul_div_left _ hm]
  · rintro ⟨hx', hk⟩
    have hdvd : (x'.val + R) % m = 0 := by
      rw [hx']
      by_cases hr : R % m = 0
      · simp [hr]
      · have hlt : m - R % m < m := by omega
        have hadd : m - R % m + R % m = m := Nat.sub_add_cancel (Nat.mod_lt R hm).le
        rw [Nat.mod_eq_of_lt hlt, Nat.add_mod (m - R % m) R m,
          Nat.mod_eq_of_lt hlt, hadd, Nat.mod_self]
    rw [hk, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)]

private theorem prob_watersF_eq_zero_for_fixed_x {n K m : ℕ} [NeZero K] [NeZero m]
    (hm : 0 < m) (hnK : n < K) (msg : List Bool) (x : Fin n → Fin m) :
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        PMF.pure (decide (watersF m k.val x'.val
          (List.ofFn fun i => (x i).val) msg = 0))) true = (1 : ℝ≥0∞) / (K * m) := by
  let R := (msg.zip (List.ofFn fun i => (x i).val)).foldl
    (fun acc p => if p.1 then acc + p.2 else acc) 0
  let x'0 : Fin m := ⟨(m - R % m) % m, Nat.mod_lt _ hm⟩
  have hk0lt : (x'0.val + R) / m < K := by
    have hsum : x'0.val + R < (n + 1) * m := watersFNatSum_lt x'0.isLt _ List.length_ofFn
      (fun v hv => by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hv; exact (x i).isLt) msg
    have hdiv := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hsum)
    omega
  let k0 : Fin K := ⟨(x'0.val + R) / m, hk0lt⟩
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
    tsum_fintype, eq_comm (a := true), decide_eq_true_eq]
  rw [Finset.sum_eq_single k0]
  · rw [Finset.sum_eq_single x'0]
    · have htrue := (watersF_eq_zero_iff_unique hm k0 x'0 x msg).mpr ⟨rfl, rfl⟩
      simp only [htrue, ↓reduceIte, mul_one]
      rw [← ENNReal.mul_inv (Or.inl (NeZero.natCast_ne K ℝ≥0∞)) (Or.inl (ENNReal.natCast_ne_top K)),
        one_div]
    · intro x' _ hxne
      have hfalse : ¬ watersF m k0.val x'.val (List.ofFn fun i => (x i).val) msg = 0 := fun h =>
        hxne (Fin.ext ((watersF_eq_zero_iff_unique hm k0 x' x msg).mp h).1)
      simp [hfalse]
    · intro hx0; exact False.elim (hx0 (Finset.mem_univ _))
  · intro k _ hkne
    have hsum0 : (∑ x' : Fin m, ((m : ℝ≥0∞)⁻¹ *
        if watersF m k.val x'.val (List.ofFn fun i => (x i).val) msg = 0 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun x' _ => by
        have hfalse : ¬ watersF m k.val x'.val (List.ofFn fun i => (x i).val) msg = 0 := by
          intro h
          have heq := (watersF_eq_zero_iff_unique hm k x' x msg).mp h
          have hx' : x' = x'0 := Fin.ext heq.1
          subst hx'
          exact hkne (Fin.ext heq.2)
        simp [hfalse]
    rw [hsum0, mul_zero]
  · intro hk0; exact False.elim (hk0 (Finset.mem_univ _))

/-- Single-message zero-hit probability: `Pr[F(msg) = 0] = 1 / (K * m)`. -/
theorem prob_watersF_eq_zero (n K m : ℕ) [NeZero K] [NeZero m] (hnK : n < K)
    (msg : List Bool) :
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (watersF m k.val x'.val
            (List.ofFn fun i => (x i).val) msg = 0))) true =
      (1 : ℝ≥0∞) / (K * m) := by
  have hm : 0 < m := NeZero.pos m
  have hinner_comm : ∀ k : Fin K,
      ((PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (watersF m k.val x'.val
            (List.ofFn fun i => (x i).val) msg = 0))) =
      ((PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          PMF.pure (decide (watersF m k.val x'.val
            (List.ofFn fun i => (x i).val) msg = 0))) :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hinner_comm]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply, prob_watersF_eq_zero_for_fixed_x hm hnK msg]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private def watersRestSum {n m : ℕ} (i₀ : Fin n) (y : {i : Fin n // i ≠ i₀} → Fin m)
    (msg : List Bool) : ℕ :=
  ∑ i : Fin n, if h : i = i₀ then 0 else if msg[i.val]?.getD false then (y ⟨i, h⟩).val else 0

private theorem watersFNatSum_sliceEquiv_split {n m : ℕ} (i₀ : Fin n)
    (y : {i : Fin n // i ≠ i₀} → Fin m) (v : Fin m) {msg : List Bool} (hmlen : msg.length = n) :
    let x := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm (v, y)
    (msg.zip (List.ofFn fun i => (x i).val)).foldl
      (fun acc p => if p.1 then acc + p.2 else acc) 0 =
      (if msg[i₀.val] then v.val else 0) + watersRestSum i₀ y msg := by
  intro x
  have hzip : (msg.zip (List.ofFn fun i => (x i).val)) =
      (List.finRange n).map fun i : Fin n => (msg[i.val]'(hmlen.symm ▸ i.isLt), (x i).val) :=
    List.ext_getElem (by simp [hmlen]) fun k hk1 _ => by
      simp [List.getElem_zip, List.getElem_ofFn, List.getElem_finRange]
  have hfold : ∀ (l : List (Fin n)) (init : ℕ),
      (l.map fun i => (msg[i.val]'(hmlen.symm ▸ i.isLt), (x i).val)).foldl
        (fun acc p => if p.1 then acc + p.2 else acc) init =
        init + (l.map fun i => if msg[i.val] then (x i).val else 0).sum := by
    intro l init
    induction l generalizing init with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      cases hbi : msg[i.val]
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega
      · simp only [↓reduceIte, ih]; omega
  have hR : (msg.zip (List.ofFn fun i => (x i).val)).foldl
      (fun acc p => if p.1 then acc + p.2 else acc) 0 =
      ∑ i : Fin n, if msg[i.val] then (x i).val else 0 := by
    rw [hzip]
    simpa [Fin.sum_univ_def] using hfold (List.finRange n) 0
  rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : (∑ i ∈ Finset.univ.erase i₀, if msg[i.val] then (x i).val else 0) =
      watersRestSum i₀ y msg := by
    unfold watersRestSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hilt : i.val < msg.length := hmlen.symm ▸ i.isLt
    simp [x, Equiv.piSplitAt_symm_apply, hne, List.getElem?_eq_getElem hilt]
  rw [hrest]
  simp [x, Equiv.piSplitAt_symm_apply]

private theorem exists_diff_idx {n : ℕ} {m1 m2 : List Bool} (h1 : m1.length = n)
    (h2 : m2.length = n) (hne : m1 ≠ m2) :
    ∃ i₀ : Fin n, m1[i₀.val] ≠ m2[i₀.val] := by
  by_contra h
  push Not at h
  apply hne
  exact List.ext_getElem (h1.trans h2.symm) fun i hi1 _ => h ⟨i, h1 ▸ hi1⟩

private theorem watersF_fold_eq_of_pair_zero {n K m : ℕ} (k : Fin K) (x' : Fin m)
    (x : Fin n → Fin m) {m1 m2 : List Bool}
    (h1 : watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0)
    (h2 : watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0) :
    (m1.zip (List.ofFn fun i => (x i).val)).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 =
      (m2.zip (List.ofFn fun i => (x i).val)).foldl
        (fun acc p => if p.1 then acc + p.2 else acc) 0 := by
  unfold watersF watersFNatSum at h1 h2
  push_cast at h1 h2
  exact Nat.cast_injective (R := ℤ) (by linarith)

private theorem prob_watersF_pair_slice_uniq {n K m : ℕ} (hm : 0 < m)
    {m1 m2 : List Bool} (hm1 : m1.length = n) (hm2 : m2.length = n) (i₀ : Fin n)
    (hdiff : m1[i₀.val] ≠ m2[i₀.val]) (y : {i : Fin n // i ≠ i₀} → Fin m) :
    let split := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm
    ∀ t₁ t₂ : Fin K × Fin m × Fin m,
      (watersF m t₁.1.val t₁.2.1.val (List.ofFn fun i => (split (t₁.2.2, y) i).val) m1 = 0 ∧
        watersF m t₁.1.val t₁.2.1.val (List.ofFn fun i => (split (t₁.2.2, y) i).val) m2 = 0) →
      (watersF m t₂.1.val t₂.2.1.val (List.ofFn fun i => (split (t₂.2.2, y) i).val) m1 = 0 ∧
        watersF m t₂.1.val t₂.2.1.val (List.ofFn fun i => (split (t₂.2.2, y) i).val) m2 = 0) →
      t₁ = t₂ := by
  intro split ⟨k₁, x'₁, v₁⟩ ⟨k₂, x'₂, v₂⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
  have hv : v₁ = v₂ := by
    have hR1 := watersF_fold_eq_of_pair_zero k₁ x'₁ (split (v₁, y)) ha1 ha2
    have hR2 := watersF_fold_eq_of_pair_zero k₂ x'₂ (split (v₂, y)) hb1 hb2
    rw [watersFNatSum_sliceEquiv_split i₀ y v₁ hm1,
      watersFNatSum_sliceEquiv_split i₀ y v₁ hm2] at hR1
    rw [watersFNatSum_sliceEquiv_split i₀ y v₂ hm1,
      watersFNatSum_sliceEquiv_split i₀ y v₂ hm2] at hR2
    cases hm1b : m1[i₀.val] <;> cases hm2b : m2[i₀.val] <;>
      simp_all only [↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true]
    all_goals exact Fin.ext (by omega)
  subst hv
  have ha := (watersF_eq_zero_iff_unique hm k₁ x'₁ (split (v₁, y)) m1).mp ha1
  have hb := (watersF_eq_zero_iff_unique hm k₂ x'₂ (split (v₁, y)) m1).mp hb1
  have hx' : x'₁ = x'₂ := Fin.ext (ha.1.trans hb.1.symm)
  subst hx'
  exact Prod.ext (Fin.ext (ha.2.trans hb.2.symm)) rfl

private theorem prob_watersF_pair_slice_le {n K m : ℕ} [NeZero K] [NeZero m] (hm : 0 < m)
    {m1 m2 : List Bool} (hm1 : m1.length = n) (hm2 : m2.length = n) (i₀ : Fin n)
    (hdiff : m1[i₀.val] ≠ m2[i₀.val]) (y : {i : Fin n // i ≠ i₀} → Fin m) :
    let split := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin m)).bind fun v =>
          let x := split (v, y)
          PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0 ∧
            watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0))) true ≤
      (1 : ℝ≥0∞) / (K * m * m) := by
  intro split
  let P : Fin K × Fin m × Fin m → Prop := fun t =>
    watersF m t.1.val t.2.1.val (List.ofFn fun i => (split (t.2.2, y) i).val) m1 = 0 ∧
    watersF m t.1.val t.2.1.val (List.ofFn fun i => (split (t.2.2, y) i).val) m2 = 0
  have huniq := prob_watersF_pair_slice_uniq (K := K) hm hm1 hm2 i₀ hdiff y
  classical
  have hgoal : ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin m)).bind fun v =>
          let x := split (v, y)
          PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0 ∧
            watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0))) true =
      ∑ t : Fin K × Fin m × Fin m,
        ((K : ℝ≥0∞) * m * m)⁻¹ * (if P t then 1 else 0) := by
    have hinv : ((K : ℝ≥0∞) * ((m : ℝ≥0∞) * m))⁻¹ =
        (K : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv (Or.inl (NeZero.natCast_ne K ℝ≥0∞)) (Or.inl (ENNReal.natCast_ne_top K)),
        ENNReal.mul_inv (Or.inl (NeZero.natCast_ne m ℝ≥0∞)) (Or.inl (ENNReal.natCast_ne_top m))]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
      tsum_fintype, eq_comm (a := true), decide_eq_true_eq, Fintype.sum_prod_type, Finset.mul_sum,
      mul_assoc, hinv, P]
  rw [hgoal]
  by_cases hex : ∃ t₀, P t₀
  · obtain ⟨t₀, ht₀⟩ := hex
    rw [Finset.sum_eq_single t₀]
    · simp [ht₀, one_div]
    · intro t _ hne
      have hneg : ¬P t := fun ht => hne (huniq t t₀ ht ht₀)
      simp [hneg]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · push Not at hex; simp [hex]

/-- Pairwise collision bound for distinct `n`-bit messages:
`Pr[F(m1) = 0 ∧ F(m2) = 0] ≤ 1 / (K * m^2)`. -/
theorem prob_watersF_pair_eq_zero_le (n K m : ℕ) [NeZero K] [NeZero m]
    {m1 m2 : List Bool} (hm1 : m1.length = n) (hm2 : m2.length = n) (hne : m1 ≠ m2) :
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0 ∧
            watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0))) true ≤
      (1 : ℝ≥0∞) / (K * m * m) := by
  have hm : 0 < m := NeZero.pos m
  obtain ⟨i₀, hdiff⟩ := exists_diff_idx hm1 hm2 hne
  let split := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm
  have hpi : ∀ k : Fin K, ∀ x' : Fin m,
      ((PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
        PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0 ∧
          watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0))) =
      ((PMF.uniformOfFintype ({i : Fin n // i ≠ i₀} → Fin m)).bind fun y =>
        (PMF.uniformOfFintype (Fin m)).bind fun v =>
          PMF.pure (decide (watersF m k.val x'.val
              (List.ofFn fun i => (split (v, y) i).val) m1 = 0 ∧
            watersF m k.val x'.val
              (List.ofFn fun i => (split (v, y) i).val) m2 = 0))) := by
    intro k x'
    rw [PMF.bind_comm (PMF.uniformOfFintype ({i : Fin n // i ≠ i₀} → Fin m))]
    relabel_uniform ← split
  simp_rw [hpi]
  have hswap1 : ∀ k : Fin K,
      ((PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype ({i : Fin n // i ≠ i₀} → Fin m)).bind fun y =>
          (PMF.uniformOfFintype (Fin m)).bind fun v =>
            PMF.pure (decide (watersF m k.val x'.val
                (List.ofFn fun i => (split (v, y) i).val) m1 = 0 ∧
              watersF m k.val x'.val
                (List.ofFn fun i => (split (v, y) i).val) m2 = 0))) =
      ((PMF.uniformOfFintype ({i : Fin n // i ≠ i₀} → Fin m)).bind fun y =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin m)).bind fun v =>
            PMF.pure (decide (watersF m k.val x'.val
                (List.ofFn fun i => (split (v, y) i).val) m1 = 0 ∧
              watersF m k.val x'.val
                (List.ofFn fun i => (split (v, y) i).val) m2 = 0))) :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hswap1]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply]
  refine le_trans (tsum_le_tsum fun y =>
    mul_le_mul' le_rfl (prob_watersF_pair_slice_le hm hm1 hm2 i₀ hdiff y)) ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem toReal_uniform_tuple {n K m : ℕ} [NeZero K] [NeZero m]
    (P : Fin K × Fin m × (Fin n → Fin m) → Prop) [DecidablePred P] :
    (((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (P (k, x', x)))) true).toReal =
      ∑ t : Fin K × Fin m × (Fin n → Fin m),
        (K : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m : ℝ)⁻¹ ^ n * (if P t then 1 else 0) := by
  have heq : ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (P (k, x', x)))) true =
      ∑ t : Fin K × Fin m × (Fin n → Fin m),
        ((K : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ ^ n) * (if P t then 1 else 0) := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
      tsum_fintype, eq_comm (a := true), decide_eq_true_eq, Fintype.sum_prod_type, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]
    simp_rw [Finset.mul_sum, mul_assoc]
  have _ : (K : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (NeZero.natCast_ne K ℝ≥0∞)
  have _ : (m : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (NeZero.natCast_ne m ℝ≥0∞)
  rw [heq]
  ennreal_to_real

private theorem watersGood_indicator_pt {n K m : ℕ}
    (Mstar : List Bool) (queried : List (List Bool))
    (t : Fin K × Fin m × (Fin n → Fin m)) :
    let f (M : List Bool) : Prop :=
      watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0
    (if f Mstar then (1 : ℝ) else 0) -
        (queried.map fun M => if f Mstar ∧ f M then (1 : ℝ) else 0).sum ≤
      if f Mstar ∧ ∀ M ∈ queried, ¬ f M then (1 : ℝ) else 0 := by
  intro f
  by_cases h0 : f Mstar
  · by_cases hall : ∀ M ∈ queried, ¬ f M
    · have hsum0 : (queried.map fun M => if f Mstar ∧ f M then (1 : ℝ) else 0).sum = 0 :=
        List.sum_eq_zero fun r hr => by
          obtain ⟨M, hMq, rfl⟩ := List.mem_map.mp hr; simp [hall M hMq]
      rw [ite_eq_left h0, ite_eq_left ⟨h0, hall⟩, hsum0]; norm_num
    · push Not at hall
      obtain ⟨M, hMq, hM0⟩ := hall
      have h1le : (1 : ℝ) ≤ (queried.map fun M => if f Mstar ∧ f M then (1 : ℝ) else 0).sum :=
        List.single_le_sum (fun r hr => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨M, hMq, by simp [h0, hM0]⟩)
      rw [ite_eq_left h0, ite_eq_right fun h => h.2 M hMq hM0]; linarith
  · have hsum_nonneg : (0 : ℝ) ≤ (queried.map fun M =>
        if f Mstar ∧ f M then (1 : ℝ) else 0).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; split_ifs <;> norm_num
    rw [ite_eq_right h0, ite_eq_right fun h => h0 h.1]; linarith

private theorem watersGood_sum_sub_le {n K m : ℕ} (w : ℝ) (hw0 : 0 ≤ w)
    (Mstar : List Bool) (queried : List (List Bool)) :
    (∑ t : Fin K × Fin m × (Fin n → Fin m), w *
      if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 then 1 else 0) -
      (queried.map fun M => ∑ t : Fin K × Fin m × (Fin n → Fin m), w *
        if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
          watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0 then 1
        else 0).sum ≤
      ∑ t : Fin K × Fin m × (Fin n → Fin m), w *
        if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
          ∀ M ∈ queried, watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M ≠ 0
          then 1 else 0 := by
  have hswap : ∀ l : List (List Bool),
      ∑ t : Fin K × Fin m × (Fin n → Fin m), w * (l.map fun M =>
        if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
          watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0 then (1 : ℝ)
        else 0).sum =
        (l.map fun M => ∑ t : Fin K × Fin m × (Fin n → Fin m), w *
          if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
            watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0 then (1 : ℝ)
          else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
  rw [← hswap queried, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (watersGood_indicator_pt Mstar queried t) hw0

/-- **Abort-free Waters union bound**: for any `M*` of length `n` and any query list `queried` of
`n`-bit messages disjoint from `M*` with `2 * queried.length ≤ m`, the event
`F(M*) = 0 ∧ ∀ M ∈ queried, F(M) ≠ 0` occurs with probability at least `1 / (2 * K * m)`. -/
theorem inv_le_prob_watersGood {n K m : ℕ} [NeZero K] [NeZero m] (hnK : n < K)
    {Mstar : List Bool} (hMstar : Mstar.length = n)
    {queried : List (List Bool)} (hqLen : ∀ M ∈ queried, M.length = n)
    (hfresh : Mstar ∉ queried) (hqBound : 2 * queried.length ≤ m) :
    (1 : ℝ) / (2 * K * m) ≤
      (((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
            PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) Mstar = 0 ∧
              ∀ M ∈ queried,
                watersF m k.val x'.val (List.ofFn fun i => (x i).val) M ≠ 0))) true).toReal := by
  classical
  have hm : 0 < m := NeZero.pos m
  let w : ℝ := (K : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m : ℝ)⁻¹ ^ n
  have hsum_ge := watersGood_sum_sub_le (n := n) (K := K) (m := m) w (by positivity) Mstar queried
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hnK
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hstar_val : (∑ t : Fin K × Fin m × (Fin n → Fin m), w *
      if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 then 1 else 0) =
      (1 : ℝ) / (K * m) := by
    have h := congrArg ENNReal.toReal (prob_watersF_eq_zero n K m hnK Mstar)
    rw [toReal_uniform_tuple (fun t : Fin K × Fin m × (Fin n → Fin m) =>
      watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0)] at h
    simpa [w, one_div] using h
  have hpair_le : ∀ M ∈ queried, (∑ t : Fin K × Fin m × (Fin n → Fin m), w *
      if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
        watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0 then 1 else 0) ≤
      (1 : ℝ) / (K * m * m) := by
    intro M hMq
    have _ : ((1 : ℝ≥0∞) / (K * m * m)) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top
      (mul_ne_zero (mul_ne_zero (NeZero.natCast_ne K ℝ≥0∞) (NeZero.natCast_ne m ℝ≥0∞))
        (NeZero.natCast_ne m ℝ≥0∞))
    have h := prob_watersF_pair_eq_zero_le n K m hMstar (hqLen M hMq)
      (fun heq => hfresh (heq ▸ hMq))
    ennreal_to_real at h
    rw [toReal_uniform_tuple (fun t : Fin K × Fin m × (Fin n → Fin m) =>
      watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
        watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0)] at h
    simpa [w, one_div] using h
  have hqsum_le : (queried.map fun M => ∑ t : Fin K × Fin m × (Fin n → Fin m), w *
      if watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
        watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0 then 1 else 0).sum ≤
      (queried.length : ℝ) * ((1 : ℝ) / (K * m * m)) := by
    have h1 := List.sum_le_length_nsmul _ ((1 : ℝ) / (K * m * m)) fun r hr => by
      obtain ⟨M, hMq, rfl⟩ := List.mem_map.mp hr; exact hpair_le M hMq
    simpa [List.length_map, nsmul_eq_mul] using h1
  rw [toReal_uniform_tuple (fun t : Fin K × Fin m × (Fin n → Fin m) =>
    watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) Mstar = 0 ∧
      ∀ M ∈ queried, watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M ≠ 0)]
  have hqR : 2 * (queried.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqBound
  have hsub : (1 : ℝ) / (K * m) - (queried.length : ℝ) * ((1 : ℝ) / (K * m * m)) =
      (m - queried.length : ℝ) / (K * m * m) := by field_simp [hK.ne', hmR.ne']
  have harith : (1 : ℝ) / (2 * K * m) ≤ (m - queried.length : ℝ) / (K * m * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hkm : 0 < (K : ℝ) * m := by positivity
    nlinarith
  linarith [hstar_val, hqsum_le, hsum_ge, hsub, harith]

end Cslib.Crypto.Waters
