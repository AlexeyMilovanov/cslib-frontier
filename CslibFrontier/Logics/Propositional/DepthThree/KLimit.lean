/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.KLimit
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Logics.Propositional.DNF.LiteralSets

/-!
# Top-down depth-three lower bounds from high sensitivity

Using the `k`-limit neighbor bound (`BitString.card_not_kLimit_neighbors_le`), this module proves
top-down size lower bounds for unrestricted depth-three formulas computing Boolean functions with
many high-sensitivity inputs [Meir and Wigderson, Theorem 1.9][MeirWigderson2019], with explicit
exponent constant `γ = 1 / 2` via the tightened certificate bound of
[Smal and Talebanfard, Theorem 2][SmalTalebanfard2018].

For any AND of `m` DNF formulas with `K` distinct terms (as sets of literals) computing `f` and a
nonempty set `S` of false inputs of `f` each of sensitivity at least `s`, set `G = m + K`. If
`s - 1 > k (n - log₂ (|S| / G))`, some DNF `d` falsifies a subset `S' ⊆ S` of size at least
`|S| / G` while at least `|S'| / n` distinct `k`-limits `T` of `S'` satisfy `d`; some distinct term
of `d` then accepts at least `|T| / G ≥ |S| / (n G²)` inputs, so it depends on at most
`n - log₂ (|S| / (n G²))` variables and must have width exceeding `k`. Choosing `k = ⌈√s⌉₊` when
`|S| ≥ α · 2 ^ n` (`0 < α`, `s ≥ 0`) gives `m + K ≥ (α / n) · 2 ^ (√s / 2)`
(`DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq`), and by De Morgan duality the same lower
bound holds for ORs of CNF formulas when `f` has at least `α · 2 ^ n` true inputs of sensitivity at
least `s` (`CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq`). Because `K` counts distinct
bottom clauses or terms as literal sets, sharing bottom gates in a depth-three circuit only lowers
`m + K`.

## Main results

* `Cslib.Logic.PL.DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq`,
  `Cslib.Logic.PL.CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq`: Meir and Wigderson's
  `(α / n) · 2 ^ (γ √s)` depth-three lower bound with explicit constant `γ = 1 / 2`.

## References

* [J. Håstad, S. Jukna, P. Pudlák, *Top-down lower bounds for depth-three
  circuits*][HastadJuknaPudlak1995]
* [O. Meir, A. Wigderson, *Prediction from Partial Information and Hindsight, with Application to
  Circuit Lower Bounds*][MeirWigderson2019]
* [A. V. Smal, N. Talebanfard, *Prediction from partial information and hindsight, an alternative
  proof*][SmalTalebanfard2018]
-/

public section

namespace Cslib.Logic.PL

open Finset

variable {n : ℕ}

/-- A term on at most `k` distinct variables cannot accept a `k`-limit of `S'` while rejecting
every member of `S'`. -/
private theorem term_eval_false_of_isKLimit {k : ℕ} {S' : Finset (BitString n)} {t : Term (Fin n)}
    (ht : #(t.map Prod.fst).toFinset ≤ k) (hrej : ∀ x ∈ S', t.eval x = false) {y : BitString n}
    (hy : BitString.IsKLimit k S' y) : t.eval y = false := by
  refine Bool.eq_false_iff.mpr fun hty => ?_
  obtain ⟨x, hxS', hxy⟩ := hy (t.map Prod.fst).toFinset ht
  have htx : t.eval x = true := (Term.eval_eq_true_iff x t).mpr fun l hl => by
    rw [hxy l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))]
    exact (Term.eval_eq_true_iff y t).mp hty l hl
  exact Bool.false_ne_true ((hrej x hxS').symm.trans htx)

/-- A term accepting every member of a nonempty set `T' ⊆ {0, 1}^n` depends on at most
`n - log₂ |T'|` distinct variables. -/
private theorem card_vars_term_le_of_accepts (t : Term (Fin n)) {T' : Finset (BitString n)}
    (hT' : T'.Nonempty) (hacc : ∀ y ∈ T', t.eval y = true) :
    (#(t.map Prod.fst).toFinset : ℝ) ≤ n - Real.logb 2 #T' := by
  set Q := (t.map Prod.fst).toFinset
  have hcard : #T' ≤ 2 ^ (n - #Q) := by
    simpa only [Fintype.card_fin] using
      (BitString.card_le_of_forall_agree (S := T') (F := Q) fun y₁ h₁ y₂ h₂ i hi => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        exact ((Term.eval_eq_true_iff y₁ t).mp (hacc y₁ h₁) l hl).trans
          ((Term.eval_eq_true_iff y₂ t).mp (hacc y₂ h₂) l hl).symm)
  have hQle : #Q ≤ n := (card_le_univ Q).trans_eq (Fintype.card_fin n)
  have hlog : Real.logb 2 (#T' : ℝ) ≤ ((n - #Q : ℕ) : ℝ) :=
    (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hT'.card_pos)
      (Nat.cast_le (α := ℝ).mpr hcard)).trans_eq
      (by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one])
  rw [Nat.cast_sub hQle] at hlog
  linarith

/-- Pigeonhole averaging over a cover: if `B` covers a nonempty `A` with `#B ≤ M`, some `b ∈ B`
covers at least `#A / M` elements of `A`. -/
private theorem exists_mem_div_le_card_filter {α β : Type*}
    {A : Finset α} (hA : A.Nonempty) {B : Finset β} {P : β → α → Prop}
    [∀ b, DecidablePred (P b)] {M : ℝ} (hBM : (#B : ℝ) ≤ M)
    (hcov : ∀ a ∈ A, ∃ b ∈ B, P b a) :
    ∃ b ∈ B, (#A : ℝ) / M ≤ #{a ∈ A | P b a} := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀, -⟩ := hcov a₀ ha₀
  have hBne : B.Nonempty := ⟨b₀, hb₀⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by exact_mod_cast hBne.card_pos) hBM
  have hcover : (#A : ℝ) ≤ ∑ b ∈ B, (#{a ∈ A | P b a} : ℝ) := by
    have hsub : A ⊆ B.biUnion fun b => {a ∈ A | P b a} := fun a ha => by
      obtain ⟨b, hb, hba⟩ := hcov a ha
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, hba⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hle : (#B : ℝ) * (#A / M) ≤ #A :=
    (mul_le_mul_of_nonneg_right hBM (by positivity)).trans_eq (mul_div_cancel₀ _ hMpos.ne')
  exact exists_le_of_card_mul_le_sum hBne (hle.trans hcover)

/-- Lower bound on sensitive pairs leaving `S'` when every point in `S'` has sensitivity at least
`s`. -/
private theorem card_mul_le_card_sensitivePairs {s : ℝ} {f : BitString n → Bool}
    {S' : Finset (BitString n)} (hsens : ∀ x ∈ S', s ≤ BitString.sensitivityAt f x) :
    #S' * s ≤ #{p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1} := by
  have heq : #{p ∈ S' ×ˢ (univ : Finset (Fin n)) |
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1} =
      ∑ x ∈ S', BitString.sensitivityAt f x := by
    simp only [card_filter, sum_product, BitString.sensitivityAt, BitString.sensitiveCoords,
      BitString.IsSensitiveCoord]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    by_cases h : f (Function.update x i (!x i)) = f x <;> simp [h]
  rw [heq, Nat.cast_sum]
  exact (card_nsmul_le_sum S' _ s hsens).trans_eq' (nsmul_eq_mul _ _)

/-- **Single-DNF `k`-limit obstruction**: if a DNF `d` rejects every point of `S'` and accepts
every point of a nonempty set `T` of `k`-limits of `S'`, then
`k < n - log₂ (|T| / |(d.map List.toFinset).toFinset|)`. -/
private theorem DNF.lt_sub_logb_of_isKLimit {k : ℕ} {d : DNF (Fin n)}
    {S' T : Finset (BitString n)} (hTne : T.Nonempty)
    (hrej : ∀ x ∈ S', d.eval x = false)
    (hacc : ∀ y ∈ T, d.eval y = true ∧ BitString.IsKLimit k S' y) :
    (k : ℝ) < n - Real.logb 2 (#T / #(d.map List.toFinset).toFinset) := by
  set D := (d.map List.toFinset).toFinset
  obtain ⟨C, hCD, hT'card⟩ := exists_mem_div_le_card_filter hTne (B := D)
    (P := fun C y => ∀ l ∈ C, y l.1 = l.2) (M := #D) le_rfl fun y hy => by
      obtain ⟨t, htd, hty⟩ := (DNF.eval_eq_true_iff y d).mp (hacc y hy).1
      exact ⟨t.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem htd),
        fun l hl => (Term.eval_eq_true_iff y t).mp hty l (List.mem_toFinset.mp hl)⟩
  obtain ⟨t, htd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hCD)
  set T' := {y ∈ T | ∀ l ∈ t.toFinset, y l.1 = l.2}
  have hDpos : (0 : ℝ) < #D := by exact_mod_cast card_pos.mpr ⟨t.toFinset, hCD⟩
  have hTpos : (0 : ℝ) < #T := by exact_mod_cast hTne.card_pos
  have hT'pos : (0 : ℝ) < #T' := lt_of_lt_of_le (div_pos hTpos hDpos) hT'card
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (by exact_mod_cast hT'pos : 0 < #T')
  have hacc_t (y : BitString n) (hy : y ∈ T') : Term.eval y t = true :=
    (Term.eval_eq_true_iff y t).mpr fun l hl => (mem_filter.mp hy).2 l (List.mem_toFinset.mpr hl)
  have hrej_t (z : BitString n) (hz : z ∈ S') : Term.eval z t = false :=
    Bool.eq_false_iff.mpr fun htz => Bool.false_ne_true
      ((hrej z hz).symm.trans ((DNF.eval_eq_true_iff z d).mpr ⟨t, htd, htz⟩))
  have hk_lt : k < #(t.map Prod.fst).toFinset := Nat.lt_of_not_ge fun hle =>
    Bool.false_ne_true
      ((term_eval_false_of_isKLimit hle hrej_t (hacc y₀ (mem_filter.mp hy₀).1).2).symm.trans
        (hacc_t y₀ hy₀))
  have hvars := card_vars_term_le_of_accepts t ⟨y₀, hy₀⟩ hacc_t
  have hlog := Real.logb_le_logb_of_le one_lt_two (div_pos hTpos hDpos) hT'card
  linarith [show (k : ℝ) < #(t.map Prod.fst).toFinset by exact_mod_cast hk_lt]

/-- **Parameter-`k` tradeoff for unrestricted `Π₃` formulas** (intermediate step for
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019]): if an AND of `m` DNF formulas with `K`
distinct terms (as sets of literals) computes `f` on `n ≥ 1` bits, `G = m + K`, and `S` is a
nonempty set of false inputs of `f` each of sensitivity at least `s`, then for every `k : ℕ` either
`s - 1 ≤ k (n - log₂ (|S| / G))` or `k < n - log₂ (|S| / (n G²))`. -/
private theorem DNF.sub_one_le_or_lt_of_all_eval_eq {k : ℕ} (hn : 1 ≤ n) {s : ℝ}
    {f : BitString n → Bool} {S : Finset (BitString n)} (hSne : S.Nonempty)
    (hSzero : ∀ x ∈ S, f x = false) (hsens : ∀ x ∈ S, s ≤ BitString.sensitivityAt f x)
    {Gs : List (DNF (Fin n))} (hGs : ∀ x, (Gs.all fun d => d.eval x) = f x) :
    let G := Gs.length + #(Gs.flatten.map List.toFinset).toFinset
    s - 1 ≤ k * (n - Real.logb 2 (#S / G)) ∨
      (k : ℝ) < n - Real.logb 2 (#S / (n * (G : ℝ) ^ 2)) := by
  intro G
  by_contra! ⟨hgt_s, hle_k⟩
  -- Step 1: pick a DNF `d ∈ Gs` falsifying `S' ⊆ S` of size `≥ #S / G`
  obtain ⟨d, hdM, hS'card⟩ := exists_mem_div_le_card_filter hSne
    (B := Gs.toFinset) (P := fun d x => d.eval x = false) (M := G)
    (by exact_mod_cast (List.toFinset_card_le Gs).trans (Nat.le_add_right _ _)) fun x hx => by
      obtain ⟨d, hd, hdx⟩ := List.all_eq_false.mp ((hGs x).trans (hSzero x hx))
      exact ⟨d, List.mem_toFinset.mpr hd, Bool.eq_false_iff.mpr hdx⟩
  have hdGs : d ∈ Gs := List.mem_toFinset.mp hdM
  set S' := {x ∈ S | d.eval x = false}
  have hGpos : (0 : ℝ) < G := by
    exact_mod_cast (List.length_pos_of_mem hdGs).trans_le (Nat.le_add_right _ _)
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS'pos : (0 : ℝ) < #S' := lt_of_lt_of_le (div_pos hSpos hGpos) hS'card
  have hS'ne : S'.Nonempty := card_pos.mp (by exact_mod_cast hS'pos)
  -- Step 2: at least `#S'` sensitive pairs yield `k`-limits of `S'` accepted by `f`
  let flip (p : BitString n × Fin n) : BitString n := Function.update p.1 p.2 (!p.1 p.2)
  set A := {p ∈ S' ×ˢ (univ : Finset (Fin n)) |
    f (flip p) = true ∧ BitString.IsKLimit k S' (flip p)}
  have hA_ge : (#S' : ℝ) ≤ #A := by
    set Sens := {p ∈ S' ×ˢ (univ : Finset (Fin n)) | f (flip p) ≠ f p.1}
    set Bad := {p ∈ S' ×ˢ (univ : Finset (Fin n)) | ¬ BitString.IsKLimit k S' (flip p)}
    have hsub : Sens ⊆ A ∪ Bad := fun p hp => by
      obtain ⟨hpS', hne⟩ := mem_filter.mp hp
      have hfy := Bool.eq_true_of_not_eq_false
        (hSzero p.1 (mem_filter.mp (mem_product.mp hpS').1).1 ▸ hne)
      exact if hlim : BitString.IsKLimit k S' (flip p) then
        mem_union_left _ (mem_filter.mpr ⟨hpS', hfy, hlim⟩)
      else mem_union_right _ (mem_filter.mpr ⟨hpS', hlim⟩)
    have hSens := card_mul_le_card_sensitivePairs (S' := S') fun x hx =>
      hsens x (mem_filter.mp hx).1
    have hunion : (#Sens : ℝ) ≤ #A + #Bad := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le A Bad)
    have hlog := Real.logb_le_logb_of_le one_lt_two (div_pos hSpos hGpos) hS'card
    have hBad : (#Bad : ℝ) ≤ (k : ℝ) * #S' * (n - Real.logb 2 (#S / G)) :=
      (BitString.card_not_kLimit_neighbors_le S' hS'ne).trans (by gcongr)
    nlinarith
  -- Step 3: project `A` to `T = A.image flip` of size `≥ #S' / n` via `card_le_mul_card_image`
  set T := A.image flip
  have hAT : #A ≤ n * #T := Finset.card_le_mul_card_image A n fun y _ => by
    refine (card_image_of_injOn (f := Prod.snd) fun p₁ hp₁ p₂ hp₂ h12 =>
      Prod.ext (funext fun j => ?_) h12).symm.trans_le
        ((card_le_univ _).trans_eq (Fintype.card_fin n))
    have hflip : flip p₁ = flip p₂ := (mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm
    have hj := congrFun hflip j
    dsimp only [flip] at hj
    rw [h12] at hj
    rcases eq_or_ne j p₂.2 with rfl | hne <;> simp_all [Function.update_of_ne]
  have hT_ge : (#S' : ℝ) / n ≤ #T := (div_le_iff₀' hn_pos).mpr (hA_ge.trans (by exact_mod_cast hAT))
  have hTne : T.Nonempty :=
    card_pos.mp (by exact_mod_cast lt_of_lt_of_le (div_pos hS'pos hn_pos) hT_ge)
  -- Step 4: apply the single-DNF `k`-limit obstruction to `d` on `(S', T)`
  have hacc : ∀ y ∈ T, d.eval y = true ∧ BitString.IsKLimit k S' y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨-, hfy, hlim⟩ := mem_filter.mp hp
    exact ⟨List.all_eq_true.mp ((hGs _).trans hfy) d hdGs, hlim⟩
  have hobs := DNF.lt_sub_logb_of_isKLimit hTne (fun x hx => (mem_filter.mp hx).2) hacc
  set D := #(d.map List.toFinset).toFinset
  obtain ⟨y₀, hy₀⟩ := hTne
  obtain ⟨t₀, ht₀, -⟩ := (DNF.eval_eq_true_iff y₀ d).mp (hacc y₀ hy₀).1
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast card_pos.mpr ⟨t₀.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem ht₀)⟩
  have hdG : (D : ℝ) ≤ G := by
    exact_mod_cast (card_le_card fun C hC => by
      obtain ⟨t, htd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨t, List.mem_flatten.mpr ⟨d, hdGs, htd⟩, rfl⟩)).trans (Nat.le_add_left _ _)
  have hratio : (#S : ℝ) / (n * (G : ℝ) ^ 2) ≤ #T / D :=
    calc (#S : ℝ) / (n * (G : ℝ) ^ 2) = #S / G / n / G := by ring
      _ ≤ #S' / n / G := by gcongr
      _ ≤ #T / G := by gcongr
      _ ≤ #T / D := div_le_div_of_nonneg_left (by positivity) hDpos hdG
  linarith [Real.logb_le_logb_of_le one_lt_two (by positivity) hratio]

/-- **Top-down depth-three lower bound from high-sensitivity false inputs**
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019], with explicit constant `γ = 1 / 2` via
[Smal and Talebanfard, Theorem 2][SmalTalebanfard2018]: if `f : BitString n → Bool` (`n ≥ 1`) has
sensitivity at least `s ≥ 0` on at least `α · 2 ^ n` false inputs (`0 < α`), then any AND of `m`
DNF formulas with `K` distinct terms (as sets of literals) computing `f` satisfies
`(α / n) · 2 ^ (√s / 2) ≤ m + K`. Sharing bottom AND gates in a top-AND depth-three circuit only
lowers `K`, so `m + K` lower-bounds the circuit size. -/
theorem DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq (hn : 1 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hs : 0 ≤ s) {f : BitString n → Bool}
    (hdense : α * 2 ^ n ≤ #{x : BitString n | f x = false ∧ s ≤ BitString.sensitivityAt f x})
    {Gs : List (DNF (Fin n))} (hGs : ∀ x, (Gs.all fun d => d.eval x) = f x) :
    α / n * (2 : ℝ) ^ (√s / 2) ≤ Gs.length + #(Gs.flatten.map List.toFinset).toFinset := by
  set S : Finset (BitString n) := {x | f x = false ∧ s ≤ BitString.sensitivityAt f x}
  set K := #(Gs.flatten.map List.toFinset).toFinset
  set G : ℕ := Gs.length + K
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hdense))
  obtain ⟨hfx₀, hsx₀⟩ := (mem_filter.mp hx₀).2
  obtain ⟨d₀, hd₀, _⟩ := List.all_eq_false.mp ((hGs x₀).trans hfx₀)
  have hm1 : 1 ≤ Gs.length := List.length_pos_of_mem hd₀
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hαn : α / n ≤ 1 := (div_le_one (by positivity)).mpr <|
    ((mul_le_iff_le_one_left (by positivity)).mp <|
      hdense.trans (by simpa using Nat.cast_le (α := ℝ).mpr (card_le_univ S))).trans hn1
  rw [← (Nat.cast_add _ _ : (G : ℝ) = Gs.length + K)]
  -- small sensitivity (`0 ≤ s ≤ 4`): `G ≥ 1` at `s = 0`, and `G ≥ 2 ≥ 2 ^ (√s / 2)` for `0 < s ≤ 4`
  rcases hs.eq_or_lt with rfl | hs0
  · rw [Real.sqrt_zero, zero_div, Real.rpow_zero, mul_one]
    exact hαn.trans (by exact_mod_cast hm1.trans (Nat.le_add_right _ _))
  rcases le_or_gt s 4 with hs4 | hs4
  · obtain ⟨i, hi⟩ :=
      card_pos.mp (by exact_mod_cast hs0.trans_le hsx₀ : 0 < BitString.sensitivityAt f x₀)
    have hfy : f (Function.update x₀ i (!x₀ i)) = true :=
      Bool.eq_true_of_not_eq_false fun h => (mem_filter.mp hi).2 (h.trans hfx₀.symm)
    obtain ⟨t, htd, -⟩ :=
      (DNF.eval_eq_true_iff _ d₀).mp (List.all_eq_true.mp ((hGs _).trans hfy) d₀ hd₀)
    have hK1 : 1 ≤ K := card_pos.mpr ⟨t.toFinset,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨d₀, hd₀, htd⟩, rfl⟩)⟩
    have hpow : (2 : ℝ) ^ (√s / 2) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one zero_lt_two).mpr (Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩))).trans_eq
      (Real.rpow_one 2)
    exact (mul_le_mul hαn hpow (by positivity) zero_le_one).trans
      (by exact_mod_cast (by omega : 2 ≤ Gs.length + K))
  -- large sensitivity (`s > 4`): apply the tradeoff at `k = ⌈√s⌉₊`
  by_contra! hlt
  set u := √s
  have hu2 : 2 < u := (Real.lt_sqrt zero_le_two).mpr (by linarith)
  have husq : u ^ 2 = s := Real.sq_sqrt hs0.le
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < Gs.length + K)
  have hlog_lt {D t : ℝ} (hD0 : 0 < D) (hDt : D < α * (2 : ℝ) ^ t) :
      (n : ℝ) - Real.logb 2 (#S / D) < t := by
    have hpow : (2 : ℝ) ^ ((n : ℝ) - t) < #S / D := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, div_lt_div_iff₀ (by positivity) hD0]
      linarith [mul_lt_mul_of_pos_left hDt (by positivity : (0 : ℝ) < 2 ^ n),
        mul_le_mul_of_nonneg_right hdense (Real.rpow_nonneg zero_le_two t)]
    linarith [Real.logb_rpow two_pos one_lt_two.ne' (x := (n : ℝ) - t) ▸
      Real.logb_lt_logb one_lt_two (by positivity) hpow]
  have hlog1 := hlog_lt hGpos
    (hlt.trans_le (mul_le_mul_of_nonneg_right (div_le_self hα0.le hn1) (by positivity)))
  have hlog2 := hlog_lt (by positivity : (0 : ℝ) < n * G ^ 2) <| calc
    (n : ℝ) * (G : ℝ) ^ 2 < n * (α / n * (2 : ℝ) ^ (u / 2)) ^ 2 := by gcongr
    _ = α / n * (α * (2 : ℝ) ^ u) := by
      rw [mul_pow, ← Real.rpow_mul_natCast zero_le_two, Nat.cast_ofNat,
        div_mul_cancel₀ u two_ne_zero]
      field_simp
    _ ≤ α * (2 : ℝ) ^ u := mul_le_of_le_one_left (by positivity) hαn
  rcases DNF.sub_one_le_or_lt_of_all_eval_eq (k := ⌈u⌉₊) (s := s) (S := S) hn ⟨x₀, hx₀⟩
      (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2) hGs with hs_le | hk
  · have hku := (mul_le_mul_of_nonneg_left hlog1.le (Nat.cast_nonneg ⌈u⌉₊)).trans_lt
      (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by linarith)) (by linarith))
    nlinarith [Nat.le_ceil u, mul_pos (sub_pos.mpr hu2) (show (0 : ℝ) < u + 1 by linarith)]
  · linarith [Nat.le_ceil u]

/-- **Top-down depth-three lower bound from high-sensitivity true inputs**
[Meir and Wigderson, Theorem 1.9][MeirWigderson2019], the De Morgan dual case with explicit constant
`γ = 1 / 2`: if `f : BitString n → Bool` (`n ≥ 1`) has sensitivity at least `s ≥ 0` on at least
`α · 2 ^ n` true inputs (`0 < α`), then any OR of `m` CNF formulas with `K` distinct clauses
(as sets of literals) computing `f` satisfies `(α / n) · 2 ^ (√s / 2) ≤ m + K`. Sharing bottom OR
gates in a top-OR depth-three circuit only lowers `K`, so `m + K` lower-bounds the circuit size. -/
theorem CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq (hn : 1 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hs : 0 ≤ s) {f : BitString n → Bool}
    (hdense : α * 2 ^ n ≤ #{x : BitString n | f x = true ∧ s ≤ BitString.sensitivityAt f x})
    {Fs : List (CNF (Fin n))} (hFs : ∀ x, (Fs.any fun φ => φ.eval x) = f x) :
    α / n * (2 : ℝ) ^ (√s / 2) ≤ Fs.length + #(Fs.flatten.map List.toFinset).toFinset := by
  have hGs (x : BitString n) : ((Fs.map CNF.negate).all fun d => d.eval x) = !f x := by
    rw [← hFs x, List.all_map, Bool.eq_iff_iff]
    simp [List.all_eq_true, List.any_eq_false]
  have hsens_not (x : BitString n) :
      BitString.sensitivityAt (fun y => !f y) x = BitString.sensitivityAt f x :=
    congrArg card (ext fun i => by simp [BitString.sensitiveCoords, BitString.IsSensitiveCoord])
  have hdense' : α * 2 ^ n ≤
      #{x : BitString n | (!f x) = false ∧ s ≤ BitString.sensitivityAt (fun y => !f y) x} := by
    simpa only [Bool.not_eq_false', hsens_not] using hdense
  simpa only [List.length_map, CNF.card_toFinset_flatten_map_negate] using
    DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq hn hα0 hs hdense' hGs

end Cslib.Logic.PL
