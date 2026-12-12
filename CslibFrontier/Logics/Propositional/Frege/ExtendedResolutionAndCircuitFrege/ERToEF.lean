/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-Free Quartic Simulation of Extended Resolution by Extended Frege (`ER → EF`)

Proves the width-independent quartic simulation `ER → EF` (`10 ^ 7 * (s + 1) ^ 4`), translating
any Extended Resolution refutation of size `s` into an Extended Frege refutation of total symbol
size at most `10 ^ 7 * (s + 1) ^ 4` (`Cslib.Logic.PL.ER.RefutableInSize.toEF`)
[Tseitin1983, CookReckhow1979].

## Main results

* `Cslib.Logic.PL.ER.RefutableInSize.toEF`: width-free quartic simulation `ER → EF`
  (`10 ^ 7 * (s + 1) ^ 4`).

## Implementation notes

* `prune_refutation_width` prunes an arbitrary resolution refutation `ls` to clauses supported
  solely on the pivot variables actually resolved in `ls`, giving width `≤ 2 * ls.length` without
  any ambient width hypothesis on the input CNF `φ`.
* `frege_deduction_bounded` tracks both proof length and per-line formula size across the linear
  deduction theorem, allowing each resolution step on width-`w` clauses to be simulated in Frege
  within cubic symbol size `O(w^3)` (`frege_resolvent_symbolSize`).
* Each `ER.ExtDef` compiles to a single `EF` extension biconditional (`isProof_extLines`), from
  which its three Tseitin defining clauses are derived in constant symbol size
  (`ef_derive_extClauses`).

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*, Section 4][CookReckhow1979]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

/-! ### Symbol-size-bounded Frege deduction and clause elimination -/

section FregeBounded

variable {W : Type*}

private theorem size_imps (Δ : List (Frege.Formula W)) (φ : Frege.Formula W) :
    (Frege.Formula.imps Δ φ).size = (Δ.map (fun δ => δ.size + 1)).sum + φ.size := by
  induction Δ with
  | nil => simp only [Frege.Formula.imps_nil, List.map_nil, List.sum_nil, zero_add]
  | cons a Δ ih =>
    simp only [Frege.Formula.imps_cons, Proposition.size, List.map_cons, List.sum_cons, ih]
    omega

private theorem size_negFormula_le (l : Literal W) : l.negFormula.size ≤ 3 := by
  unfold Literal.negFormula
  cases l.2 <;> simp [Proposition.neg, Proposition.size]

private theorem sum_size_negFormula_le (ls : List (Literal W)) :
    ((ls.map Literal.negFormula).map (fun δ => δ.size + 1)).sum ≤ 4 * ls.length := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hl := size_negFormula_le l
    omega

private theorem size_toFormula_le [DecidableEq W] (c : Clause W) :
    c.toFormula.size ≤ 4 * c.width + 1 := by
  rw [Clause.toFormula, size_imps]
  have h1 := sum_size_negFormula_le c.dedup
  have h2 : c.dedup.length = c.width := by
    rw [Clause.width, List.card_toFinset]
  change ((c.dedup.map Literal.negFormula).map (fun δ => δ.size + 1)).sum +
    (⊥ : Frege.Formula W).size ≤ 4 * c.width + 1
  simp only [Proposition.size]
  omega

private def FregeBounded (Γ : List (Frege.Formula W)) (φ : Frege.Formula W) (n B : ℕ) : Prop :=
  ∃ L, Frege.IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ ∀ ψ ∈ L, ψ.size ≤ B

private theorem FregeBounded.mono {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    {n n' B B' : ℕ} (h : FregeBounded Γ φ n B) (hn : n ≤ n') (hB : B ≤ B') :
    FregeBounded Γ φ n' B' :=
  let ⟨L, hL, hφ, hlen, hsz⟩ := h
  ⟨L, hL, hφ, hlen.trans hn, fun ψ hψ => (hsz ψ hψ).trans hB⟩

private theorem FregeBounded.ax {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    (h : Frege.IsAxiom φ) : FregeBounded Γ φ 1 φ.size :=
  ⟨[φ], Frege.IsProof.nil.ax h, List.mem_cons_self, le_rfl,
    fun _ hψ => (List.mem_singleton.1 hψ) ▸ le_rfl⟩

private theorem FregeBounded.mp {Γ : List (Frege.Formula W)} {φ ψ : Frege.Formula W}
    {n₁ n₂ B₁ B₂ : ℕ} (h₁ : FregeBounded Γ (.imp φ ψ) n₁ B₁) (h₂ : FregeBounded Γ φ n₂ B₂) :
    FregeBounded Γ ψ (n₁ + n₂ + 1) (max B₁ B₂) := by
  obtain ⟨L₁, hL₁, hφψ, hl₁, hB₁⟩ := h₁
  obtain ⟨L₂, hL₂, hφ, hl₂, hB₂⟩ := h₂
  have hψle : ψ.size ≤ B₁ := by
    have h1 := hB₁ (.imp φ ψ) hφψ
    simp only [Proposition.size] at h1
    omega
  refine ⟨ψ :: (L₂ ++ L₁), (hL₁.append hL₂).mp (List.mem_append_left _ hφ)
    (List.mem_append_right _ hφψ), List.mem_cons_self, ?_, fun χ hχ => ?_⟩
  · simp only [List.length_cons, List.length_append]
    omega
  · rcases List.mem_cons.1 hχ with rfl | hχ
    · exact hψle.trans (le_max_left _ _)
    · rcases List.mem_append.1 hχ with hχ | hχ
      · exact (hB₂ χ hχ).trans (le_max_right _ _)
      · exact (hB₁ χ hχ).trans (le_max_left _ _)

private theorem FregeBounded.id {Γ : List (Frege.Formula W)} (φ : Frege.Formula W) :
    FregeBounded Γ (.imp φ φ) 5 (9 * φ.size + 8) := by
  have hS := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.s φ (.imp φ φ) φ)
  have hK1 := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ (.imp φ φ))
  have hK2 := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ φ)
  refine ((hS.mp hK1).mp hK2).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  omega

private theorem FregeBounded.lift {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    {n B : ℕ} (a : Frege.Formula W) (h : FregeBounded Γ φ n B) :
    FregeBounded Γ (.imp a φ) (n + 2) (max B (2 * φ.size + a.size + 2)) := by
  have hK := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ a)
  refine (hK.mp h).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  refine ⟨?_, le_max_left _ _⟩
  exact le_trans (by omega) (le_max_right _ _)

private theorem FregeBounded.trans {Γ : List (Frege.Formula W)}
    {P Q R : Frege.Formula W} {n₁ n₂ B₁ B₂ : ℕ}
    (h₁ : FregeBounded Γ (.imp P Q) n₁ B₁) (h₂ : FregeBounded Γ (.imp Q R) n₂ B₂) :
    FregeBounded Γ (.imp P R) (n₁ + n₂ + 5)
      (max (max B₁ B₂) (3 * P.size + 2 * Q.size + 2 * R.size + 6)) := by
  have hS := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.s P Q R)
  refine ((hS.mp (h₂.lift P)).mp h₁).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
  · exact le_trans (by omega) (le_max_right _ _)
  · exact (le_max_right B₁ B₂).trans (le_max_left _ _)
  · exact le_trans (by omega) (le_max_right _ _)
  · exact (le_max_left B₁ B₂).trans (le_max_left _ _)

private theorem FregeBounded.imp_imps_self {Γ : List (Frege.Formula W)}
    (a : Frege.Formula W) (Δ : List (Frege.Formula W)) :
    FregeBounded Γ (.imp a (Frege.Formula.imps Δ a)) (5 + 6 * Δ.length)
      (6 * (Δ.map (fun δ => δ.size + 1)).sum + 9 * a.size + 8) := by
  induction Δ with
  | nil =>
    simpa using FregeBounded.id (Γ := Γ) a
  | cons b Δ ih =>
    have hK := (FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k (Frege.Formula.imps Δ a) b)).lift a
    have hS := FregeBounded.ax (Γ := Γ)
      (Frege.IsAxiom.s a (Frege.Formula.imps Δ a) (.imp b (Frege.Formula.imps Δ a)))
    refine ((hS.mp hK).mp ih).mono ?_ ?_
    · simp only [List.length_cons]
      omega
    · simp only [Proposition.size, size_imps, List.map_cons, List.sum_cons, max_le_iff]
      omega

private theorem FregeBounded.imps_mem {Γ : List (Frege.Formula W)}
    {a : Frege.Formula W} {Δ : List (Frege.Formula W)} (h : a ∈ Δ) :
    FregeBounded Γ (Frege.Formula.imps Δ a) (5 + 8 * Δ.length)
      (15 * (Δ.map (fun δ => δ.size + 1)).sum + 8) := by
  induction Δ with
  | nil => exact absurd h List.not_mem_nil
  | cons b Δ ih =>
    by_cases hab : a = b
    · subst hab
      refine (imp_imps_self (Γ := Γ) a Δ).mono ?_ ?_
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons]
        omega
    · have ha : a ∈ Δ := (List.mem_cons.1 h).resolve_left hab
      have hasz : a.size + 1 ≤ (Δ.map (fun δ => δ.size + 1)).sum := by
        clear ih hab h
        induction Δ with
        | nil => exact absurd ha List.not_mem_nil
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 ha with rfl | ha
          · omega
          · have := ihx ha
            omega
      refine ((ih ha).lift b).mono ?_ ?_
      · simp only [List.length_cons]
        omega
      · simp only [size_imps, List.map_cons, List.sum_cons, max_le_iff]
        omega

private theorem FregeBounded.imps_dist {Γ : List (Frege.Formula W)}
    (Δ : List (Frege.Formula W)) {φ ψ : Frege.Formula W} {B₀ : ℕ}
    (hφ : φ.size ≤ B₀) (hψ : ψ.size ≤ B₀) :
    FregeBounded Γ
      (.imp (Frege.Formula.imps Δ (.imp φ ψ))
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))
      (5 + 10 * Δ.length)
      (18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * B₀ + 25) := by
  induction Δ with
  | nil =>
    refine (FregeBounded.id (Γ := Γ) (.imp φ ψ)).mono ?_ ?_
    · simp only [List.length_nil]
      omega
    · simp only [Proposition.size, List.map_nil, List.sum_nil]
      omega
  | cons a Δ ih =>
    have h1 := ((FregeBounded.ax (Γ := Γ)
      (Frege.IsAxiom.s a (Frege.Formula.imps Δ (.imp φ ψ))
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))).mp (ih.lift a)).trans
      (FregeBounded.ax (Γ := Γ)
        (Frege.IsAxiom.s a (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))
    refine h1.mono ?_ ?_
    · simp only [List.length_cons]
      omega
    · simp only [Proposition.size, size_imps, List.map_cons, List.sum_cons, max_le_iff]
      omega

private theorem frege_imps_of_mem_bounded {Γ L : List (Frege.Formula W)}
    (hL : Frege.IsProof Γ L) {φ : Frege.Formula W} (hφ : φ ∈ L) (Δ : List (Frege.Formula W))
    {B : ℕ} (hB : ∀ χ ∈ L, χ.size ≤ B)
    (hD : 3 * (Δ.map (fun δ => δ.size + 1)).sum + 2 * φ.size + 2 ≤ B) :
    ∃ L', Frege.IsProof Γ (L' ++ L) ∧ Frege.Formula.imps Δ φ ∈ L' ++ L ∧
      L'.length ≤ 2 * Δ.length ∧ ∀ χ ∈ L' ++ L, χ.size ≤ B := by
  induction Δ with
  | nil => exact ⟨[], hL, hφ, le_rfl, hB⟩
  | cons a Δ ih =>
    have hD' : 3 * (Δ.map (fun δ => δ.size + 1)).sum + 2 * φ.size + 2 ≤ B := by
      simp only [List.map_cons, List.sum_cons] at hD
      omega
    obtain ⟨L', hL', hmem, hlen, hsz⟩ := ih hD'
    let kline := Frege.Formula.imp (Frege.Formula.imps Δ φ)
      (.imp a (Frege.Formula.imps Δ φ))
    let mline := Frege.Formula.imp a (Frege.Formula.imps Δ φ)
    have hp1 : Frege.IsProof Γ (kline :: (L' ++ L)) :=
      hL'.ax (Frege.IsAxiom.k (Frege.Formula.imps Δ φ) a)
    have hp2 : Frege.IsProof Γ (mline :: kline :: (L' ++ L)) :=
      hp1.mp (List.mem_cons_of_mem _ hmem) List.mem_cons_self
    refine ⟨mline :: kline :: L', hp2, List.mem_cons_self, ?_, fun χ hχ => ?_⟩
    · simp only [List.length_cons]
      omega
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [mline, Proposition.size, size_imps, List.map_cons, List.sum_cons] at hD ⊢
        omega
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · simp only [kline, Proposition.size, size_imps, List.map_cons, List.sum_cons] at hD ⊢
          omega
        · exact hsz χ hχ

private theorem frege_deduction_bounded {Γ Δ M : List (Frege.Formula W)}
    (hM : Frege.IsProof (Γ ++ Δ) M) {B₀ : ℕ} (hB₀ : ∀ φ ∈ M, φ.size ≤ B₀) :
    ∃ L, Frege.IsProof Γ L ∧ (∀ φ ∈ M, Frege.Formula.imps Δ φ ∈ L) ∧
      L.length ≤ (10 * Δ.length + 7) * M.length ∧
      ∀ χ ∈ L, χ.size ≤ 18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * B₀ + 25 := by
  set D := (Δ.map (fun δ => δ.size + 1)).sum
  set B := 18 * D + 18 * B₀ + 25
  -- Shared weakening step wrapping a line `φ` proved from `Γ` into `imps Δ φ`.
  have hlift : ∀ {M₀ L : List (Frege.Formula W)} {φ : Frege.Formula W},
      Frege.IsProof Γ (φ :: L) → φ.size ≤ B₀ →
      (∀ χ ∈ M₀, Frege.Formula.imps Δ χ ∈ L) → L.length ≤ (10 * Δ.length + 7) * M₀.length →
      (∀ χ ∈ L, χ.size ≤ B) →
      ∃ L', Frege.IsProof Γ L' ∧ (∀ χ ∈ φ :: M₀, Frege.Formula.imps Δ χ ∈ L') ∧
        L'.length ≤ (10 * Δ.length + 7) * (φ :: M₀).length ∧ ∀ χ ∈ L', χ.size ≤ B := by
    intro M₀ L φ hL1 hφsz hmem hlen hsz
    have hsz1 : ∀ χ ∈ φ :: L, χ.size ≤ B := fun χ hχ => by
      rcases List.mem_cons.1 hχ with rfl | hχ
      · omega
      · exact hsz χ hχ
    obtain ⟨L', hL', hmem', hlen', hsz'⟩ := frege_imps_of_mem_bounded hL1 List.mem_cons_self Δ
      hsz1 (by omega)
    refine ⟨L' ++ (φ :: L), hL', fun χ hχ => ?_, ?_, hsz'⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact hmem'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hmem χ hχ))
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      nlinarith
  -- Replay `M` inductively, discharging every hypothesis in `Δ`.
  induction hM with
  | nil =>
    exact ⟨[], .nil, by simp only [List.not_mem_nil, false_implies, implies_true],
      Nat.zero_le _, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | @hyp M φ _ hφ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    rcases List.mem_append.1 hφ with hΓ | hΔ
    · exact hlift (hL.hyp hΓ) hφsz hmem hlen hsz
    · obtain ⟨K, hK, hKmem, hKlen, hKsz⟩ := FregeBounded.imps_mem (Γ := Γ) hΔ
      refine ⟨K ++ L, hL.append hK, fun χ hχ => ?_, ?_, fun χ hχ => ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact List.mem_append_left _ hKmem
        · exact List.mem_append_right _ (hmem χ hχ)
      · simp only [List.length_append, List.length_cons] at hlen ⊢
        nlinarith
      · rcases List.mem_append.1 hχ with hχ | hχ
        · exact (hKsz χ hχ).trans (by omega)
        · exact hsz χ hχ
  | @ax M φ _ hax ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    exact hlift (hL.ax hax) hφsz hmem hlen hsz
  | @mp M φ ψ _ h₁ h₂ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ (List.mem_cons_of_mem _ h₁)
    have hψsz : ψ.size ≤ B₀ := hB₀ ψ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    obtain ⟨K, hK, hKmem, hKlen, hKsz⟩ := FregeBounded.imps_dist (Γ := Γ) Δ hφsz hψsz
    have hKL : Frege.IsProof Γ (K ++ L) := hL.append hK
    have hp1 : Frege.IsProof Γ
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ) :: (K ++ L)) :=
      hKL.mp (List.mem_append_right _ (hmem _ h₂)) (List.mem_append_left _ hKmem)
    have hp2 : Frege.IsProof Γ
        (Frege.Formula.imps Δ ψ ::
          .imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ) :: (K ++ L)) :=
      hp1.mp (List.mem_cons_of_mem _ (List.mem_append_right _ (hmem _ h₁))) List.mem_cons_self
    refine ⟨_, hp2, fun χ hχ => ?_, ?_, fun χ hχ => ?_⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hmem χ hχ)))
    · simp only [List.length_cons, List.length_append] at hlen ⊢
      nlinarith
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [size_imps]
        omega
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · simp only [Proposition.size, size_imps]
          omega
        · rcases List.mem_append.1 hχ with hχ | hχ
          · exact hKsz χ hχ
          · exact hsz χ hχ

private theorem frege_bot_of_clause_bounded [DecidableEq W]
    {Γ L : List (Frege.Formula W)} (hL : Frege.IsProof Γ L) (c : Clause W)
    (hc : c.toFormula ∈ Γ ∨ c.toFormula ∈ L)
    (hl : ∀ l ∈ c, l.negFormula ∈ Γ ∨ l.negFormula ∈ L)
    {B : ℕ} (hBL : ∀ χ ∈ L, χ.size ≤ B) (hBc : 4 * c.width + 1 ≤ B) :
    ∃ M, Frege.IsProof Γ (M ++ L) ∧ (⊥ : Frege.Formula W) ∈ M ++ L ∧
      M.length ≤ 2 * c.width + 1 ∧ ∀ χ ∈ M ++ L, χ.size ≤ B := by
  -- Step 1: materialize all hypotheses needed from `Γ` onto `L`.
  have hcollect : ∀ (Δ : List (Frege.Formula W)) (L0 : List (Frege.Formula W)),
      Frege.IsProof Γ L0 → (∀ δ ∈ Δ, δ ∈ Γ ∨ δ ∈ L0) →
      (∀ χ ∈ L0, χ.size ≤ B) → (∀ δ ∈ Δ, δ.size ≤ B) →
      ∃ M0, Frege.IsProof Γ (M0 ++ L0) ∧ (∀ δ ∈ Δ, δ ∈ M0 ++ L0) ∧
        M0.length ≤ Δ.length ∧ ∀ χ ∈ M0 ++ L0, χ.size ≤ B := by
    intro Δ
    induction Δ with
    | nil =>
      intro L0 hL0 _ hsz _
      exact ⟨[], hL0, by simp only [List.not_mem_nil, false_implies, implies_true], le_rfl, hsz⟩
    | cons δ Δ ih =>
      intro L0 hL0 hmem hsz hδsz
      obtain ⟨M0, hM0, hmem0, hlen0, hsz0⟩ := ih L0 hL0
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hsz
        (fun x hx => hδsz x (List.mem_cons_of_mem _ hx))
      rcases hmem δ List.mem_cons_self with hΓ | hL0m
      · refine ⟨δ :: M0, hM0.hyp hΓ, fun x hx => ?_, ?_, fun χ hχ => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem0 x hx)
        · simp only [List.length_cons]
          omega
        · rcases List.mem_cons.1 hχ with rfl | hχ
          · exact hδsz χ List.mem_cons_self
          · exact hsz0 χ hχ
      · refine ⟨M0, hM0, fun x hx => ?_, ?_, hsz0⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_append_right _ hL0m
          · exact hmem0 x hx
        · simp only [List.length_cons]
          omega
  -- Step 2: iteratively apply modus ponens to strip every antecedent of `imps Δ ⊥`.
  have helim : ∀ (Δ : List (Frege.Formula W)) (L0 : List (Frege.Formula W)),
      Frege.IsProof Γ L0 → Frege.Formula.imps Δ ⊥ ∈ L0 → (∀ δ ∈ Δ, δ ∈ L0) →
      (∀ χ ∈ L0, χ.size ≤ B) →
      ∃ M0, Frege.IsProof Γ (M0 ++ L0) ∧ (⊥ : Frege.Formula W) ∈ M0 ++ L0 ∧
        M0.length ≤ Δ.length ∧ ∀ χ ∈ M0 ++ L0, χ.size ≤ B := by
    intro Δ
    induction Δ with
    | nil =>
      intro L0 hL0 hbot _ hsz
      exact ⟨[], hL0, hbot, le_rfl, hsz⟩
    | cons δ Δ ih =>
      intro L0 hL0 hmem hΔ hsz
      have hsz_imp := hsz _ hmem
      have hsz_rest : (Frege.Formula.imps Δ ⊥).size ≤ B := by
        simp only [Frege.Formula.imps_cons, Proposition.size] at hsz_imp
        omega
      have hp1 : Frege.IsProof Γ (Frege.Formula.imps Δ ⊥ :: L0) :=
        hL0.mp (hΔ δ List.mem_cons_self) hmem
      have hsz1 : ∀ χ ∈ Frege.Formula.imps Δ ⊥ :: L0, χ.size ≤ B := fun χ hχ => by
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact hsz_rest
        · exact hsz χ hχ
      obtain ⟨M0, hM0, hbot, hlen0, hsz0⟩ := ih (Frege.Formula.imps Δ ⊥ :: L0) hp1
        List.mem_cons_self (fun x hx => List.mem_cons_of_mem _ (hΔ x (List.mem_cons_of_mem _ hx)))
        hsz1
      have happ : (M0 ++ [Frege.Formula.imps Δ ⊥]) ++ L0 =
          M0 ++ (Frege.Formula.imps Δ ⊥ :: L0) := by
        rw [List.append_assoc]
        rfl
      refine ⟨M0 ++ [Frege.Formula.imps Δ ⊥], happ ▸ hM0, happ ▸ hbot, ?_, happ ▸ hsz0⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  -- Combine collection and detachment for `c.toFormula` and its deduplicated negated literals.
  let Δ := c.toFormula :: c.dedup.map Literal.negFormula
  obtain ⟨M1, hM1, hmem1, hlen1, hsz1⟩ := hcollect Δ L hL
    (fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact hc
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hδ
        exact hl l (List.mem_dedup.1 hlm))
    hBL
    (fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact (size_toFormula_le c).trans hBc
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hδ
        have hpos : 0 < c.width := Finset.card_pos.2 ⟨l, List.mem_toFinset.2 (List.mem_dedup.1 hlm)⟩
        have := size_negFormula_le l
        omega)
  obtain ⟨M2, hM2, hbot2, hlen2, hsz2⟩ := helim (c.dedup.map Literal.negFormula) (M1 ++ L) hM1
    (hmem1 _ List.mem_cons_self)
    (fun δ hδ => hmem1 δ (List.mem_cons_of_mem _ hδ)) hsz1
  have hlen_dedup : (c.dedup.map Literal.negFormula).length = c.width := by
    rw [List.length_map, Clause.width, List.card_toFinset]
  refine ⟨M2 ++ M1, by simpa only [List.append_assoc] using hM2,
    by simpa only [List.append_assoc] using hbot2, ?_,
    by simpa only [List.append_assoc] using hsz2⟩
  simp only [List.length_append, Δ, List.length_cons, hlen_dedup] at hlen1 hlen2 ⊢
  omega

end FregeBounded

/-! ### Resolution step simulation and pivot-based width pruning -/

section ResStepAndPruning

private theorem frege_resolvent_symbolSize {V : Type*} [DecidableEq V] {w : ℕ}
    {c₁ c₂ : Clause (V ⊕ ℕ)} (hw₁ : c₁.width ≤ w) (hw₂ : c₂.width ≤ w) (v : V ⊕ ℕ) :
    ∃ L, Frege.IsProof [c₁.toFormula, c₂.toFormula] L ∧
      (c₁.resolvent c₂ v).toFormula ∈ L ∧
      Frege.proofSize L ≤ (720 * w ^ 2 + 652 * w + 140) * (1440 * w + 2095) := by
  set Γ₀ : List (Frege.Formula (V ⊕ ℕ)) := [c₁.toFormula, c₂.toFormula]
  set Δ : List (Frege.Formula (V ⊕ ℕ)) :=
    ((c₁.resolvent c₂ v).dedup).map Literal.negFormula
  set nv : Frege.Formula (V ⊕ ℕ) := Proposition.neg (.atom v)
  have hΔlen : Δ.length ≤ 2 * w := by
    have h1 : Δ.length = (c₁.resolvent c₂ v).toFinset.card := by
      rw [List.length_map, List.card_toFinset]
    have hsub : (c₁.resolvent c₂ v).toFinset ⊆ c₁.toFinset ∪ c₂.toFinset := fun l hl => by
      simp only [List.mem_toFinset, Clause.mem_resolvent, Finset.mem_union] at hl ⊢
      tauto
    have h1' : c₁.toFinset.card ≤ w := hw₁
    have h2' : c₂.toFinset.card ≤ w := hw₂
    rw [h1]
    finset_card
  have hD : (Δ.map (fun δ => δ.size + 1)).sum ≤ 8 * w := by
    have h1 := sum_size_negFormula_le (c₁.resolvent c₂ v).dedup
    have h2 : (c₁.resolvent c₂ v).dedup.length = Δ.length := (List.length_map _).symm
    change (((c₁.resolvent c₂ v).dedup.map Literal.negFormula).map (fun δ => δ.size + 1)).sum ≤ _
    omega
  have hΔ₁ : ∀ l ∈ c₁, l ≠ (v, true) → l.negFormula ∈ Δ := fun l hl hne =>
    List.mem_map.2 ⟨l, List.mem_dedup.2 (Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)), rfl⟩
  have hΔ₂ : ∀ l ∈ c₂, l ≠ (v, false) → l.negFormula ∈ Δ := fun l hl hne =>
    List.mem_map.2 ⟨l, List.mem_dedup.2 (Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)), rfl⟩
  -- Step 1: from `Γ₀ ++ Δ ++ [nv]`, derive `⊥` via `c₁`.
  obtain ⟨M₁, hM₁, hbot₁, hM₁len, hM₁sz⟩ := frege_bot_of_clause_bounded (Γ := (Γ₀ ++ Δ) ++ [nv])
    (L := []) (B := 4 * w + 1) .nil c₁
    (Or.inl (by simp only [Γ₀, List.mem_append, List.mem_cons, true_or]))
    (fun l hl => Or.inl <| by
      by_cases hlv : l = (v, true)
      · subst hlv
        simp only [nv, Literal.negFormula, List.mem_append, List.mem_singleton, ↓reduceIte, or_true]
      · exact List.mem_append_left _ (List.mem_append_right _ (hΔ₁ l hl hlv)))
    (by simp only [List.not_mem_nil, false_implies, implies_true]) (by omega)
  -- Step 2: discharge `nv` via `frege_deduction_bounded`.
  obtain ⟨L₁, hL₁, hL₁mem, hL₁len, hL₁sz⟩ := frege_deduction_bounded hM₁ (B₀ := 4 * w + 1)
    (by simpa only [List.append_nil] using hM₁sz)
  have hnvsz : nv.size = 3 := rfl
  -- Step 3: apply `dne (.atom v)` to obtain `.atom v`.
  have hdne : Frege.IsProof (Γ₀ ++ Δ) (.imp (Proposition.neg nv) (.atom v) :: L₁) :=
    hL₁.ax (.dne (.atom v))
  have hvproof : Frege.IsProof (Γ₀ ++ Δ)
      (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁) :=
    hdne.mp (List.mem_cons_of_mem _ (hL₁mem ⊥ (by simpa only [List.append_nil] using hbot₁)))
      List.mem_cons_self
  have hvsz : ∀ χ ∈ (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁),
      χ.size ≤ 72 * w + 115 := fun χ hχ => by
    rcases List.mem_cons.1 hχ with rfl | hχ
    · simp only [Proposition.size]
      omega
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [nv, Proposition.size]
        omega
      · have := hL₁sz χ hχ
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        omega
  -- Step 4: from `Γ₀ ++ Δ` and `.atom v`, derive `⊥` from `c₂`.
  obtain ⟨M₂', hM₂, hbot₂, hM₂'len, hM₂sz⟩ := frege_bot_of_clause_bounded hvproof c₂
    (Or.inl (by simp only [Γ₀, List.mem_append, List.mem_cons, true_or, or_true]))
    (fun l hl => by
      by_cases hlv : l = (v, false)
      · subst hlv
        exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_append_right _ (hΔ₂ l hl hlv)))
    hvsz (by omega)
  -- Step 5: discharge `Δ` via `frege_deduction_bounded` and bound symbol size.
  obtain ⟨L₃, hL₃, hL₃mem, hL₃len, hL₃sz⟩ := frege_deduction_bounded hM₂ hM₂sz
  refine ⟨L₃, hL₃, hL₃mem ⊥ hbot₂, (Frege.proofSize_le_mul hL₃sz).trans ?_⟩
  have hM₂len : (M₂' ++ (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁)).length ≤
      36 * w + 20 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hM₁len hL₁len hM₂'len ⊢
    omega
  have hL₃len' : L₃.length ≤ 720 * w ^ 2 + 652 * w + 140 := by
    have h1 : 10 * Δ.length + 7 ≤ 20 * w + 7 := by omega
    have h2 := Nat.mul_le_mul h1 hM₂len
    nlinarith
  have hB₃ : 18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * (72 * w + 115) + 25 ≤
      1440 * w + 2095 := by omega
  exact Nat.mul_le_mul hL₃len' hB₃

private theorem exists_pivots_prune {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) :
    ∃ (pivs : List W), pivs.length ≤ ls.length ∧
      ∀ (S : List W), (∀ v ∈ pivs, v ∈ S) →
        ∃ ls', ψ.IsProof ls' ∧ ls'.length ≤ ls.length ∧
          (∀ c ∈ ls, (∀ l ∈ c, l.1 ∈ S) → c ∈ ls') ∧
          (∀ c ∈ ls', ∀ l ∈ c, l.1 ∈ S) := by
  induction h with
  | nil =>
    exact ⟨[], le_rfl, fun _ _ => ⟨[], .nil, le_rfl,
      by simp only [List.not_mem_nil, false_implies, implies_true],
      by simp only [List.not_mem_nil, false_implies, implies_true]⟩⟩
  | @mem ls c _ hc ih =>
    -- Keep an axiom clause iff all of its variables lie in `S`.
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨pivs, hpivs.trans (Nat.le_succ _), fun S hS => ?_⟩
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr S hS
    by_cases hcS : ∀ l ∈ c, l.1 ∈ S
    · refine ⟨c :: ls', hls'.mem hc, Nat.succ_le_succ hlen', fun d hd hdS => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hkeep d hd hdS)
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hcS
        · exact hall d hd
    · refine ⟨ls', hls', hlen'.trans (Nat.le_succ _), fun d hd hdS => ?_, hall⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hdS hcS
      · exact hkeep d hd hdS
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    -- Record pivot `v`; whenever the resolvent lies in `S`, both parents also lie in `S`.
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨v :: pivs, Nat.succ_le_succ hpivs, fun S hS => ?_⟩
    have hvS : v ∈ S := hS v List.mem_cons_self
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ :=
      hpr S (fun u hu => hS u (List.mem_cons_of_mem _ hu))
    by_cases hrS : ∀ l ∈ c₁.resolvent c₂ v, l.1 ∈ S
    · have hc₁S : ∀ l ∈ c₁, l.1 ∈ S := fun l hl => by
        by_cases hlv : l = (v, true)
        · rw [hlv]
          exact hvS
        · exact hrS l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
      have hc₂S : ∀ l ∈ c₂, l.1 ∈ S := fun l hl => by
        by_cases hlv : l = (v, false)
        · rw [hlv]
          exact hvS
        · exact hrS l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
      refine ⟨c₁.resolvent c₂ v :: ls',
        hls'.resolvent v (hkeep c₁ h₁ hc₁S) (hkeep c₂ h₂ hc₂S) hv₁ hv₂,
        Nat.succ_le_succ hlen', fun d hd hdS => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hkeep d hd hdS)
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hrS
        · exact hall d hd
    · refine ⟨ls', hls', hlen'.trans (Nat.le_succ _), fun d hd hdS => ?_, hall⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hdS hrS
      · exact hkeep d hd hdS

private theorem prune_refutation_width {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', ψ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length ∧
      ∀ c ∈ ls', c.width ≤ 2 * ls.length := by
  obtain ⟨pivs, hpivs, hpr⟩ := exists_pivots_prune h
  obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr pivs (fun _ hv => hv)
  refine ⟨ls', hls', hkeep [] hnil (by simp only [List.not_mem_nil, false_implies, implies_true]),
    hlen', fun c hc => ?_⟩
  have hsub : c.toFinset ⊆
      pivs.toFinset.image (·, true) ∪ pivs.toFinset.image (·, false) := by
    rintro ⟨u, b⟩ hl
    have hu : u ∈ pivs.toFinset := List.mem_toFinset.2 (hall c hc (u, b) (List.mem_toFinset.1 hl))
    cases b <;> simp only [Finset.mem_union, Finset.mem_image]
    · exact Or.inr ⟨u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
  calc c.width ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * pivs.toFinset.card := by
      rw [Nat.two_mul]
      exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * pivs.length := Nat.mul_le_mul_left 2 (List.toFinset_card_le pivs)
    _ ≤ 2 * ls.length := Nat.mul_le_mul_left 2 hpivs

end ResStepAndPruning

/-! ### Emitting `ValidExtSeq` in `EF` and replaying the pruned resolution proof -/

section ExtClausesAndReplay

variable {V : Type*}

private def litPosFormula (l : Literal (V ⊕ ℕ)) : Frege.Formula (V ⊕ ℕ) :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

private theorem atoms_litPosFormula (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).atoms = [l.1] := by
  unfold litPosFormula
  cases l.2 <;> simp [Proposition.neg, Proposition.atoms]

private theorem size_litPosFormula_le (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).size ≤ 3 := by
  unfold litPosFormula
  cases l.2 <;> simp [Proposition.neg, Proposition.size]

private theorem negFormula_negate_eq_litPosFormula (l : Literal (V ⊕ ℕ)) :
    Literal.negFormula l.negate = litPosFormula l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

private def extDefFormula (d : ER.ExtDef V) : Frege.Formula (V ⊕ ℕ) :=
  Frege.Formula.iff (.atom (.inr d.idx)) (.and (litPosFormula d.lhs) (litPosFormula d.rhs))

private theorem size_extDefFormula_le (d : ER.ExtDef V) :
    (extDefFormula d).size ≤ 19 := by
  simp only [extDefFormula, Frege.Formula.size_iff, Proposition.size]
  have h1 := size_litPosFormula_le d.lhs
  have h2 := size_litPosFormula_le d.rhs
  omega

private theorem mem_atoms_extDefFormula {d : ER.ExtDef V} {u : V ⊕ ℕ}
    (hu : u ∈ (extDefFormula d).atoms) : u = .inr d.idx ∨ u = d.lhs.1 ∨ u = d.rhs.1 := by
  unfold extDefFormula Frege.Formula.iff at hu
  simp only [Proposition.atoms, List.mem_append, List.mem_singleton, atoms_litPosFormula] at hu
  tauto

variable [DecidableEq V]

private theorem isProof_extLines (φ : CNF V) {ds : List (ER.ExtDef V)}
    (hds : ER.ValidExtSeq ds) :
    EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (ds.map extDefFormula) := by
  induction hds with
  | nil => exact .nil
  | @cons d ds _ hl hr hprev ih =>
    refine ih.ext ?_ ?_ ?_ ?_
    · intro hmem
      simp only [Proposition.atoms, List.mem_append, atoms_litPosFormula,
        List.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hl h.symm
      · exact hr h.symm
    · intro γ hγ hmem
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨b, hb⟩ := Clause.mem_atoms_toFormula.1 hmem
      obtain ⟨⟨v, _⟩, -, heq⟩ := List.mem_map.1 hb
      cases heq
    · exact List.not_mem_nil
    · intro χ hχ hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hχ
      obtain ⟨hidx, hel, her⟩ := hprev e he
      rcases mem_atoms_extDefFormula hmem with h | h | h
      · exact hidx (Sum.inr.inj h).symm
      · exact hel h.symm
      · exact her h.symm

private theorem frege_extClause_proj (d : ER.ExtDef V) (isLeft : Bool)
    (hfresh : (if isLeft then d.lhs else d.rhs).1 ≠ .inr d.idx) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, false), if isLeft then d.lhs else d.rhs] ∈ L ∧
      Frege.proofSize L ≤ 200000 := by
  -- Reduce the clause formula to `x → lit.negFormula → ⊥` using freshness.
  let lit := if isLeft then d.lhs else d.rhs
  have hne : ((.inr d.idx, false) : Literal (V ⊕ ℕ)) ≠ lit := fun h =>
    hfresh (congrArg Prod.fst h).symm
  have hdedup : ([(.inr d.idx, false), lit] : Clause (V ⊕ ℕ)).dedup =
      [(.inr d.idx, false), lit] := by
    rw [List.dedup_cons_of_notMem (by simpa only [List.mem_singleton] using hne),
      List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
  have hgoal : Clause.toFormula [(.inr d.idx, false), lit] =
      Frege.Formula.imp (.atom (.inr d.idx)) (.imp lit.negFormula ⊥) := by
    rw [Clause.toFormula, hdedup]
    rfl
  change ∃ L, Frege.IsProof [extDefFormula d] L ∧ Clause.toFormula [(.inr d.idx, false), lit] ∈ L ∧
    Frege.proofSize L ≤ 200000
  rw [hgoal]
  -- Derive `P` (`lit`'s positive or negated atom) and `lit.negFormula` from `[E, x, ¬lit]`.
  let E := extDefFormula d
  let x : Frege.Formula (V ⊕ ℕ) := .atom (.inr d.idx)
  let A := litPosFormula d.lhs
  let B := litPosFormula d.rhs
  let P := litPosFormula lit
  let Γ2 : List (Frege.Formula (V ⊕ ℕ)) := [E] ++ [x, lit.negFormula]
  have hE : E ∈ Γ2 := List.mem_append_left _ List.mem_cons_self
  have hx : x ∈ Γ2 := List.mem_append_right _ List.mem_cons_self
  have hnl : lit.negFormula ∈ Γ2 :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp1 : Frege.IsProof Γ2 [E] := Frege.IsProof.nil.hyp hE
  have hp2 : Frege.IsProof Γ2 (.imp E (.imp x (.and A B)) :: [E]) := hp1.ax (.andElimL _ _)
  have hp3 : Frege.IsProof Γ2 (.imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) :=
    hp2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hp4 : Frege.IsProof Γ2 (x :: .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) :=
    hp3.hyp hx
  have hp5 : Frege.IsProof Γ2 (.and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) :=
    hp4.mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have haxP : Frege.IsAxiom (.imp (.and A B) P) := by
    cases isLeft with
    | true => exact .andElimL A B
    | false => exact .andElimR A B
  have hp6 : Frege.IsProof Γ2 (.imp (.and A B) P :: .and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) := hp5.ax haxP
  have hp7 : Frege.IsProof Γ2 (P :: .imp (.and A B) P :: .and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) :=
    hp6.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hp8 : Frege.IsProof Γ2 (lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
      .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) := hp7.hyp hnl
  -- Obtain `⊥` by modus ponens between `P` and `lit.negFormula`, depending on `lit`'s polarity.
  let M : List (Frege.Formula (V ⊕ ℕ)) :=
    ⊥ :: lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
      .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]
  have hp9 : Frege.IsProof Γ2 M := by
    rcases hlit : lit with ⟨u, pol⟩
    cases pol with
    | true =>
      have hPeq : P = .atom u := by simp only [P, litPosFormula, hlit, ↓reduceIte]
      have hneq : lit.negFormula = .imp P ⊥ := by
        simp only [Literal.negFormula, Proposition.neg, hlit, hPeq, ↓reduceIte]
      have hmem_imp : Frege.Formula.imp P ⊥ ∈
          lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
          .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E] := by
        rw [← hneq]
        exact List.mem_cons_self
      exact hp8.mp (List.mem_cons_of_mem _ List.mem_cons_self) hmem_imp
    | false =>
      have hPeq : P = .imp lit.negFormula ⊥ := by
        simp [P, litPosFormula, Literal.negFormula, Proposition.neg, hlit]
      have hmem_imp : Frege.Formula.imp lit.negFormula ⊥ ∈
          lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
          .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E] := by
        rw [← hPeq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact hp8.mp List.mem_cons_self hmem_imp
  have hMsz : ∀ χ ∈ M, χ.size ≤ 30 := by
    have hEsz : E.size ≤ 19 := size_extDefFormula_le d
    have hAsz : A.size ≤ 3 := size_litPosFormula_le d.lhs
    have hBsz : B.size ≤ 3 := size_litPosFormula_le d.rhs
    have hPsz : P.size ≤ 3 := size_litPosFormula_le lit
    have hnsz : lit.negFormula.size ≤ 3 := size_negFormula_le lit
    intro χ hχ
    simp only [M, List.mem_cons, List.mem_nil_iff, or_false] at hχ
    rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [E, x, A, B, P, Proposition.size] at hEsz hAsz hBsz hPsz hnsz ⊢ <;> omega
  -- Discharge `[x, lit.negFormula]` via `frege_deduction_bounded`.
  obtain ⟨L, hL, hLmem, hLlen, hLsz⟩ := frege_deduction_bounded hp9 hMsz
  have hnsz : lit.negFormula.size ≤ 3 := size_negFormula_le lit
  have hxsz : x.size = 1 := rfl
  refine ⟨L, hL, hLmem ⊥ List.mem_cons_self, (Frege.proofSize_le_mul hLsz).trans ?_⟩
  simp only [M, List.length_cons, List.length_nil] at hLlen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith

private theorem frege_extClause_both (d : ER.ExtDef V)
    (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] ∈ L ∧
      Frege.proofSize L ≤ 400000 := by
  let E := extDefFormula d
  let x : Frege.Formula (V ⊕ ℕ) := .atom (.inr d.idx)
  let nx : Frege.Formula (V ⊕ ℕ) := Proposition.neg x
  let A := litPosFormula d.lhs
  let B := litPosFormula d.rhs
  have hEsz : E.size ≤ 19 := size_extDefFormula_le d
  have hAsz : A.size ≤ 3 := size_litPosFormula_le d.lhs
  have hBsz : B.size ≤ 3 := size_litPosFormula_le d.rhs
  have hnxsz : nx.size = 3 := rfl
  have hnotmem : ((.inr d.idx, true) : Literal (V ⊕ ℕ)) ∉ [d.lhs.negate, d.rhs.negate] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨fun h => hl (congrArg Prod.fst h).symm, fun h => hr (congrArg Prod.fst h).symm⟩
  -- Shared 11-line derivation of `⊥` from any context containing `E`, `¬x`, `A`, and `B`.
  have hbuild (Γ3 : List (Frege.Formula (V ⊕ ℕ))) (hE : E ∈ Γ3) (hnx : nx ∈ Γ3)
      (hA : A ∈ Γ3) (hB : B ∈ Γ3) :
      ∃ M, Frege.IsProof Γ3 M ∧ (⊥ : Frege.Formula (V ⊕ ℕ)) ∈ M ∧
        M.length ≤ 11 ∧ ∀ χ ∈ M, χ.size ≤ 30 := by
    have p1 : Frege.IsProof Γ3 [E] := Frege.IsProof.nil.hyp hE
    have p2 : Frege.IsProof Γ3 (.imp E (.imp (.and A B) x) :: [E]) := p1.ax (.andElimR _ _)
    have p3 := p2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have p6 := ((p3.hyp hA).hyp hB).ax (.andIntro A B)
    have p7 := p6.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
    have p8 := p7.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
    have p9 := p8.mp List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have p11 := (p9.hyp hnx).mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine ⟨_, p11, List.mem_cons_self, ?_, fun χ hχ => ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [E, x, nx, A, B, Proposition.size] at hEsz hAsz hBsz ⊢ <;> omega
  -- Case split on whether `d.lhs` and `d.rhs` coincide under `List.dedup`.
  by_cases hlr : d.lhs = d.rhs
  · have hgoal : Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] =
        Frege.Formula.imp nx (.imp B ⊥) := by
      rw [Clause.toFormula, List.dedup_cons_of_notMem hnotmem,
        List.dedup_cons_of_mem (hlr ▸ List.mem_singleton_self _),
        List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
      simp only [List.map_cons, List.map_nil, Frege.Formula.imps_cons, Frege.Formula.imps_nil,
        negFormula_negate_eq_litPosFormula]
      rfl
    rw [hgoal]
    have hAB : A = B := by simp only [A, B, hlr]
    obtain ⟨M, hM, hbot, hMlen, hMsz⟩ := hbuild ([E] ++ [nx, B])
      (by simp) (by simp) (hAB ▸ by simp) (by simp)
    obtain ⟨L, hL, hLmem, hLlen, hLsz⟩ := frege_deduction_bounded hM hMsz
    refine ⟨L, hL, hLmem ⊥ hbot, (Frege.proofSize_le_mul hLsz).trans ?_⟩
    simp only [List.length_cons, List.length_nil] at hLlen
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  · have hneq_neg : d.lhs.negate ≠ d.rhs.negate := fun h =>
      hlr (by simpa only [negate_negate] using congrArg Std.Sat.Literal.negate h)
    have hgoal : Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] =
        Frege.Formula.imp nx (.imp A (.imp B ⊥)) := by
      rw [Clause.toFormula, List.dedup_cons_of_notMem hnotmem,
        List.dedup_cons_of_notMem (by simpa only [List.mem_singleton] using hneq_neg),
        List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
      simp only [List.map_cons, List.map_nil, Frege.Formula.imps_cons, Frege.Formula.imps_nil,
        negFormula_negate_eq_litPosFormula]
      rfl
    rw [hgoal]
    obtain ⟨M, hM, hbot, hMlen, hMsz⟩ := hbuild ([E] ++ [nx, A, B])
      (by simp) (by simp) (by simp) (by simp)
    obtain ⟨L, hL, hLmem, hLlen, hLsz⟩ := frege_deduction_bounded hM hMsz
    refine ⟨L, hL, hLmem ⊥ hbot, (Frege.proofSize_le_mul hLsz).trans ?_⟩
    simp only [List.length_cons, List.length_nil] at hLlen
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith

private theorem ef_derive_extClauses {Γ : List (Frege.Formula (V ⊕ ℕ))}
    {ds : List (ER.ExtDef V)} (hds : ER.ValidExtSeq ds)
    {L : List (Frege.Formula (V ⊕ ℕ))} (hL : EF.IsProof Γ ⊥ L)
    (hmem : ∀ d ∈ ds, extDefFormula d ∈ L) :
    ∃ M, EF.IsProof Γ ⊥ (M ++ L) ∧ Frege.proofSize M ≤ 800000 * ds.length ∧
      ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ M ++ L := by
  induction hds with
  | nil =>
    exact ⟨[], hL, le_rfl, by simp only [List.flatMap_nil, List.not_mem_nil, false_implies,
      implies_true]⟩
  | @cons d ds _ hl hr _ ih =>
    -- Cut all three Tseitin defining clauses of `d` onto the accumulated `EF` proof.
    obtain ⟨M0, hM0, hsz0, hcl0⟩ := ih (fun e he => hmem e (List.mem_cons_of_mem _ he))
    have hd_in : extDefFormula d ∈ M0 ++ L :=
      List.mem_append_right _ (hmem d List.mem_cons_self)
    obtain ⟨L1, hL1, hc1, hsz1⟩ := frege_extClause_proj d true hl
    obtain ⟨L2, hL2, hc2, hsz2⟩ := frege_extClause_proj d false hr
    obtain ⟨L3, hL3, hc3, hsz3⟩ := frege_extClause_both d hl hr
    obtain ⟨K1, hK1, -, hK1sz, hK1m⟩ := EF.IsProof.cut_frege
      (hL1.mono (List.subset_append_right Γ _)) hM0
      (fun δ hδ => (List.mem_singleton.1 hδ) ▸ hd_in)
    obtain ⟨K2, hK2, -, hK2sz, hK2m⟩ := EF.IsProof.cut_frege
      (hL2.mono (List.subset_append_right Γ _)) hK1
      (fun δ hδ => List.mem_append_right _ ((List.mem_singleton.1 hδ) ▸ hd_in))
    obtain ⟨K3, hK3, -, hK3sz, hK3m⟩ := EF.IsProof.cut_frege
      (hL3.mono (List.subset_append_right Γ _)) hK2
      (fun δ hδ => List.mem_append_right _
        (List.mem_append_right _ ((List.mem_singleton.1 hδ) ▸ hd_in)))
    refine ⟨K3 ++ K2 ++ K1 ++ M0, by simpa only [List.append_assoc] using hK3, ?_, fun c hc => ?_⟩
    · simp only [Frege.proofSize_append, List.length_cons]
      omega
    · rw [List.flatMap_cons, List.mem_append] at hc
      rcases hc with hcd | hcds
      · simp only [ER.ExtDef.clauses, List.mem_cons, List.mem_nil_iff, or_false] at hcd
        rcases hcd with rfl | rfl | rfl
        · have hm := hK1m _ (by simpa only [↓reduceIte] using hc1)
          simpa only [List.append_assoc] using
            List.mem_append_right K3 (List.mem_append_right K2 hm)
        · have hm := hK2m _ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hc2)
          simpa only [List.append_assoc] using List.mem_append_right K3 hm
        · simpa only [List.append_assoc] using hK3m _ hc3
      · have hm := hcl0 c hcds
        simpa only [List.append_assoc] using
          List.mem_append_right K3 (List.mem_append_right K2 (List.mem_append_right K1 hm))

private theorem ef_replay_resProof {φ : CNF V} {ds : List (ER.ExtDef V)}
    {ls : List (Clause (V ⊕ ℕ))} {w : ℕ}
    (hls : (φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses).IsProof ls)
    (hw : ∀ c ∈ ls, c.width ≤ w)
    {L : List (Frege.Formula (V ⊕ ℕ))}
    (hL : EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ L)
    (hext : ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ L) :
    ∃ M, EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (M ++ L) ∧
      Frege.proofSize M ≤ ls.length * ((720 * w ^ 2 + 652 * w + 140) * (1440 * w + 2095)) ∧
      ∀ c ∈ ls, c.toFormula ∈ M ++ L := by
  set Γ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set stepSz := (720 * w ^ 2 + 652 * w + 140) * (1440 * w + 2095)
  induction hls with
  | nil =>
    exact ⟨[], hL, Nat.zero_le _, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | @mem ls c _ hc ih =>
    -- Clause from `φ` becomes an `EF` hypothesis; extension clauses are already present in `L`.
    have hcw : c.width ≤ w := hw c List.mem_cons_self
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    rcases List.mem_append.1 hc with hφ | hds
    · refine ⟨c.toFormula :: M0, hM0.hyp (List.mem_map_of_mem hφ), ?_, fun d hd => ?_⟩
      · have hcsz : c.toFormula.size ≤ 4 * w + 1 := (size_toFormula_le c).trans (by omega)
        have hstep : 4 * w + 1 ≤ stepSz := by
          simp only [stepSz]
          nlinarith
        simp only [Frege.proofSize_cons, List.length_cons]
        nlinarith
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem0 d hd)
    · refine ⟨M0, hM0, ?_, fun d hd => ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_append_right _ (hext d hds)
        · exact hmem0 d hd
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    -- Replay a width-`w` resolution step via `frege_resolvent_symbolSize` and `cut_frege`.
    have hw₁ : c₁.width ≤ w := hw c₁ (List.mem_cons_of_mem _ h₁)
    have hw₂ : c₂.width ≤ w := hw c₂ (List.mem_cons_of_mem _ h₂)
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    obtain ⟨K, hK, hR, hKsz⟩ := frege_resolvent_symbolSize hw₁ hw₂ v
    obtain ⟨K', hK', -, hK'sz, hK'm⟩ := EF.IsProof.cut_frege
      (hK.mono (List.subset_append_right Γ _)) hM0 (fun δ hδ => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hδ
        rcases hδ with rfl | rfl
        · exact hmem0 c₁ h₁
        · exact hmem0 c₂ h₂)
    refine ⟨K' ++ M0, by simpa only [List.append_assoc] using hK', ?_, fun d hd => ?_⟩
    · simp only [Frege.proofSize_append, List.length_cons]
      have hK'le : Frege.proofSize K' ≤ stepSz := hK'sz.trans hKsz
      nlinarith
    · rcases List.mem_cons.1 hd with rfl | hd
      · simpa only [List.append_assoc] using hK'm _ hR
      · simpa only [List.append_assoc] using List.mem_append_right K' (hmem0 d hd)

end ExtClausesAndReplay

/-- **Tseitin (1968) / Cook–Reckhow (1979, Section 4) Width-Free Quartic Simulation `ER → EF`.** -/
theorem ER.RefutableInSize.toEF {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : ER.RefutableInSize φ s) :
    EF.RefutableInSize
      ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) (10 ^ 7 * (s + 1) ^ 4) := by
  -- Prune the proof to pivot variables, then emit extensions, defining clauses, and replay.
  obtain ⟨ds, ls, hds, hls, hnil, hsz⟩ := h
  obtain ⟨ls', hls', hnil', hlen', hwidth'⟩ := prune_refutation_width hls hnil
  have hL0 := isProof_extLines φ hds
  have hL0sz : Frege.proofSize (ds.map extDefFormula) ≤ 19 * ds.length := by
    have h1 := Frege.proofSize_le_mul (L := ds.map extDefFormula) (w := 19) fun ψ hψ => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hψ
      exact size_extDefFormula_le d
    rwa [List.length_map, Nat.mul_comm] at h1
  obtain ⟨M1, hM1, hM1sz, hcl1⟩ := ef_derive_extClauses hds hL0
    (fun d hd => List.mem_map_of_mem hd)
  obtain ⟨M2, hM2, hM2sz, hmem2⟩ := ef_replay_resProof hls' hwidth' hM1 hcl1
  have hbot : (⊥ : Frege.Formula (V ⊕ ℕ)) ∈ M2 ++ (M1 ++ ds.map extDefFormula) :=
    hmem2 [] hnil'
  refine ⟨M2 ++ (M1 ++ ds.map extDefFormula), hM2, hbot, ?_⟩
  -- Combine symbol-size bounds into the quartic budget `10 ^ 7 * (s + 1) ^ 4`.
  simp only [Frege.proofSize_append]
  have hds_le : ds.length ≤ s := by omega
  have hls_le : ls.length ≤ s := by omega
  have hls'_le : ls'.length ≤ s := hlen'.trans hls_le
  have hstep1 : 720 * (2 * ls.length) ^ 2 + 652 * (2 * ls.length) + 140 ≤ 2880 * (s + 1) ^ 2 := by
    nlinarith
  have hstep2 : 1440 * (2 * ls.length) + 2095 ≤ 2880 * (s + 1) := by omega
  have hM2_bound : Frege.proofSize M2 ≤ s * (2880 * (s + 1) ^ 2 * (2880 * (s + 1))) :=
    hM2sz.trans (Nat.mul_le_mul hls'_le (Nat.mul_le_mul hstep1 hstep2))
  have h1 : s * (2880 * (s + 1) ^ 2 * (2880 * (s + 1))) ≤ 8300000 * (s + 1) ^ 4 := by
    calc s * (2880 * (s + 1) ^ 2 * (2880 * (s + 1)))
        = 8294400 * (s * (s + 1) ^ 3) := by ring
      _ ≤ 8294400 * ((s + 1) * (s + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ s))
      _ = 8294400 * (s + 1) ^ 4 := by ring
      _ ≤ 8300000 * (s + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (800000 + 19) * ds.length ≤ 800019 * (s + 1) ^ 4 := by
    have hpow : ds.length ≤ (s + 1) ^ 4 :=
      hds_le.trans ((Nat.le_succ s).trans (Nat.le_self_pow (by decide) (s + 1)))
    exact Nat.mul_le_mul_left 800019 hpow
  omega

end Cslib.Logic.PL
