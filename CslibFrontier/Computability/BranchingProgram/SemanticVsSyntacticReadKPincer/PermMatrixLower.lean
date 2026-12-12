/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Exponential Read-Once Lower Bounds for Permutation Matrices

Proves the pure-`ℕ` exponential lower bound for `isPermMatrix n` against syntactic read-once
nondeterministic branching programs (`isPermMatrix_readOne_nbp_lower_bound`, after
Krause–Meinel–Waack 1991 and Jukna 1988) and transfers it via the deterministic read-once
collapse to all-input semantic read-once deterministic branching programs
(`isPermMatrix_semanticReadOne_bp_lower_bound`).

## Main results

* `Cslib.BranchingPrograms.permCount_le_pow_mul_factorial`: elementary `ℕ` sparse-permanent upper
  bound (`r ^ t * (b - t)!`) when at least `t` rows have degree `≤ r`.
* `Cslib.BranchingPrograms.isPermMatrix_readOne_nbp_lower_bound`: for all `n ≥ 16`, every syntactic
  read-once `NBP` recognizing `isPermMatrix n` satisfies
  `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` and `2 ^ (n / 72) ≤ P.wireCount`.
* `Cslib.BranchingPrograms.isPermMatrix_semanticReadOne_bp_lower_bound`: transfers the same
  exponential lower bound to all-input semantic read-once deterministic `BP`s computing
  `isPermMatrix n` or `!isPermMatrix n`.

## Implementation notes

* Every accepting walk on `permMat π` tests all `n ^ 2` matrix entries (`permMat_full_reachVars`),
  so each permutation `π` crosses a balanced cut edge `e` splitting variables into `Ae` and
  `Be = Aeᶜ` of sizes `⌊n^2 / 2⌋` and `⌈n^2 / 2⌉`.
* Hybrid gluing on `Ae ∪ Be` forces every permutation in the fiber of `e` to factor into a block
  permutation on `SA → TA` inside `Ae` and `SAᶜ → TAᶜ` inside `Be`
  (`permMatrix_fiber_card_le_prod`).
* Balanced splits (`n / 8 ≤ a ≤ n - n / 8`) lose a binomial factor `C(n, a) ≥ 7 ^ (n / 8)`, while
  skewed splits trigger `permCount_le_pow_mul_factorial` on the larger block
  (`nine_pow_le_eight_pow_mul_skew_perm`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Elementary sparse-permanent upper bound -/

/-- Elementary `ℕ` sparse-permanent upper bound (zero `Real`, zero Brégman): for any relation
`adj : Fin b → Fin b → Bool` with at least `t` rows having at most `r` true entries (`t ≤ b`),
at most `r ^ t * (b - t).factorial` permutations `σ : Equiv.Perm (Fin b)` satisfy
`∀ i, adj i (σ i) = true`. -/
theorem permCount_le_pow_mul_factorial {b r t : ℕ} (htb : t ≤ b) (adj : Fin b → Fin b → Bool)
    (hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r)) :
    #{σ : Equiv.Perm (Fin b) | ∀ i : Fin b, adj i (σ i) = true} ≤
      r ^ t * (b - t).factorial := by
  classical
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hlight
  let Good : Finset (Equiv.Perm (Fin b)) := univ.filter fun σ => ∀ i : Fin b, adj i (σ i) = true
  let restrict (σ : Equiv.Perm (Fin b)) : S → Fin b := fun i => σ i.val
  let Valid : Finset (S → Fin b) := univ.filter fun f => ∀ i : S, adj i.val (f i) = true
  have him_sub : Good.image restrict ⊆ Valid := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨σ, hσ, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun i => (Finset.mem_filter.mp hσ).right i.val⟩
  -- Bound the number of valid assignments on the `t` light rows `S` by `r ^ t`.
  have hcard_Valid : #Valid ≤ r ^ t := by
    let eV : {f : S → Fin b // f ∈ Valid} ≃ (∀ i : S, {j : Fin b // adj i.val j = true}) :=
      { toFun := fun f i => ⟨f.val i, (Finset.mem_filter.mp f.property).right i⟩
        invFun := fun g =>
          ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨mem_univ _, fun i => (g i).property⟩⟩
        left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
        right_inv := fun _ => funext fun _ => Subtype.ext rfl }
    have heq : #Valid = ∏ i : S, #{j : Fin b | adj i.val j = true} := by
      rw [← Fintype.card_coe, Fintype.card_congr eV, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
    rw [heq]
    calc ∏ i : S, #{j : Fin b | adj i.val j = true}
        ≤ ∏ _i : S, r := Finset.prod_le_prod fun i _ =>
            (Finset.mem_filter.mp (hSsub i.property)).right
      _ = r ^ t := by simp [hScard]
  -- Bound each restriction fiber by `(b - t)!` via `σ ↦ σ₀⁻¹ ∘ σ` on `Sᶜ`.
  have hfib_le : ∀ f ∈ Good.image restrict,
      #(Good.filter fun σ => restrict σ = f) ≤ (b - t).factorial := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨σ₀, _, rfl⟩
    let toSubPerm (σ : Equiv.Perm (Fin b)) (hσ : restrict σ = restrict σ₀) :
        Equiv.Perm ↥(Sᶜ : Finset (Fin b)) :=
      { toFun := fun x =>
          ⟨(σ₀.symm * σ) x.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ x.val = σ₀ ((σ₀.symm * σ) x.val) := by simp
            have h2 : σ ((σ₀.symm * σ) x.val) = σ₀ ((σ₀.symm * σ) x.val) :=
              congrFun hσ ⟨_, hmem⟩
            have h3 : x.val = (σ₀.symm * σ) x.val := σ.injective (h1.trans h2.symm)
            exact Finset.mem_compl.mp x.property (h3 ▸ hmem)⟩
        invFun := fun y =>
          ⟨(σ.symm * σ₀) y.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ₀ y.val = σ ((σ.symm * σ₀) y.val) := by simp
            have h2 : σ ((σ.symm * σ₀) y.val) = σ₀ ((σ.symm * σ₀) y.val) :=
              congrFun hσ ⟨_, hmem⟩
            have h3 : y.val = (σ.symm * σ₀) y.val := σ₀.injective (h1.trans h2)
            exact Finset.mem_compl.mp y.property (h3 ▸ hmem)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    let F := Good.filter fun σ => restrict σ = restrict σ₀
    have hinj : Function.Injective (fun σ : F =>
        toSubPerm σ.val (Finset.mem_filter.mp σ.property).right) := by
      intro σ₁ σ₂ heq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ S
      · have h1 := congrFun (Finset.mem_filter.mp σ₁.property).right ⟨i, hi⟩
        have h2 := congrFun (Finset.mem_filter.mp σ₂.property).right ⟨i, hi⟩
        exact h1.trans h2.symm
      · have hv := congrArg (fun τ : Equiv.Perm ↥(Sᶜ : Finset (Fin b)) =>
            (τ ⟨i, Finset.mem_compl.mpr hi⟩).val) heq
        exact σ₀.symm.injective hv
    have hcard_c : Fintype.card ↥(Sᶜ : Finset (Fin b)) = b - t := by
      have h1 : #(Sᶜ : Finset (Fin b)) + #S = b := by
        rw [Finset.card_compl_add_card, Fintype.card_fin]
      rw [hScard] at h1
      have h2 := Nat.sub_add_cancel htb
      rw [Fintype.card_coe]
      omega
    calc #F = Fintype.card F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card (Equiv.Perm ↥(Sᶜ : Finset (Fin b))) := Fintype.card_le_of_injective _ hinj
      _ = (Fintype.card ↥(Sᶜ : Finset (Fin b))).factorial := Fintype.card_perm
      _ = (b - t).factorial := by rw [hcard_c]
  -- Sum over restriction fibers.
  have hpart : #Good = ∑ f ∈ Good.image restrict, #(Good.filter fun σ => restrict σ = f) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := restrict) (t := Good.image restrict)
      (fun σ hσ => Finset.mem_image_of_mem restrict hσ)]
  calc #Good = ∑ f ∈ Good.image restrict, #(Good.filter fun σ => restrict σ = f) := hpart
    _ ≤ ∑ _f ∈ Good.image restrict, (b - t).factorial := Finset.sum_le_sum hfib_le
    _ = #(Good.image restrict) * (b - t).factorial := by simp
    _ ≤ #Valid * (b - t).factorial := Nat.mul_le_mul_right _ (Finset.card_le_card him_sub)
    _ ≤ r ^ t * (b - t).factorial := Nat.mul_le_mul_right _ hcard_Valid

/-! ### Permutation-matrix helpers and cut-fiber bounds -/

/-- Filtering `List.finRange n` by equality with `a : Fin n` yields the singleton `[a]`. -/
theorem filter_finRange_eq_singleton {n : ℕ} (a : Fin n) :
    (List.finRange n).filter (fun x => decide (x = a)) = [a] := by
  have hnd : ((List.finRange n).filter (fun x => decide (x = a))).Nodup :=
    (List.nodup_finRange n).filter _
  have hmem : ∀ x, x ∈ (List.finRange n).filter (fun x => decide (x = a)) ↔ x = a := by
    intro x
    simp
  cases hl : (List.finRange n).filter (fun x => decide (x = a)) with
  | nil =>
    have hcontra : a ∈ ([] : List (Fin n)) := hl ▸ (hmem a).mpr rfl
    simp at hcontra
  | cons b t =>
    have hb : b = a := (hmem b).mp (hl ▸ List.mem_cons_self ..)
    rw [hb] at hl ⊢
    cases t with
    | nil => rfl
    | cons c t' =>
      have hc : c = a := (hmem c).mp (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hc] at hl
      rw [hl] at hnd
      simp at hnd

private def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun c =>
    if h : 0 < n then
      decide (π ⟨c.val / n, (Nat.div_lt_iff_lt_mul h).mpr c.isLt⟩ =
        ⟨c.val % n, Nat.mod_lt c.val h⟩)
    else false

private theorem permMat_cell {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat π (pmCell n i j) = decide (π i = j) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact Fin.elim0 i
  simp [permMat, hn, Fin.ext_iff, pmCell_val_div, pmCell_val_mod]

private theorem isPermMatrix_permMat {n : ℕ} (π : Equiv.Perm (Fin n)) :
    isPermMatrix n (permMat π) = true := by
  rw [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro i
    have heq : (fun j : Fin n => permMat π (pmCell n i j)) = fun j => decide (j = π i) :=
      funext fun j => by rw [permMat_cell, decide_eq_decide, eq_comm]
    change ((List.finRange n).countP fun j => permMat π (pmCell n i j)) = 1
    rw [heq, List.countP_eq_length_filter, filter_finRange_eq_singleton]
    rfl
  · intro j
    have heq : (fun i : Fin n => permMat π (pmCell n i j)) = fun i => decide (i = π.symm j) :=
      funext fun i => by
        rw [permMat_cell, decide_eq_decide]
        exact (Equiv.eq_symm_apply π).symm
    change ((List.finRange n).countP fun i => permMat π (pmCell n i j)) = 1
    rw [heq, List.countP_eq_length_filter, filter_finRange_eq_singleton]
    rfl

private theorem isPermMatrix_iff_finset {n : ℕ} (x : Fin (n * n) → Bool) :
    isPermMatrix n x = true ↔
      (∀ i : Fin n, #{j : Fin n | x (pmCell n i j) = true} = 1) ∧
      (∀ j : Fin n, #{i : Fin n | x (pmCell n i j) = true} = 1) := by
  have hcount : ∀ f : Fin n → Bool, (List.finRange n).countP f = #{j : Fin n | f j = true} := by
    intro f
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter f).Nodup := (List.nodup_finRange n).filter f
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext j
    simp
  rw [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, beq_iff_eq]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · change ((List.finRange n).countP fun j => x (pmCell n i j)) = 1 ↔ _
    rw [hcount]
  · change ((List.finRange n).countP fun i => x (pmCell n i j)) = 1 ↔ _
    rw [hcount]

private theorem isPermMatrix_update_flip_false {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n * n)) :
    isPermMatrix n (Function.update (permMat π) c (!(permMat π c))) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact Fin.elim0 c
  let i : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul hn).mpr c.isLt⟩
  let j₀ : Fin n := ⟨c.val % n, Nat.mod_lt c.val hn⟩
  have hceq : pmCell n i j₀ = c := Fin.ext (Nat.div_add_mod' c.val n)
  have hrow := ((isPermMatrix_iff_finset _).mp htrue).left i
  by_cases hp : π i = j₀
  · have hemp : (univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hjj : j = j₀
      · subst hjj
        rw [hceq, Function.update_self, ← hceq, permMat_cell, hp]
        simp
      · have hne : pmCell n i j ≠ c := fun heq =>
          hjj (pmCell_injective n i j i j₀ (heq.trans hceq.symm)).right
        rw [Function.update_of_ne hne, permMat_cell, hp]
        simp [Ne.symm hjj]
    rw [hemp, Finset.card_empty] at hrow
    omega
  · have htwo : ({j₀, π i} : Finset (Fin n)) ⊆ univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true := by
      intro j hj
      rw [mem_filter]
      refine ⟨mem_univ j, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [hceq, Function.update_self, ← hceq, permMat_cell]
        simp [hp]
      · rw [Finset.mem_singleton.mp hj']
        have hne : pmCell n i (π i) ≠ c := fun heq =>
          hp (pmCell_injective n i (π i) i j₀ (heq.trans hceq.symm)).right
        rw [Function.update_of_ne hne, permMat_cell]
        simp
    have hcard2 : ({j₀, π i} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hp)
    have hle := Finset.card_le_card htwo
    omega

private theorem exists_cut_edge_of_source_walk {m V : ℕ} {α : Type*} [DecidableEq α]
    (P : NBP (Fin m) α V) (thr : ℕ) {v : Fin V} (π : NBP.Walk P P.sourceNode v) {x : Fin m → α}
    (hact : π.Active x) (hhi : thr < (P.reachVars P.sourceNode v).card) :
    ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail)
      (π₂ : NBP.Walk P e.head v),
      π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
      (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
      thr < (P.reachVars P.sourceNode e.head).card := by
  have hrec : ∀ {u v : Fin V} (π : NBP.Walk P u v) (π₀ : NBP.Walk P P.sourceNode u),
      π₀.Active x → π.Active x →
      (P.reachVars P.sourceNode u).card ≤ thr →
      thr < (P.reachVars P.sourceNode v).card →
      ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail)
        (π₂ : NBP.Walk P e.head v),
        π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
        (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
        thr < (P.reachVars P.sourceNode e.head).card := by
    intro u v π
    induction π with
    | nil u =>
      intro _ _ _ h1 h2
      omega
    | @cons u w v e ht hh rest ih =>
      intro π₀ hπ₀ hact h1 h2
      rcases hact with ⟨he_on, hrest_on⟩
      by_cases hw : thr < (P.reachVars P.sourceNode w).card
      · subst ht hh
        exact ⟨e, π₀, rest, hπ₀, he_on, hrest_on, h1, hw⟩
      · have hw_le : (P.reachVars P.sourceNode w).card ≤ thr := by omega
        let hstep : NBP.Walk P u w := NBP.Walk.cons e ht hh (.nil w)
        have hstep_on : hstep.Active x := by simp [hstep, NBP.Walk.Active, he_on]
        exact ih (π₀.append hstep) ((NBP.Walk.active_append x π₀ hstep).mpr ⟨hπ₀, hstep_on⟩)
          hrest_on hw_le h2
  have hlo : (P.reachVars P.sourceNode P.sourceNode).card ≤ thr := by
    rw [NBP.reachVars_self, Finset.card_empty]
    exact Nat.zero_le thr
  exact hrec π (.nil P.sourceNode) trivial hact hlo hhi

private theorem pow_seven_le_choose_div_eight {n : ℕ} :
    7 ^ (n / 8) ≤ n.choose (n / 8) := by
  set k := n / 8
  have h8k : 8 * k ≤ n := Nat.mul_div_le n 8
  have hfact : ∀ j : ℕ, j ≤ k → 7 ^ j * j.factorial ≤ n.descFactorial j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hih := ih (Nat.le_of_succ_le hj)
      rw [Nat.descFactorial_succ, pow_succ, Nat.factorial_succ]
      have hfac : 7 * (j + 1) ≤ n - j := by omega
      calc 7 ^ j * 7 * ((j + 1) * j.factorial)
          = (7 * (j + 1)) * (7 ^ j * j.factorial) := by ring
        _ ≤ (n - j) * n.descFactorial j := Nat.mul_le_mul hfac hih
  have hdesc := hfact k le_rfl
  have hch : n.choose k * k.factorial = n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  rw [← hch] at hdesc
  exact Nat.le_of_mul_le_mul_right hdesc (Nat.factorial_pos k)

private theorem card_perm_filter_le_factorial {k : ℕ} (adj : Fin k → Fin k → Bool) :
    #{σ : Equiv.Perm (Fin k) | ∀ i, adj i (σ i) = true} ≤ k.factorial := by
  calc _ ≤ Fintype.card (Equiv.Perm (Fin k)) := Finset.card_le_univ _
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Skewed-block case of the fiber bound: when a block of size `b > n - n / 8` contains at most
`(n^2 + 1) / 2` allowed cells, at least `b / 10` rows have degree `≤ 4 * b / 5`, forcing the
exponential `9 ^ (n / 12) / 8 ^ (n / 12)` permanent decay via `permCount_le_pow_mul_factorial`. -/
private theorem nine_pow_le_eight_pow_mul_skew_perm {n b : ℕ} (hn : 16 ≤ n) (hb_le : b ≤ n)
    (hb_ge : n - n / 8 < b) (adj : Fin b → Fin b → Bool)
    (hcnt : ∑ i : Fin b, #{j : Fin b | adj i j = true} ≤ (n * n + 1) / 2) :
    9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} *
      (n - b).factorial ≤ 8 ^ (n / 12) * n.factorial := by
  set r := 4 * b / 5
  set t := b / 10
  have htb : t ≤ b := Nat.div_le_self b 10
  -- Mark-off counting on heavy rows (`deg > r`) guarantees at least `t` light rows (`deg ≤ r`).
  let Heavy : Finset (Fin b) := univ.filter fun i : Fin b => r < #{j : Fin b | adj i j = true}
  have hheavy_mul : (r + 1) * #Heavy ≤ (n * n + 1) / 2 := by
    calc (r + 1) * #Heavy = ∑ _i ∈ Heavy, (r + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Heavy, #{j : Fin b | adj i j = true} :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right
      _ ≤ ∑ i : Fin b, #{j : Fin b | adj i j = true} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ (n * n + 1) / 2 := hcnt
  have hheavy_le : #Heavy ≤ b - t := by
    by_contra hgt
    push Not at hgt
    have hbt1 : b - t + 1 ≤ #Heavy := hgt
    have h1 : 10 * (b - t + 1) ≥ 9 * b := by omega
    have h2 : 5 * (r + 1) ≥ 4 * b := by omega
    have h3 : 8 * b ≥ 7 * n + 1 := by omega
    have hdiv : 2 * ((n * n + 1) / 2) ≤ n * n + 1 := Nat.mul_div_le (n * n + 1) 2
    have hmul_lt : (n * n + 1) / 2 < (r + 1) * (b - t + 1) := by nlinarith
    have hmul_le : (r + 1) * (b - t + 1) ≤ (r + 1) * #Heavy := Nat.mul_le_mul_left _ hbt1
    omega
  have hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r) := by
    have hcompl : Heavyᶜ = univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r := by
      ext i
      simp [Heavy]
    rw [← hcompl, Finset.card_compl, Fintype.card_fin]
    omega
  have hperm := permCount_le_pow_mul_factorial htb adj hlight
  -- Convert `r ^ t * (b - t)!` into `(8 / 9) ^ t * b!` using `9 * r ≤ 8 * (b - j)` for `j < t`.
  have hratio : ∀ j : ℕ, j ≤ t → 9 ^ j * r ^ j * (b - j).factorial ≤ 8 ^ j * b.factorial := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hih := ih (Nat.le_of_succ_le hj)
      have hstep : 9 * r ≤ 8 * (b - j) := by omega
      have hbj : b - j = (b - (j + 1)) + 1 := by omega
      have hfact_step : (b - j).factorial = (b - j) * (b - (j + 1)).factorial := by
        conv_lhs => rw [hbj, Nat.factorial_succ, ← hbj]
      calc 9 ^ (j + 1) * r ^ (j + 1) * (b - (j + 1)).factorial
          = (9 * r) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) := by ring
        _ ≤ (8 * (b - j)) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) :=
            Nat.mul_le_mul_right _ hstep
        _ = 8 * (9 ^ j * r ^ j * ((b - j) * (b - (j + 1)).factorial)) := by ring
        _ = 8 * (9 ^ j * r ^ j * (b - j).factorial) := by rw [← hfact_step]
        _ ≤ 8 * (8 ^ j * b.factorial) := Nat.mul_le_mul_left 8 hih
        _ = 8 ^ (j + 1) * b.factorial := by ring
  have ht_ge : n / 12 ≤ t := by omega
  have h9t := hratio t le_rfl
  have hmono : 9 ^ (n / 12) * (r ^ t * (b - t).factorial) ≤ 8 ^ (n / 12) * b.factorial := by
    have hmul8 : 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) ≤
        8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) := by
      have hpow8 : 8 ^ (t - n / 12) * 8 ^ (n / 12) = 8 ^ t := by
        rw [← pow_add, Nat.sub_add_cancel ht_ge]
      have hpow9 : 8 ^ (t - n / 12) * 9 ^ (n / 12) ≤ 9 ^ t := by
        calc 8 ^ (t - n / 12) * 9 ^ (n / 12)
            ≤ 9 ^ (t - n / 12) * 9 ^ (n / 12) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
          _ = 9 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht_ge]
      calc 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial))
          = (8 ^ (t - n / 12) * 9 ^ (n / 12)) * (r ^ t * (b - t).factorial) := by ring
        _ ≤ 9 ^ t * (r ^ t * (b - t).factorial) := Nat.mul_le_mul_right _ hpow9
        _ = 9 ^ t * r ^ t * (b - t).factorial := by ring
        _ ≤ 8 ^ t * b.factorial := h9t
        _ = 8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) := by
            rw [← hpow8]
            ring
    exact Nat.le_of_mul_le_mul_left hmul8 (Nat.pow_pos (by decide))
  have hfact_mul : b.factorial * (n - b).factorial ≤ n.factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial hb_le
    have h1 : 1 ≤ n.choose b := Nat.choose_pos hb_le
    calc b.factorial * (n - b).factorial = 1 * (b.factorial * (n - b).factorial) := by ring
      _ ≤ n.choose b * (b.factorial * (n - b).factorial) := Nat.mul_le_mul_right _ h1
      _ = n.factorial := by rw [← Nat.mul_assoc, hch]
  calc 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} * (n - b).factorial
      ≤ (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) * (n - b).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hperm)
    _ ≤ (8 ^ (n / 12) * b.factorial) * (n - b).factorial := Nat.mul_le_mul_right _ hmono
    _ = 8 ^ (n / 12) * (b.factorial * (n - b).factorial) := by ring
    _ ≤ 8 ^ (n / 12) * n.factorial := Nat.mul_le_mul_left _ hfact_mul

private theorem nine_pow_le_eight_pow_mul_perm_fiber {n a : ℕ} (hn : 16 ≤ n) (ha : a ≤ n)
    (adjA : Fin a → Fin a → Bool) (adjC : Fin (n - a) → Fin (n - a) → Bool)
    (hcntA : ∑ i : Fin a, #{j : Fin a | adjA i j = true} ≤ (n * n + 1) / 2)
    (hcntC : ∑ i : Fin (n - a), #{j : Fin (n - a) | adjC i j = true} ≤ (n * n + 1) / 2) :
    9 ^ (n / 12) *
      (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
        #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true}) ≤
      8 ^ (n / 12) * n.factorial := by
  by_cases hbal : n / 8 ≤ a ∧ n / 8 ≤ n - a
  · -- Balanced block split: `n.choose a ≥ 7 ^ (n / 8)` supplies the exponential decay directly.
    have hA_le := card_perm_filter_le_factorial adjA
    have hC_le := card_perm_filter_le_factorial adjC
    have hchoose_ge : n.choose (n / 8) ≤ n.choose a := by
      rcases le_or_gt a (n / 2) with hle | hgt
      · exact Cslib.choose_le_choose_of_le_of_le_half hbal.left hle
      · have hsym : n.choose a = n.choose (n - a) := (Nat.choose_symm ha).symm
        rw [hsym]
        exact Cslib.choose_le_choose_of_le_of_le_half hbal.right (by omega)
    have h7 : 7 ^ (n / 8) ≤ n.choose a := pow_seven_le_choose_div_eight.trans hchoose_ge
    have h9le : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * n.choose a := by
      calc 9 ^ (n / 12) ≤ (8 * 7) ^ (n / 12) := Nat.pow_le_pow_left (by decide) _
        _ = 8 ^ (n / 12) * 7 ^ (n / 12) := Nat.mul_pow 8 7 _
        _ ≤ 8 ^ (n / 12) * 7 ^ (n / 8) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 8 ^ (n / 12) * n.choose a := Nat.mul_le_mul_left _ h7
    calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
            #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
        ≤ (8 ^ (n / 12) * n.choose a) * (a.factorial * (n - a).factorial) :=
          Nat.mul_le_mul h9le (Nat.mul_le_mul hA_le hC_le)
      _ = 8 ^ (n / 12) * (n.choose a * a.factorial * (n - a).factorial) := by ring
      _ = 8 ^ (n / 12) * n.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial ha]
  · -- Skewed block split: apply the sparse-permanent bound to the larger block.
    by_cases ha_lt : a < n / 8
    · have hc_ge : n - n / 8 < n - a := by omega
      have hA_le : #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} ≤
          (n - (n - a)).factorial := by
        have haeq : a = n - (n - a) := by omega
        rw [← haeq]
        exact card_perm_filter_le_factorial adjA
      calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
          = 9 ^ (n / 12) * #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} *
              #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} := by ring
        _ ≤ 9 ^ (n / 12) * #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} *
              (n - (n - a)).factorial := Nat.mul_le_mul_left _ hA_le
        _ ≤ 8 ^ (n / 12) * n.factorial :=
            nine_pow_le_eight_pow_mul_skew_perm hn (Nat.sub_le n a) hc_ge adjC hcntC
    · have ha_ge : n - n / 8 < a := by omega
      have hC_le := card_perm_filter_le_factorial adjC
      calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
          = 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} := by ring
        _ ≤ 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              (n - a).factorial := Nat.mul_le_mul_left _ hC_le
        _ ≤ 8 ^ (n / 12) * n.factorial :=
            nine_pow_le_eight_pow_mul_skew_perm hn ha ha_ge adjA hcntA

private theorem hybrid_cell_mem_iff {n : ℕ} {Ae : Finset (Fin (n * n))}
    (cellOf : Fin n → Fin (n * n)) (x₁ x₂ : Fin n)
    (hcard : #{k : Fin n | (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true} =
      1) :
    cellOf x₁ ∈ Ae ↔ cellOf x₂ ∈ Ae := by
  constructor
  · intro h1
    by_contra h2
    have hne : x₁ ≠ x₂ := fun heq => h2 (heq ▸ h1)
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true := by
      intro k hk
      rw [mem_filter]
      refine ⟨mem_univ k, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simp [h1]
      · rw [Finset.mem_singleton.mp hk']
        simp [h2]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  · intro h2
    by_contra h1
    have hemp : (univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hk : cellOf k ∈ Ae
      · have hne : k ≠ x₁ := fun heq => h1 (heq ▸ hk)
        simp [hk, hne]
      · have hne : k ≠ x₂ := fun heq => hk (heq ▸ h2)
        simp [hk, hne]
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- Total number of `true` cells of a sub-block indexed by subsets `S, T ⊆ Fin n` inside a matrix
cell set `E ⊆ Fin (n * n)` is at most `#E`. -/
private theorem sum_card_block_adj_le {n k : ℕ} {S T : Finset (Fin n)}
    (eS : Fin k ≃ S) (eT : Fin k ≃ T) (E : Finset (Fin (n * n))) :
    ∑ u : Fin k, #{v : Fin k | decide (pmCell n (eS u).val (eT v).val ∈ E) = true} ≤ #E := by
  let adj (u v : Fin k) : Bool := decide (pmCell n (eS u).val (eT v).val ∈ E)
  have hsum_eq : (∑ u : Fin k, #{v : Fin k | adj u v = true}) =
      #(univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  rw [hsum_eq]
  have hinj : Set.InjOn (fun uv : Fin k × Fin k => pmCell n (eS uv.fst).val (eT uv.snd).val)
      (univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true) := by
    intro p₁ _ p₂ _ h
    have ⟨h1, h2⟩ := pmCell_injective n _ _ _ _ h
    exact Prod.ext (eS.injective (Subtype.ext h1)) (eT.injective (Subtype.ext h2))
  have hsub : (univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true).image
      (fun uv => pmCell n (eS uv.fst).val (eT uv.snd).val) ⊆ E := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨uv, huv, rfl⟩
    exact of_decide_eq_true (Finset.mem_filter.mp huv).right
  calc #(univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true)
      = #((univ.filter fun uv : Fin k × Fin k => adj uv.fst uv.snd = true).image
          (fun uv => pmCell n (eS uv.fst).val (eT uv.snd).val)) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #E := Finset.card_le_card hsub

/-- Any family of permutations closed under gluing on a balanced matrix partition `Ae ∪ Aeᶜ` against
a reference permutation `π₀` satisfies the `9 ^ (n / 12) / 8 ^ (n / 12)` density bound. -/
private theorem nine_pow_le_eight_pow_mul_hybrid_family {n : ℕ} (hn : 16 ≤ n)
    (F : Finset (Equiv.Perm (Fin n))) (Ae : Finset (Fin (n * n))) (π₀ : Equiv.Perm (Fin n))
    (hAe_card : #Ae = n * n / 2)
    (hhybrid : ∀ π ∈ F,
      isPermMatrix n (fun c => if c ∈ Ae then permMat π c else permMat π₀ c) = true) :
    9 ^ (n / 12) * #F ≤ 8 ^ (n / 12) * n.factorial := by
  classical
  let Be : Finset (Fin (n * n)) := Aeᶜ
  have hBe_card : #Be = (n * n + 1) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hAe_card]
    omega
  -- Fixed row/col partition from `π₀`: rows whose `π₀`-entry falls in `Ae` vs. `Be`.
  let SA : Finset (Fin n) := univ.filter fun i => pmCell n i (π₀ i) ∈ Ae
  let TA : Finset (Fin n) := SA.image π₀
  have hTA_mem : ∀ j : Fin n, j ∈ TA ↔ pmCell n (π₀.symm j) j ∈ Ae := fun j => by
    simp only [TA, Finset.mem_image, SA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
    · intro h
      exact ⟨π₀.symm j, by simpa using h, by simp⟩
  have hTA_card : #TA = #SA := Finset.card_image_of_injective SA π₀.injective
  set a := #SA
  have ha_le : a ≤ n := (Finset.card_le_univ SA).trans (by simp)
  have hSC_card : #(SAᶜ : Finset (Fin n)) = n - a := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hTC_card : #(TAᶜ : Finset (Fin n)) = n - a := by
    rw [Finset.card_compl, Fintype.card_fin, hTA_card]
  -- Every `π ∈ F` respects the block partition (`SA → TA` in `Ae`, `SAᶜ → TAᶜ` in `Be`).
  have hblock : ∀ π ∈ F,
      (∀ i ∈ SA, π i ∈ TA ∧ pmCell n i (π i) ∈ Ae) ∧
      (∀ i ∉ SA, π i ∉ TA ∧ pmCell n i (π i) ∈ Be) := by
    intro π hπ
    have hpm := (isPermMatrix_iff_finset _).mp (hhybrid π hπ)
    have hrow_iff : ∀ i : Fin n, pmCell n i (π i) ∈ Ae ↔ i ∈ SA := fun i => by
      have hr : #{j : Fin n | (if pmCell n i j ∈ Ae then decide (j = π i)
          else decide (j = π₀ i)) = true} = 1 := by
        convert hpm.left i using 2
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs <;> simp [permMat_cell, eq_comm]
      simpa [SA] using hybrid_cell_mem_iff (pmCell n i) (π i) (π₀ i) hr
    have hcol_iff : ∀ j : Fin n, pmCell n (π.symm j) j ∈ Ae ↔ j ∈ TA := fun j => by
      have hc : #{i : Fin n | (if pmCell n i j ∈ Ae then decide (i = π.symm j)
          else decide (i = π₀.symm j)) = true} = 1 := by
        convert hpm.right j using 2
        ext i
        simp only [mem_filter, mem_univ, true_and]
        split_ifs <;> simp [permMat_cell, Equiv.eq_symm_apply]
      exact (hybrid_cell_mem_iff (fun i => pmCell n i j) (π.symm j) (π₀.symm j) hc).trans
        (hTA_mem j).symm
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hAe := (hrow_iff i).mpr hi
      exact ⟨(hcol_iff (π i)).mp (by simpa using hAe), hAe⟩
    · have hnotAe : pmCell n i (π i) ∉ Ae := fun h' => hi ((hrow_iff i).mp h')
      refine ⟨fun hTA => hnotAe (by simpa using (hcol_iff (π i)).mpr hTA),
        Finset.mem_compl.mpr hnotAe⟩
  -- Map `F` injectively into valid block permutations on `Fin a × Fin (n - a)`.
  let eSA : Fin a ≃ SA := (Fintype.equivFinOfCardEq (by simp [a])).symm
  let eTA : Fin a ≃ TA := (Fintype.equivFinOfCardEq (by simp [hTA_card, a])).symm
  let eSC : Fin (n - a) ≃ (SAᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hSC_card)).symm
  let eTC : Fin (n - a) ≃ (TAᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hTC_card)).symm
  let adjA (u v : Fin a) : Bool := decide (pmCell n (eSA u).val (eTA v).val ∈ Ae)
  let adjC (u v : Fin (n - a)) : Bool := decide (pmCell n (eSC u).val (eTC v).val ∈ Be)
  let GoodA := univ.filter fun σ : Equiv.Perm (Fin a) => ∀ u, adjA u (σ u) = true
  let GoodC := univ.filter fun τ : Equiv.Perm (Fin (n - a)) => ∀ u, adjC u (τ u) = true
  have hfib_le_prod : #F ≤ #GoodA * #GoodC := by
    let mapA (π : Equiv.Perm (Fin n)) (hπ : π ∈ F) : Equiv.Perm (Fin a) :=
      { toFun := fun u => eTA.symm ⟨π (eSA u).val, ((hblock π hπ).left _ (eSA u).property).left⟩
        invFun := fun v => eSA.symm ⟨π.symm (eTA v).val, by
          by_contra hnot
          have hnotTA := ((hblock π hπ).right _ hnot).left
          have hmem : π (π.symm (eTA v).val) ∈ TA := by simp
          exact hnotTA hmem⟩
        left_inv := fun u => by
          apply eSA.injective
          apply Subtype.ext
          simp
        right_inv := fun v => by
          apply eTA.injective
          apply Subtype.ext
          simp }
    let mapC (π : Equiv.Perm (Fin n)) (hπ : π ∈ F) : Equiv.Perm (Fin (n - a)) :=
      { toFun := fun u =>
          eTC.symm ⟨π (eSC u).val,
            Finset.mem_compl.mpr
              ((hblock π hπ).right _ (Finset.mem_compl.mp (eSC u).property)).left⟩
        invFun := fun v => eSC.symm ⟨π.symm (eTC v).val, Finset.mem_compl.mpr fun hmem => by
          have hTA := ((hblock π hπ).left _ hmem).left
          have hnotTA := Finset.mem_compl.mp (eTC v).property
          rw [Equiv.apply_symm_apply] at hTA
          exact hnotTA hTA⟩
        left_inv := fun u => by
          apply eSC.injective
          apply Subtype.ext
          simp
        right_inv := fun v => by
          apply eTC.injective
          apply Subtype.ext
          simp }
    have hinj : Function.Injective (fun π : F =>
        ((⟨mapA π.val π.property, Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
            simp only [adjA, mapA, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
            exact ((hblock π.val π.property).left _ (eSA u).property).right⟩⟩ : GoodA),
         (⟨mapC π.val π.property, Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
            simp only [adjC, mapC, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
            exact ((hblock π.val π.property).right _
              (Finset.mem_compl.mp (eSC u).property)).right⟩⟩ : GoodC))) := by
      intro π₁ π₂ heq
      have hA := congrArg (fun p => p.fst.val) heq
      have hC := congrArg (fun p => p.snd.val) heq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ SA
      · have hu := congrArg (fun σ : Equiv.Perm (Fin a) => (eTA (σ (eSA.symm ⟨i, hi⟩))).val) hA
        simpa [mapA] using hu
      · have hu := congrArg (fun τ : Equiv.Perm (Fin (n - a)) =>
            (eTC (τ (eSC.symm ⟨i, Finset.mem_compl.mpr hi⟩))).val) hC
        simpa [mapC] using hu
    calc #F = Fintype.card F := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (GoodA × GoodC) := Fintype.card_le_of_injective _ hinj
      _ = #GoodA * #GoodC := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  have hcntA : ∑ u : Fin a, #{v : Fin a | adjA u v = true} ≤ (n * n + 1) / 2 :=
    (sum_card_block_adj_le eSA eTA Ae).trans (hAe_card ▸ Nat.div_le_div_right (Nat.le_succ _))
  have hcntC : ∑ u : Fin (n - a), #{v : Fin (n - a) | adjC u v = true} ≤ (n * n + 1) / 2 :=
    (sum_card_block_adj_le eSC eTC Be).trans hBe_card.le
  exact (Nat.mul_le_mul_left _ hfib_le_prod).trans
    (nine_pow_le_eight_pow_mul_perm_fiber hn ha_le adjA adjC hcntA hcntC)

/-- Every `NBP` recognizing `isPermMatrix n` must test all `n * n` entries on some source-to-target
walk. -/
private theorem permMat_full_reachVars {n V : ℕ} (P : NBP (Fin (n * n)) Bool V)
    (hcomp : ∀ x, P.Accepts x ↔ isPermMatrix n x = true) :
    (P.reachVars P.sourceNode P.targetNode).card = n * n := by
  classical
  have hacc : P.Accepts (permMat (Equiv.refl (Fin n))) :=
    (hcomp _).mpr (isPermMatrix_permMat _)
  obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp hacc
  have hall : ∀ c : Fin (n * n), c ∈ P.reachVars P.sourceNode P.targetNode := fun c => by
    by_contra hnot
    have hnot_in : c ∉ πw.tests.map Prod.fst := fun hmem =>
      hnot ((NBP.mem_reachVars P).mpr ⟨πw, hmem⟩)
    let y := Function.update (permMat (Equiv.refl (Fin n))) c
      (!(permMat (Equiv.refl (Fin n)) c))
    have hact_y : πw.Active y := NBP.Walk.active_of_eq_on πw (fun d hd => by
      have hne : d ≠ c := fun heq => hnot_in (heq ▸ hd)
      exact (Function.update_of_ne hne _ _).symm) hπw
    have htrue : isPermMatrix n y = true :=
      (hcomp y).mp ((NBP.accepts_iff_exists_active_walk P y).mpr ⟨πw, hact_y⟩)
    have hfalse := isPermMatrix_update_flip_false (Equiv.refl (Fin n)) c
    rw [hfalse] at htrue
    cases htrue
  have huniv : P.reachVars P.sourceNode P.targetNode = univ :=
    Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-! ### Main read-once lower bounds for `isPermMatrix n` -/

/-- **Pure-`ℕ` exponential syntactic read-once `NBP` lower bound for `isPermMatrix n`** (after
Krause, Meinel, and Waack 1991; Jukna 1988): for all `n ≥ 16`, every syntactic read-once `NBP`
recognizing `isPermMatrix n` satisfies `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` and
`2 ^ (n / 72) ≤ P.wireCount`. -/
theorem isPermMatrix_readOne_nbp_lower_bound {n V : ℕ} (hn : 16 ≤ n)
    (P : NBP (Fin (n * n)) Bool V) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ isPermMatrix n x = true) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount ∧ 2 ^ (n / 72) ≤ P.wireCount := by
  classical
  have hreadW := (NBP.isReadK_iff_walks P).mp hread
  have hfull_reach := permMat_full_reachVars P hcomp
  -- Partition permutations by the cut edge `e : NBP.Edge P` where `reachVars` crosses `n^2 / 2`.
  let Fiber (e : NBP.Edge P) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π =>
      (P.reachVars P.sourceNode e.tail).card ≤ n * n / 2 ∧
      n * n / 2 < (P.reachVars P.sourceNode e.head).card ∧
      (∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active (permMat π)) ∧
      e.on (permMat π) = true ∧
      (∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active (permMat π))
  have hcover : ∀ π : Equiv.Perm (Fin n), ∃ e : NBP.Edge P, π ∈ Fiber e := fun π => by
    have hacc : P.Accepts (permMat π) := (hcomp _).mpr (isPermMatrix_permMat π)
    obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp hacc
    have hhi : n * n / 2 < (P.reachVars P.sourceNode P.targetNode).card := by
      rw [hfull_reach]
      have hnn : 2 ≤ n * n := by nlinarith
      omega
    obtain ⟨e, π₁, π₂, h1, he, h2, hlo, hhi'⟩ :=
      exists_cut_edge_of_source_walk P (n * n / 2) πw hπw hhi
    exact ⟨e, Finset.mem_filter.mpr ⟨mem_univ π, hlo, hhi', ⟨π₁, h1⟩, he, ⟨π₂, h2⟩⟩⟩
  -- Bound each edge fiber by building a balanced variable partition `Ae` disjoint from the suffix.
  have hfib_bound : ∀ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) ≤ 8 ^ (n / 12) * n.factorial := by
    intro e
    by_cases hemp : (Fiber e).Nonempty
    · obtain ⟨π₀, hπ₀⟩ := hemp
      rcases Finset.mem_filter.mp hπ₀ with ⟨_, hlo, hhi, ⟨π₁₀, _⟩, _, ⟨π₂₀, _⟩⟩
      let eSet : Finset (Fin (n * n)) := e.label.elim ∅ fun p => {p.fst}
      have heSet_card : #eSet ≤ 1 := by
        dsimp only [eSet]
        cases e.label <;> simp
      have hdisj_head : Disjoint (P.reachVars P.sourceNode e.head)
          (P.reachVars e.head P.targetNode) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
        obtain ⟨w₂, hw₂⟩ := (NBP.mem_reachVars P).mp hc2
        have hcnt := hreadW (w₁.append w₂) c
        rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
        have h1 := List.count_pos_iff.mpr hw₁
        have h2 := List.count_pos_iff.mpr hw₂
        omega
      have heSet_sub : eSet ⊆ P.reachVars P.sourceNode e.head := by
        intro c hc
        dsimp only [eSet] at hc
        cases hlab : e.label with
        | none =>
          rw [hlab] at hc
          simp at hc
        | some p =>
          rw [hlab] at hc
          simp only [Option.elim, Finset.mem_singleton] at hc
          subst hc
          refine (NBP.mem_reachVars P).mpr ⟨π₁₀.append (.cons e rfl rfl (.nil e.head)), ?_⟩
          rw [NBP.Walk.tests_append, List.map_append]
          refine List.mem_append_right _ ?_
          simp [NBP.Walk.tests, hlab]
      have hdisj_tail_eSet : Disjoint (P.reachVars P.sourceNode e.tail) eSet := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
        dsimp only [eSet] at hc2
        cases hlab : e.label with
        | none =>
          rw [hlab] at hc2
          simp at hc2
        | some p =>
          rw [hlab] at hc2
          simp only [Option.elim, Finset.mem_singleton] at hc2
          subst hc2
          have hcnt := hreadW (w₁.append (.cons e rfl rfl π₂₀)) p.fst
          rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
          have h1 := List.count_pos_iff.mpr hw₁
          have h2 : 1 ≤ ((NBP.Walk.cons e rfl rfl π₂₀).tests.map Prod.fst).count p.fst :=
            List.count_pos_iff.mpr (by simp [NBP.Walk.tests, hlab])
          omega
      have htail_sub_head : P.reachVars P.sourceNode e.tail ⊆ P.reachVars P.sourceNode e.head :=
        NBP.reachVars_subset_of_hasWalk_right P ⟨.cons e rfl rfl (.nil e.head)⟩
      have htail_sub_compl : P.reachVars P.sourceNode e.tail ⊆
          (P.reachVars e.head P.targetNode ∪ eSet)ᶜ := by
        intro c hc
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hdisj_head (htail_sub_head hc) h1
        · exact Finset.disjoint_left.mp hdisj_tail_eSet hc h2
      have hcompl_ge : n * n / 2 ≤ #(P.reachVars e.head P.targetNode ∪ eSet)ᶜ := by
        have hdisj_union : Disjoint (P.reachVars e.head P.targetNode) eSet :=
          (Finset.disjoint_of_subset_left heSet_sub hdisj_head).symm
        have hhead_le : #(P.reachVars e.head P.targetNode) ≤
            n * n - #(P.reachVars P.sourceNode e.head) := by
          have hsum := Finset.card_union_of_disjoint hdisj_head
          have hle := Finset.card_le_univ (P.reachVars P.sourceNode e.head ∪
            P.reachVars e.head P.targetNode)
          rw [Fintype.card_fin] at hle
          omega
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_union]
        omega
      obtain ⟨Ae, htail_sub_Ae, hAe_sub_compl, hAe_card⟩ :=
        Finset.exists_subsuperset_card_eq htail_sub_compl hlo hcompl_ge
      have hAe_disj_suf : Disjoint Ae (P.reachVars e.head P.targetNode) :=
        Finset.disjoint_of_subset_left hAe_sub_compl
          (Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left)
      have hAe_disj_eSet : Disjoint Ae eSet :=
        Finset.disjoint_of_subset_left hAe_sub_compl
          (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      -- Gluing `permMat π` on `Ae` with `permMat π₀` on `Aeᶜ` yields an accepted hybrid input.
      have hhybrid : ∀ π ∈ Fiber e,
          isPermMatrix n (fun c => if c ∈ Ae then permMat π c else permMat π₀ c) = true := by
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨_, _, _, ⟨π₁, hπ₁⟩, _, _⟩
        rcases Finset.mem_filter.mp hπ₀ with ⟨_, _, _, _, he₀, ⟨π₂, hπ₂⟩⟩
        let h : Fin (n * n) → Bool := fun c => if c ∈ Ae then permMat π c else permMat π₀ c
        have h1 : π₁.Active h := NBP.Walk.active_of_eq_on π₁ (fun c hc => by
          have hcAe : c ∈ Ae := htail_sub_Ae ((NBP.mem_reachVars P).mpr ⟨π₁, hc⟩)
          simp [h, hcAe]) hπ₁
        have he_on : e.on h = true := by
          change e.wire.on h = true
          cases hlab : e.wire.label with
          | none => simp [NBP.Wire.on, hlab]
          | some p =>
            have hp_notAe : p.fst ∉ Ae := Finset.disjoint_right.mp hAe_disj_eSet (by
              simp [eSet, NBP.Edge.label, hlab])
            have he₀' : e.wire.on (permMat π₀) = true := he₀
            simpa [NBP.Wire.on, hlab, h, hp_notAe] using he₀'
        have h2 : π₂.Active h := NBP.Walk.active_of_eq_on π₂ (fun c hc => by
          have hc_notAe : c ∉ Ae :=
            Finset.disjoint_right.mp hAe_disj_suf ((NBP.mem_reachVars P).mpr ⟨π₂, hc⟩)
          simp [h, hc_notAe]) hπ₂
        have hfull : (π₁.append (.cons e rfl rfl π₂)).Active h :=
          (NBP.Walk.active_append h π₁ (.cons e rfl rfl π₂)).mpr ⟨h1, he_on, h2⟩
        exact (hcomp h).mp ((NBP.accepts_iff_exists_active_walk P h).mpr ⟨_, hfull⟩)
      exact nine_pow_le_eight_pow_mul_hybrid_family hn (Fiber e) Ae π₀ hAe_card hhybrid
    · have h0 : #(Fiber e) = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      rw [h0, mul_zero]
      exact Nat.zero_le _
  -- Sum over all cut edges and convert `(9 / 8) ^ (n / 12)` into `2 ^ (n / 72)`.
  have htotal : n.factorial ≤ ∑ e : NBP.Edge P, #(Fiber e) := by
    have hsub : (univ : Finset (Equiv.Perm (Fin n))) ⊆ univ.biUnion Fiber := by
      intro π _
      obtain ⟨e, he⟩ := hcover π
      exact Finset.mem_biUnion.mpr ⟨e, mem_univ e, he⟩
    calc n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by
          rw [Fintype.card_perm, Fintype.card_fin]
      _ = #(univ : Finset (Equiv.Perm (Fin n))) := (Finset.card_univ).symm
      _ ≤ #(univ.biUnion Fiber) := Finset.card_le_card hsub
      _ ≤ ∑ e : NBP.Edge P, #(Fiber e) := Finset.card_biUnion_le
  have h9mul : 9 ^ (n / 12) * n.factorial ≤ (8 ^ (n / 12) * P.wireCount) * n.factorial := by
    calc 9 ^ (n / 12) * n.factorial
        ≤ 9 ^ (n / 12) * ∑ e : NBP.Edge P, #(Fiber e) := Nat.mul_le_mul_left _ htotal
      _ = ∑ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) := Finset.mul_sum _ _ _
      _ ≤ ∑ _e : NBP.Edge P, (8 ^ (n / 12) * n.factorial) :=
          Finset.sum_le_sum fun e _ => hfib_bound e
      _ = Fintype.card (NBP.Edge P) * (8 ^ (n / 12) * n.factorial) := by simp
      _ = (8 ^ (n / 12) * P.wireCount) * n.factorial := by
          rw [NBP.card_edge]
          ring
  have h9 : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount :=
    Nat.le_of_mul_le_mul_right h9mul (Nat.factorial_pos n)
  have h2 : 2 ^ (n / 72) ≤ P.wireCount := by
    set q := n / 72
    have h6q : 6 * q ≤ n / 12 := by omega
    have hmul : 8 ^ (n / 12) * 2 ^ q ≤ 8 ^ (n / 12) * P.wireCount := by
      calc 8 ^ (n / 12) * 2 ^ q
          = 8 ^ (n / 12 - 6 * q) * (8 ^ (6 * q) * 2 ^ q) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h6q]
        _ = 8 ^ (n / 12 - 6 * q) * ((8 ^ 6 * 2) ^ q) := by
            rw [pow_mul, ← Nat.mul_pow]
        _ ≤ 9 ^ (n / 12 - 6 * q) * ((9 ^ 6) ^ q) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
              (Nat.pow_le_pow_left (by decide : 8 ^ 6 * 2 ≤ 9 ^ 6) q)
        _ = 9 ^ (n / 12) := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h6q]
        _ ≤ 8 ^ (n / 12) * P.wireCount := h9
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  exact ⟨h9, h2⟩

/-- **Semantic read-once deterministic `BP` lower bound for `isPermMatrix n`**: combining
`isSemanticReadK_one_iff_isReadK_one` with `isPermMatrix_readOne_nbp_lower_bound` transfers the
identical exponential bound to every all-input semantic read-once deterministic program (and its
negation, by `isSemanticReadK_compl_iff`). -/
theorem isPermMatrix_semanticReadOne_bp_lower_bound {n : ℕ} (hn : 16 ≤ n) (b : Bool)
    (P : BranchingProgram (Fin (n * n)) Bool) (hsem : P.IsSemanticReadK 1)
    (hcomp : ∀ x, P.eval x = (isPermMatrix n x == b)) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * (3 * P.size + 1) ∧ 2 ^ (n / 72) ≤ 3 * P.size + 1 := by
  let Q : BranchingProgram (Fin (n * n)) Bool := if b then P else P.compl
  have hQ_sem : Q.IsSemanticReadK 1 := by
    dsimp only [Q]
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.isSemanticReadK_compl_iff]
        using hsem
    · simpa only [↓reduceIte] using hsem
  have hQ_read : Q.IsReadK 1 :=
    (BranchingProgram.isSemanticReadK_one_iff_isReadK_one Q).mp hQ_sem
  have hQ_sz : Q.size = P.size := by
    dsimp only [Q]
    cases b <;> rfl
  have hQ_eval : ∀ x, Q.eval x = isPermMatrix n x := fun x => by
    dsimp only [Q]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.eval_compl, hcomp x]
      cases isPermMatrix n x <;> rfl
    · simp only [↓reduceIte, hcomp x]
      cases isPermMatrix n x <;> rfl
  have hcomp_nbp : ∀ x, Q.toNBP.Accepts x ↔ isPermMatrix n x = true := fun x => by
    rw [BranchingProgram.accepts_toNBP_iff, hQ_eval]
  obtain ⟨h9, h2⟩ := isPermMatrix_readOne_nbp_lower_bound hn Q.toNBP hQ_read.toNBP hcomp_nbp
  have hw : Q.toNBP.wireCount ≤ 3 * P.size + 1 := by
    have h := BranchingProgram.wireCount_toNBP_le_card_add_one Q
    simpa only [Fintype.card_bool, hQ_sz] using h
  exact ⟨h9.trans (Nat.mul_le_mul_left _ hw), h2.trans hw⟩

end Cslib.BranchingPrograms
