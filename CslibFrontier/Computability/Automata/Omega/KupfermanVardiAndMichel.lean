/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Automata.NA.Map
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Kupferman–Vardi `2^{O(n log n)}` Büchi Complementation and Michel's `n!` Lower Bound

Zero-`Complex` (`assert_not_exists Complex`) resolution of the tight `2^{Θ(n log n)}`
state-complexity pincer for `NA.Buchi` complementation:

1. **Kupferman–Vardi (2001) Odd-Ranking + Miyano–Hayashi (1984) Complementation:** Ramsey-free
   `NA.Buchi.kvComplement` of exact state count `(4 * |Q| + 4) ^ |Q|` accepting
   `(language A)ᶜ` over any alphabet (including empty `Q` and empty or infinite `α`), yielding
   universe-polymorphic complement closure `ωLanguage.IsRegular.compl_kv` (without
   `[Inhabited Symbol]`) and Büchi–McNaughton lasso extensionality
   `NA.Buchi.language_eq_iff_lasso`.
2. **Michel's (1988) Factorial Lower Bound:** Explicit `(n + 1)`-state NBA `michelNBA n` over
   `Option (Fin n)` whose complement requires `≥ n!` states in every NBA for all `n : ℕ`, its
   `m`-state `Fin m` corollary (`≥ (m - 1)!` for `m ≥ 1`), and the combined
   `n! ≤ sc(¬ michelNBA n) ≤ (4 * n + 8) ^ (n + 1)` state-complexity pincer.
-/

assert_not_exists Complex

public section

open Filter Finset Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Omega

/-! ### Part 1: Kupferman–Vardi (2001) odd-ranking `2^{O(n log n)}` NBA complementation -/

/-- Kupferman–Vardi level ranking assigning active states a rank in `0 .. 2 * |Q|`. -/
abbrev LevelRanking (Q : Type*) [Fintype Q] : Type _ :=
  Q → Option (Fin (2 * Fintype.card Q + 1))

/-- State space `(g, o)` of Kupferman–Vardi complementation: level ranking `g` paired with
Miyano–Hayashi even-rank obligation indicator `o : Q → Bool`. -/
abbrev KVState (Q : Type*) [Fintype Q] : Type _ :=
  LevelRanking Q × (Q → Bool)

/-- Exact `2^{O(n log n)}` state count `|KVState Q| = (4 * |Q| + 4) ^ |Q|` for all finite `Q`. -/
theorem card_kvState (Q : Type*) [Fintype Q] [DecidableEq Q] :
    Fintype.card (KVState Q) = (4 * Fintype.card Q + 4) ^ Fintype.card Q := by
  simp only [KVState, LevelRanking, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool, ← mul_pow]
  congr 1
  omega

end Cslib.Automata.Omega

namespace Cslib.Automata.NA.Buchi

open Cslib.Automata.Omega

/-- Accepting states of `A` receive only even ranks in `g`. -/
@[expose] def IsAcceptEven {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (g : LevelRanking Q) : Prop :=
  ∀ q ∈ A.accept, ∀ r : Fin (2 * Fintype.card Q + 1), g q = some r → Even r.val

/-- Transition monotonicity of level ranking `g'` over `g` under input symbol `a`. -/
@[expose] def CoversRank {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (a : α) (g g' : LevelRanking Q) : Prop :=
  ∀ (q q' : Q) (r : Fin (2 * Fintype.card Q + 1)),
    g q = some r → A.Tr q a q' →
      ∃ r' : Fin (2 * Fintype.card Q + 1), g' q' = some r' ∧ r' ≤ r

/-- Miyano–Hayashi breakpoint update for even-ranked obligations from `(g, o)` to `(g', o')`. -/
@[expose] def NextOblig {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) (a : α) (g' : LevelRanking Q) (o o' : Q → Bool) : Prop :=
  ((∀ q, o q = false) ∧ ∀ q', (o' q' = true ↔ ∃ r', g' q' = some r' ∧ Even r'.val)) ∨
  ((∃ q, o q = true) ∧ ∀ q', (o' q' = true ↔
    (∃ q, o q = true ∧ A.Tr q a q') ∧ ∃ r', g' q' = some r' ∧ Even r'.val))

/-- Kupferman–Vardi (2001) odd-ranking complementation NBA of `A` on `KVState Q`. -/
@[expose] def kvComplement {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) : NA.Buchi (KVState Q) α where
  Tr s a s' := A.IsAcceptEven s'.1 ∧ A.CoversRank a s.1 s'.1 ∧ A.NextOblig a s'.1 s.2 s'.2
  start := {s | A.IsAcceptEven s.1 ∧ (∀ q ∈ A.start, (s.1 q).isSome) ∧ ∀ q, s.2 q = false}
  accept := {s | ∀ q, s.2 q = false}

instance instDecidableIsAcceptEven {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.accept)] (g : LevelRanking Q) : Decidable (A.IsAcceptEven g) :=
  inferInstanceAs (Decidable
    (∀ q, q ∈ A.accept → ∀ r : Fin (2 * Fintype.card Q + 1), g q = some r → Even r.val))

instance instDecidableCoversRank {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [∀ q a q', Decidable (A.Tr q a q')] (a : α) (g g' : LevelRanking Q) :
    Decidable (A.CoversRank a g g') :=
  inferInstanceAs (Decidable (∀ (q q' : Q) (r : Fin (2 * Fintype.card Q + 1)),
    g q = some r → A.Tr q a q' → ∃ r' : Fin (2 * Fintype.card Q + 1), g' q' = some r' ∧ r' ≤ r))

instance instDecidableNextOblig {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [∀ q a q', Decidable (A.Tr q a q')] (a : α) (g' : LevelRanking Q) (o o' : Q → Bool) :
    Decidable (A.NextOblig a g' o o') :=
  inferInstanceAs (Decidable
    (((∀ q, o q = false) ∧ ∀ q', (o' q' = true ↔ ∃ r', g' q' = some r' ∧ Even r'.val)) ∨
    ((∃ q, o q = true) ∧ ∀ q', (o' q' = true ↔
      (∃ q, o q = true ∧ A.Tr q a q') ∧ ∃ r', g' q' = some r' ∧ Even r'.val))))

instance instDecidableMemStartKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)] :
    DecidablePred (· ∈ A.kvComplement.start) := fun s =>
  decidable_of_iff
    (A.IsAcceptEven s.1 ∧ (∀ q, q ∈ A.start → (s.1 q).isSome) ∧ ∀ q, s.2 q = false)
    (by simp only [kvComplement, Set.mem_ofPred_eq])

instance instDecidableMemAcceptKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α) :
    DecidablePred (· ∈ A.kvComplement.accept) := fun s =>
  decidable_of_iff (∀ q, s.2 q = false) (by simp only [kvComplement, Set.mem_ofPred_eq])

instance instDecidableTrKvComplement {Q α : Type*} [Fintype Q] (A : NA.Buchi Q α)
    [DecidablePred (· ∈ A.accept)] [∀ q a q', Decidable (A.Tr q a q')]
    (s : KVState Q) (a : α) (s' : KVState Q) : Decidable (A.kvComplement.Tr s a s') :=
  inferInstanceAs (Decidable
    (A.IsAcceptEven s'.1 ∧ A.CoversRank a s.1 s'.1 ∧ A.NextOblig a s'.1 s.2 s'.2))

end Cslib.Automata.NA.Buchi

namespace Cslib.Automata.Omega

private def kvReach {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) : ℕ → Set Q
  | 0 => A.start
  | k + 1 => {q' | ∃ q ∈ kvReach A w k, A.Tr q (w k) q'}

private theorem exists_prefix_run_of_mem_kvReach {Q α : Type*} (A : NA.Buchi Q α)
    (w : ωSequence α) : ∀ {k : ℕ} {q : Q}, q ∈ kvReach A w k →
      ∃ r : ℕ → Q, r 0 ∈ A.start ∧ r k = q ∧ ∀ t < k, A.Tr (r t) (w t) (r (t + 1))
  | 0, q, hq => ⟨fun _ => q, hq, rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | k + 1, q', hq' => by
    obtain ⟨q, hq, hstep⟩ := hq'
    obtain ⟨r, hr0, hrk, hrstep⟩ := exists_prefix_run_of_mem_kvReach A w hq
    refine ⟨fun t => if t ≤ k then r t else q', ?_, ?_, fun t ht => ?_⟩
    · simp only [Nat.zero_le, ↓reduceIte]
      exact hr0
    · have hnot : ¬ k + 1 ≤ k := by omega
      simp only [hnot, ↓reduceIte]
    · by_cases htk : t < k
      · have h1 : t ≤ k := le_of_lt htk
        have h2 : t + 1 ≤ k := htk
        simp only [h1, h2, ↓reduceIte]
        exact hrstep t htk
      · have hteq : t = k := by omega
        subst hteq
        have hnot : ¬ t + 1 ≤ t := by omega
        simp only [le_rfl, hnot, ↓reduceIte, hrk]
        exact hstep

private def PathIn {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) (V : ℕ → Set Q) :
    Q → ℕ → Q → ℕ → Prop
  | q, k, q', 0 => q ∈ V k ∧ q' = q
  | q, k, q', d + 1 => q ∈ V k ∧ ∃ q₁, A.Tr q (w k) q₁ ∧ PathIn A w V q₁ (k + 1) q' d

private theorem pathIn_mem_left {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α}
    {V : ℕ → Set Q} {q q' : Q} {k d : ℕ} (h : PathIn A w V q k q' d) : q ∈ V k := by
  cases d with
  | zero => exact h.1
  | succ _ => exact h.1

private theorem pathIn_mem_right {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α}
    {V : ℕ → Set Q} : ∀ {q q' : Q} {k d : ℕ}, PathIn A w V q k q' d → q' ∈ V (k + d)
  | _, _, _, 0, ⟨hq, hEq⟩ => hEq ▸ hq
  | _, _, _, _ + 1, ⟨_, _, _, hrest⟩ => by
    have h := pathIn_mem_right hrest
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h

private theorem pathIn_trans {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α}
    {V : ℕ → Set Q} : ∀ {q q₁ q₂ : Q} {k d₁ d₂ : ℕ},
      PathIn A w V q k q₁ d₁ → PathIn A w V q₁ (k + d₁) q₂ d₂ →
      PathIn A w V q k q₂ (d₁ + d₂)
  | _, _, _, _, 0, _, ⟨_, hEq⟩, h₂ => by
    subst hEq
    simpa only [Nat.zero_add, Nat.add_zero] using h₂
  | _, q₁, q₂, k, d₁ + 1, d₂, ⟨hq, q', hstep, hrest⟩, h₂ => by
    have h₂' : PathIn A w V q₁ (k + 1 + d₁) q₂ d₂ := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 d₁] using h₂
    have hconcat := pathIn_trans hrest h₂'
    have hd : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    rw [hd]
    exact ⟨hq, q', hstep, hconcat⟩

private theorem pathIn_to_run {Q α : Type*} {A : NA.Buchi Q α} {w : ωSequence α}
    {V : ℕ → Set Q} : ∀ {q q' : Q} {k d : ℕ}, PathIn A w V q k q' d →
      ∃ r : ℕ → Q, r 0 = q ∧ r d = q' ∧ ∀ t < d, A.Tr (r t) (w (k + t)) (r (t + 1))
  | q, _, _, 0, ⟨_, hEq⟩ => ⟨fun _ => q, rfl, hEq.symm, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | q, _, _, _ + 1, ⟨_, _, hstep, hrest⟩ => by
    obtain ⟨r, hr0, hrd, hrstep⟩ := pathIn_to_run hrest
    refine ⟨fun t => match t with | 0 => q | t + 1 => r t, rfl, hrd, fun t ht => ?_⟩
    cases t with
    | zero => simpa only [Nat.add_zero, hr0] using hstep
    | succ t =>
      have h := hrstep t (Nat.lt_of_succ_lt_succ ht)
      simpa only [Nat.add_assoc, Nat.add_comm 1 t] using h

private def Endangered {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (V : ℕ → Set Q) (q : Q) (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ d ≥ B, ∀ q' : Q, ¬ PathIn A w V q k q' d

private def AcceptFree {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (V : ℕ → Set Q) (q : Q) (k : ℕ) : Prop :=
  ∀ (d : ℕ) (q' : Q), PathIn A w V q k q' d → q' ∉ A.accept

private def kvLayer {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α) : ℕ → ℕ → Set Q
  | 0, k => kvReach A w k
  | m + 1, k =>
    if Even m then
      {q | q ∈ kvLayer A w m k ∧ ¬ Endangered A w (kvLayer A w m) q k}
    else
      {q | q ∈ kvLayer A w m k ∧ ¬ AcceptFree A w (kvLayer A w m) q k}

private theorem kvLayer_succ_subset {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (m k : ℕ) : kvLayer A w (m + 1) k ⊆ kvLayer A w m k := by
  intro q hq
  simp only [kvLayer] at hq
  split_ifs at hq <;> exact hq.1

private theorem kvLayer_antitone {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (k : ℕ) : kvLayer A w m₂ k ⊆ kvLayer A w m₁ k := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this
    exact subset_rfl
  | succ m₂ ih =>
    by_cases h : m₁ ≤ m₂
    · exact subset_trans (kvLayer_succ_subset A w m₂ k) (ih h)
    · have : m₁ = m₂ + 1 := by omega
      subst this
      exact subset_rfl

private theorem kvLayer_backward {Q α : Type*} (A : NA.Buchi Q α) (w : ωSequence α)
    (m : ℕ) : ∀ {k : ℕ} {q q' : Q},
      q ∈ kvReach A w k → A.Tr q (w k) q' →
      q' ∈ kvLayer A w m (k + 1) → q ∈ kvLayer A w m k := by
  induction m with
  | zero => intro _ _ _ hq _ _; exact hq
  | succ m ih =>
    intro k q q' hq hstep hq'
    have hq'm : q' ∈ kvLayer A w m (k + 1) := kvLayer_succ_subset A w m (k + 1) hq'
    have hqm : q ∈ kvLayer A w m k := ih hq hstep hq'm
    simp only [kvLayer] at hq' ⊢
    split_ifs at hq' ⊢ with heven
    · refine ⟨hqm, fun ⟨B, hB⟩ => hq'.2 ⟨B, fun d hd q'' hpath => ?_⟩⟩
      exact hB (d + 1) (by omega) q'' ⟨hqm, q', hstep, hpath⟩
    · refine ⟨hqm, fun hfree => hq'.2 fun d q'' hpath => ?_⟩
      exact hfree (d + 1) q'' ⟨hqm, q', hstep, hpath⟩

private theorem exists_nonEndangered_step {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) (w : ωSequence α) (V : ℕ → Set Q) {q : Q} {k : ℕ}
    (hne : ¬ Endangered A w V q k) :
    ∃ q', A.Tr q (w k) q' ∧ q' ∈ V (k + 1) ∧ ¬ Endangered A w V q' (k + 1) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  by_contra hall
  have hbound : ∀ q' : Q, ∃ B : ℕ,
      (A.Tr q (w k) q' ∧ q' ∈ V (k + 1)) → ∀ d ≥ B, ∀ q'', ¬ PathIn A w V q' (k + 1) q'' d := by
    intro q'
    by_cases h : A.Tr q (w k) q' ∧ q' ∈ V (k + 1)
    · have hend : Endangered A w V q' (k + 1) := by
        by_contra hnot
        exact hall ⟨q', h.1, h.2, hnot⟩
      obtain ⟨B, hB⟩ := hend
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose B hB using hbound
  refine hne ⟨univ.sup B + 1, fun d hd q'' hpath => ?_⟩
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨_, q', hstep, hrest⟩ := hpath
    have hq'V : q' ∈ V (k + 1) := pathIn_mem_left hrest
    have hdB : d ≥ B q' := by
      have hsup : B q' ≤ univ.sup B := Finset.le_sup (mem_univ q')
      omega
    exact hB q' ⟨hstep, hq'V⟩ d hdB q'' hrest

private theorem exists_inf_path_in_odd_layer {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) (w : ωSequence α) (j : ℕ) {q₀ : Q} {k₀ : ℕ}
    (hq₀ : q₀ ∈ kvLayer A w (2 * j + 1) k₀) :
    ∃ π : ℕ → Q, π 0 = q₀ ∧
      (∀ d, π d ∈ kvLayer A w (2 * j + 1) (k₀ + d)) ∧
      (∀ d, A.Tr (π d) (w (k₀ + d)) (π (d + 1))) := by
  classical
  have hodd : ∀ k q, q ∈ kvLayer A w (2 * j + 1) k ↔
      q ∈ kvLayer A w (2 * j) k ∧ ¬ Endangered A w (kvLayer A w (2 * j)) q k := by
    intro k q
    have hev : Even (2 * j) := ⟨j, by omega⟩
    simp only [kvLayer, hev, ↓reduceIte, Set.mem_ofPred_eq]
  have hstep_all : ∀ k (s : {q // q ∈ kvLayer A w (2 * j + 1) k}),
      ∃ q', A.Tr s.val (w k) q' ∧ q' ∈ kvLayer A w (2 * j + 1) (k + 1) := by
    intro k ⟨q, hq⟩
    have ⟨_, hne⟩ := (hodd k q).mp hq
    obtain ⟨q', hst, hq'V, hq'ne⟩ :=
      exists_nonEndangered_step A w (kvLayer A w (2 * j)) hne
    exact ⟨q', hst, (hodd (k + 1) q').mpr ⟨hq'V, hq'ne⟩⟩
  let stepFn : ∀ d, {q // q ∈ kvLayer A w (2 * j + 1) (k₀ + d)} →
      {q // q ∈ kvLayer A w (2 * j + 1) (k₀ + (d + 1))} := fun d s =>
    let h := hstep_all (k₀ + d) s
    ⟨Classical.choose h, by
      have hspec := Classical.choose_spec h
      simpa only [Nat.add_assoc] using hspec.2⟩
  let seq : ∀ d, {q // q ∈ kvLayer A w (2 * j + 1) (k₀ + d)} :=
    Nat.rec ⟨q₀, hq₀⟩ stepFn
  refine ⟨fun d => (seq d).val, rfl, fun d => (seq d).property, fun d => ?_⟩
  have hspec := Classical.choose_spec (hstep_all (k₀ + d) (seq d))
  exact hspec.1

private theorem exists_acceptFree_reachable {Q α : Type*} [Finite Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A)
    (j : ℕ) {q₀ : Q} {k₀ : ℕ} (hq₀ : q₀ ∈ kvLayer A w (2 * j + 1) k₀) :
    ∃ (d : ℕ) (qStar : Q), PathIn A w (kvLayer A w (2 * j + 1)) q₀ k₀ qStar d ∧
      AcceptFree A w (kvLayer A w (2 * j + 1)) qStar (k₀ + d) := by
  classical
  by_contra hno
  push Not at hno
  let V := kvLayer A w (2 * j + 1)
  have hodd : ∀ k q, q ∈ V k ↔
      q ∈ kvLayer A w (2 * j) k ∧ ¬ Endangered A w (kvLayer A w (2 * j)) q k := by
    intro k q
    have hev : Even (2 * j) := ⟨j, by omega⟩
    simp only [V, kvLayer, hev, ↓reduceIte, Set.mem_ofPred_eq]
  have hnextAcc : ∀ (d : ℕ) (q : Q), PathIn A w V q₀ k₀ q d →
      ∃ (len : ℕ) (q' : Q), 1 ≤ len ∧ q' ∈ A.accept ∧
        PathIn A w V q (k₀ + d) q' len := by
    intro d q hpath
    have hqV : q ∈ V (k₀ + d) := pathIn_mem_right hpath
    have ⟨_, hne⟩ := (hodd (k₀ + d) q).mp hqV
    obtain ⟨q₁, hstep1, hq₁G, hq₁ne⟩ :=
      exists_nonEndangered_step A w (kvLayer A w (2 * j)) hne
    have hq₁V : q₁ ∈ V (k₀ + d + 1) := (hodd (k₀ + d + 1) q₁).mpr ⟨hq₁G, hq₁ne⟩
    have hpath1 : PathIn A w V q₀ k₀ q₁ (d + 1) :=
      pathIn_trans hpath ⟨hqV, q₁, hstep1, ⟨hq₁V, rfl⟩⟩
    have hnotfree : ¬ AcceptFree A w V q₁ (k₀ + (d + 1)) := hno (d + 1) q₁ hpath1
    simp only [AcceptFree, not_forall, not_not] at hnotfree
    obtain ⟨d', q', hpath', hacc'⟩ := hnotfree
    have hpath'_shift : PathIn A w V q₁ (k₀ + d + 1) q' d' := by
      simpa only [Nat.add_assoc] using hpath'
    exact ⟨d' + 1, q', Nat.succ_pos d', hacc', ⟨hqV, q₁, hstep1, hpath'_shift⟩⟩
  let Seg := Σ' (d : ℕ) (q : Q), PathIn A w V q₀ k₀ q d
  let stepSeg : Seg → Seg := fun ⟨d, q, hpath⟩ =>
    let h := hnextAcc d q hpath
    let len := Classical.choose h
    let h1 := Classical.choose_spec h
    let q' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    ⟨d + len, q', pathIn_trans hpath h2.2.2⟩
  let segs : ℕ → Seg := Nat.rec ⟨0, q₀, ⟨hq₀, rfl⟩⟩ (fun _ s => stepSeg s)
  let t : ℕ → ℕ := fun m => k₀ + (segs m).1
  let s : ℕ → Q := fun m => (segs m).2.1
  have hseg_spec : ∀ m, 1 ≤ (segs (m + 1)).1 - (segs m).1 ∧
      t m < t (m + 1) ∧ s (m + 1) ∈ A.accept ∧
      PathIn A w V (s m) (t m) (s (m + 1)) (t (m + 1) - t m) := by
    intro m
    let h := hnextAcc (segs m).1 (segs m).2.1 (segs m).2.2
    let len := Classical.choose h
    let h1 := Classical.choose_spec h
    let q' := Classical.choose h1
    let h2 := Classical.choose_spec h1
    have hd_succ : (segs (m + 1)).1 = (segs m).1 + len := rfl
    have hs_succ : s (m + 1) = q' := rfl
    have hdiff : t (m + 1) - t m = len := by
      simp only [t, hd_succ]
      omega
    refine ⟨by omega, by simp only [t, hd_succ]; have := h2.1; omega, hs_succ ▸ h2.2.1, ?_⟩
    rw [hdiff, hs_succ]
    exact h2.2.2
  have hstrict : ∀ m, t m < t (m + 1) := fun m => (hseg_spec m).2.1
  have hge_t : ∀ m, t 0 + m ≤ t m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih => have := hstrict m; omega
  have hblk_ex : ∀ k, t 0 ≤ k → ∃ m, t m ≤ k ∧ k < t (m + 1) := by
    intro k hk
    have hbd : ∃ m, k < t (m + 1) := ⟨k - t 0, by have := hge_t (k - t 0 + 1); omega⟩
    have hm : k < t (Nat.find hbd + 1) := Nat.find_spec hbd
    cases hm_eq : Nat.find hbd with
    | zero => rw [hm_eq] at hm; exact ⟨0, hk, hm⟩
    | succ m =>
      rw [hm_eq] at hm
      have hnot := Nat.find_min hbd (by rw [hm_eq]; exact Nat.lt_succ_self m)
      exact ⟨m + 1, not_lt.mp hnot, hm⟩
  have hblk_uniq : ∀ {m₁ m₂ k}, (t m₁ ≤ k ∧ k < t (m₁ + 1)) →
      (t m₂ ≤ k ∧ k < t (m₂ + 1)) → m₁ = m₂ := by
    have hmono : ∀ a b, a ≤ b → t a ≤ t b := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        by_cases h : a ≤ b
        · exact le_trans (ih h) (le_of_lt (hstrict b))
        · have ha : a = b + 1 := by omega
          rw [ha]
    intro m₁ m₂ k h₁ h₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (m₁ + 1) m₂ hlt; omega
    · have := hmono (m₂ + 1) m₁ hgt; omega
  have hq₀_reach : q₀ ∈ kvReach A w k₀ := kvLayer_antitone A w (Nat.zero_le _) k₀ hq₀
  obtain ⟨rPre, hrPre0, hrPrek, hrPreStep⟩ := exists_prefix_run_of_mem_kvReach A w hq₀_reach
  have hsegRuns : ∀ m, ∃ rM : ℕ → Q, rM 0 = s m ∧ rM (t (m + 1) - t m) = s (m + 1) ∧
      ∀ i < t (m + 1) - t m, A.Tr (rM i) (w (t m + i)) (rM (i + 1)) :=
    fun m => pathIn_to_run (hseg_spec m).2.2.2
  choose rM hrM0 hrMlen hrMstep using hsegRuns
  let r : ωSequence Q := ⟨fun k =>
    if hk : k < t 0 then rPre k
    else
      let m := Classical.choose (hblk_ex k (not_lt.mp hk))
      rM m (k - t m)⟩
  have hr_blk : ∀ m k, t m ≤ k → k < t (m + 1) → r k = rM m (k - t m) := by
    intro m k hmk hk1
    have hge0 : t 0 ≤ k := le_trans (by have := hge_t m; omega) hmk
    have hnot : ¬ k < t 0 := not_lt.mpr hge0
    have hspec := Classical.choose_spec (hblk_ex k hge0)
    have hmeq : Classical.choose (hblk_ex k hge0) = m := hblk_uniq hspec ⟨hmk, hk1⟩
    simp only [r, ωSequence.get_fun, hnot, ↓reduceDIte, hmeq]
  have ht0 : t 0 = k₀ := Nat.add_zero k₀
  have hs0 : s 0 = q₀ := rfl
  refine hw ⟨r, ⟨?_, fun k => ?_⟩, frequently_atTop.mpr fun N => ?_⟩
  · by_cases h0 : 0 < t 0
    · simp only [r, ωSequence.get_fun, h0, ↓reduceDIte]
      exact hrPre0
    · have ht0_zero : t 0 = 0 := by omega
      rw [hr_blk 0 0 (by omega) (by have := hstrict 0; omega), ht0_zero, Nat.sub_zero, hrM0, hs0]
      have hk0_zero : k₀ = 0 := by omega
      rw [← hrPrek, hk0_zero]
      exact hrPre0
  · by_cases hk : k < t 0
    · by_cases hk1 : k + 1 < t 0
      · simp only [r, ωSequence.get_fun, hk, hk1, ↓reduceDIte]
        exact hrPreStep k (ht0 ▸ hk)
      · have hk1_eq : k + 1 = t 0 := by omega
        rw [hr_blk 0 (k + 1) (by omega) (by have := hstrict 0; omega), hk1_eq, Nat.sub_self, hrM0,
          hs0]
        simp only [r, ωSequence.get_fun, hk, ↓reduceDIte]
        have heq : rPre (k + 1) = q₀ := by rw [hk1_eq, ht0, hrPrek]
        exact heq ▸ hrPreStep k (ht0 ▸ hk)
    · obtain ⟨m, hmk, hk1⟩ := hblk_ex k (not_lt.mp hk)
      rw [hr_blk m k hmk hk1]
      have hdiff : k - t m < t (m + 1) - t m := by omega
      have hst := hrMstep m (k - t m) hdiff
      have hidx : t m + (k - t m) = k := by omega
      rw [hidx] at hst
      by_cases hnext : k + 1 < t (m + 1)
      · rw [hr_blk m (k + 1) (by omega) hnext]
        have hsub : k + 1 - t m = (k - t m) + 1 := by omega
        rw [hsub]
        exact hst
      · have hk1_eq : k + 1 = t (m + 1) := by omega
        rw [hr_blk (m + 1) (k + 1) (by omega) (by have := hstrict (m + 1); omega), hk1_eq,
          Nat.sub_self, hrM0]
        have hsub : (k - t m) + 1 = t (m + 1) - t m := by omega
        rw [hsub, hrMlen] at hst
        exact hst
  · refine ⟨t (N + 1), by have := hge_t (N + 1); omega, ?_⟩
    rw [hr_blk (N + 1) (t (N + 1)) le_rfl (hstrict (N + 1)), Nat.sub_self, hrM0]
    exact (hseg_spec N).2.2.1

open Classical in
private theorem kvLayer_width_drop {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A) :
    ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (univ.filter (fun q => q ∈ kvLayer A w (2 * j) k)).card ≤ Fintype.card Q - j := by
  intro j
  induction j with
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    have hle := Finset.card_filter_le (univ : Finset Q) (fun q => q ∈ kvLayer A w (2 * 0) k)
    simp only [Finset.card_univ, Nat.sub_zero] at hle ⊢
    exact hle
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hempty : ∀ k ≥ N, ∀ q : Q, q ∉ kvLayer A w (2 * j + 1) k
    · refine ⟨N, fun k hk => ?_⟩
      have hsub : univ.filter (fun q => q ∈ kvLayer A w (2 * (j + 1)) k) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hq
        exact hempty k hk q (kvLayer_succ_subset A w (2 * j + 1) k hq)
      rw [hsub, Finset.card_empty]
      exact Nat.zero_le _
    · push Not at hempty
      obtain ⟨k₀, hk₀, q₀, hq₀⟩ := hempty
      obtain ⟨d₀, qStar, hpathStar, hfreeStar⟩ := exists_acceptFree_reachable A hw j hq₀
      have hqStarMem : qStar ∈ kvLayer A w (2 * j + 1) (k₀ + d₀) := pathIn_mem_right hpathStar
      obtain ⟨π, hπ0, hπmem, hπstep⟩ := exists_inf_path_in_odd_layer A w j hqStarMem
      have hπpath : ∀ d, PathIn A w (kvLayer A w (2 * j + 1)) qStar (k₀ + d₀) (π d) d := by
        intro d
        induction d with
        | zero => exact ⟨hqStarMem, hπ0⟩
        | succ d ihd =>
          have h1 : PathIn A w (kvLayer A w (2 * j + 1)) (π d) (k₀ + d₀ + d) (π (d + 1)) 1 :=
            ⟨hπmem d, π (d + 1), hπstep d, ⟨by simpa only [Nat.add_assoc] using hπmem (d + 1), rfl⟩⟩
          exact pathIn_trans ihd h1
      refine ⟨k₀ + d₀, fun k hk => ?_⟩
      let d := k - (k₀ + d₀)
      have hk_eq : k₀ + d₀ + d = k := by omega
      have hπk_odd : π d ∈ kvLayer A w (2 * j + 1) k := hk_eq ▸ hπmem d
      have hπk_even : π d ∈ kvLayer A w (2 * j) k := kvLayer_succ_subset A w (2 * j) k hπk_odd
      have hπk_free : AcceptFree A w (kvLayer A w (2 * j + 1)) (π d) k := by
        intro d' q' hpath'
        have hpath_shift : PathIn A w (kvLayer A w (2 * j + 1)) (π d) (k₀ + d₀ + d) q' d' :=
          hk_eq.symm ▸ hpath'
        exact hfreeStar (d + d') q' (pathIn_trans (hπpath d) hpath_shift)
      have hπk_not_next : π d ∉ kvLayer A w (2 * (j + 1)) k := by
        have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [h2]
        have hnot_even : ¬ Even (2 * j + 1) := by rintro ⟨m, hm⟩; omega
        simp only [kvLayer, hnot_even, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not]
        intro _
        exact hπk_free
      have hssub : univ.filter (fun q => q ∈ kvLayer A w (2 * (j + 1)) k) ⊂
          univ.filter (fun q => q ∈ kvLayer A w (2 * j) k) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨π d, Finset.mem_filter.mpr ⟨mem_univ _, hπk_even⟩,
            fun h => hπk_not_next (Finset.mem_filter.mp h).2⟩
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨mem_univ _, kvLayer_antitone A w (by omega) k hq.2⟩
      have hlt := Finset.card_lt_card hssub
      have hle := hN k (by omega)
      omega

private theorem kvLayer_top_empty {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) {w : ωSequence α} (hw : w ∉ language A) (k : ℕ) (q : Q) :
    q ∉ kvLayer A w (2 * Fintype.card Q + 1) k := by
  classical
  obtain ⟨N, hN⟩ := kvLayer_width_drop A hw (Fintype.card Q)
  have hzero : ∀ k' ≥ N, ∀ q' : Q, q' ∉ kvLayer A w (2 * Fintype.card Q) k' := by
    intro k' hk' q' hq'
    have hcard := hN k' hk'
    rw [Nat.sub_self] at hcard
    have hpos : 0 < (univ.filter (fun x => x ∈ kvLayer A w (2 * Fintype.card Q) k')).card :=
      Finset.card_pos.mpr ⟨q', Finset.mem_filter.mpr ⟨mem_univ _, hq'⟩⟩
    omega
  have hev : Even (2 * Fintype.card Q) := ⟨Fintype.card Q, by omega⟩
  simp only [kvLayer, hev, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not]
  intro _
  refine ⟨N, fun d hd q' hpath => ?_⟩
  exact hzero (k + d) (by omega) q' (pathIn_mem_right hpath)

end Cslib.Automata.Omega

namespace Cslib.Automata.NA.Buchi

open Cslib.Automata.Omega

/-- Kupferman–Vardi NBA complementation theorem (2001): `A.kvComplement` accepts `(language A)ᶜ`
over any alphabet `α` (including empty `Q` and empty or infinite `α`). -/
@[simp] theorem kvComplement_language_eq {Q α : Type*} [Fintype Q]
    (A : NA.Buchi Q α) : language A.kvComplement = (language A)ᶜ := by
  classical
  refine ωLanguage.mem_ext fun w => ⟨?_, ?_⟩
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩ ⟨r, ⟨hr0, hrstep⟩, hrinf⟩
    simp only [kvComplement, Set.mem_ofPred_eq, frequently_atTop] at h0 hinf
    let g : ℕ → LevelRanking Q := fun k => (R k).1
    let o : ℕ → Q → Bool := fun k => (R k).2
    have hsome : ∀ k, ∃ ρ : Fin (2 * Fintype.card Q + 1), g k (r k) = some ρ := by
      intro k
      induction k with
      | zero => exact Option.isSome_iff_exists.mp (h0.2.1 (r 0) hr0)
      | succ k ih =>
        obtain ⟨ρ, hρ⟩ := ih
        obtain ⟨ρ', hρ', _⟩ := (hstep k).2.1 (r k) (r (k + 1)) ρ hρ (hrstep k)
        exact ⟨ρ', hρ'⟩
    choose ρ hρ using hsome
    have hanti : ∀ k, (ρ (k + 1)).val ≤ (ρ k).val := fun k => by
      obtain ⟨ρ', hρ', hle⟩ := (hstep k).2.1 (r k) (r (k + 1)) (ρ k) (hρ k) (hrstep k)
      exact Option.some.inj ((hρ (k + 1)).symm.trans hρ') ▸ hle
    obtain ⟨k₀, hk₀⟩ := WellFoundedLT.antitone_chain_condition
      (antitone_nat_of_succ_le (f := fun k => (ρ k).val) hanti)
    obtain ⟨k₁, hk₁, hacc₁⟩ := frequently_atTop.mp hrinf k₀
    have heven_k₁ : Even (ρ k₁).val :=
      (match k₁ with | 0 => h0.1 | k + 1 => (hstep k).1 : A.IsAcceptEven (g k₁))
        (r k₁) hacc₁ (ρ k₁) (hρ k₁)
    have heven_ge : ∀ k ≥ k₀, Even (ρ k).val := fun k hk =>
      (hk₀ k hk) ▸ (hk₀ k₁ hk₁).symm ▸ heven_k₁
    obtain ⟨t₁, ht₁, ht₁_empty⟩ := hinf k₀
    obtain ⟨t₂, ht₂, ht₂_empty⟩ := hinf (t₁ + 1)
    have hoblig : ∀ d : ℕ, o (t₁ + 1 + d) (r (t₁ + 1 + d)) = true := by
      intro d
      induction d with
      | zero =>
        rcases (hstep t₁).2.2 with ⟨_, hiff⟩ | ⟨⟨q, hq⟩, _⟩
        · exact (hiff (r (t₁ + 1))).mpr ⟨ρ (t₁ + 1), hρ (t₁ + 1), heven_ge (t₁ + 1) (by omega)⟩
        · exact (Bool.false_ne_true ((ht₁_empty q).symm.trans hq)).elim
      | succ d ih =>
        rcases (hstep (t₁ + 1 + d)).2.2 with ⟨hall, _⟩ | ⟨_, hiff⟩
        · exact (Bool.false_ne_true ((hall (r (t₁ + 1 + d))).symm.trans ih)).elim
        · rw [← Nat.add_assoc]
          exact (hiff (r (t₁ + 1 + d + 1))).mpr
            ⟨⟨r (t₁ + 1 + d), ih, hrstep (t₁ + 1 + d)⟩,
              ρ (t₁ + 1 + d + 1), hρ (t₁ + 1 + d + 1), heven_ge (t₁ + 1 + d + 1) (by omega)⟩
    have htrue : o t₂ (r t₂) = true := by
      simpa only [show t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ by omega] using hoblig (t₂ - (t₁ + 1))
    exact Bool.false_ne_true ((ht₂_empty (r t₂)).symm.trans htrue)
  · intro hw
    have hex_rank : ∀ k q, q ∈ kvReach A w k →
        ∃ m : ℕ, m < 2 * Fintype.card Q + 1 ∧
          q ∈ kvLayer A w m k ∧ q ∉ kvLayer A w (m + 1) k := fun k q hq => by
      have hex : ∃ m : ℕ, q ∉ kvLayer A w (m + 1) k :=
        ⟨2 * Fintype.card Q, kvLayer_top_empty A hw k q⟩
      have hm_lt : Nat.find hex < 2 * Fintype.card Q + 1 :=
        Nat.lt_succ_of_le (Nat.find_min' hex (kvLayer_top_empty A hw k q))
      have hm_mem : q ∈ kvLayer A w (Nat.find hex) k := by
        cases hm_eq : Nat.find hex with
        | zero => exact hq
        | succ m' => exact not_not.mp (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self m'))
      exact ⟨Nat.find hex, hm_lt, hm_mem, Nat.find_spec hex⟩
    let g : ℕ → LevelRanking Q := fun k q =>
      if hq : q ∈ kvReach A w k then
        some ⟨Classical.choose (hex_rank k q hq), (Classical.choose_spec (hex_rank k q hq)).1⟩
      else none
    have hg_some : ∀ k q (r : Fin (2 * Fintype.card Q + 1)), g k q = some r →
        q ∈ kvReach A w k ∧ q ∈ kvLayer A w r.val k ∧ q ∉ kvLayer A w (r.val + 1) k := by
      intro k q r hr
      by_cases hq : q ∈ kvReach A w k
      · simp only [g, hq, ↓reduceDIte] at hr
        have hspec := Classical.choose_spec (hex_rank k q hq)
        exact (Option.some.inj hr) ▸ ⟨hq, hspec.2.1, hspec.2.2⟩
      · simp only [g, hq, ↓reduceDIte] at hr
        cases hr
    have hg_even : ∀ k, A.IsAcceptEven (g k) := fun k q hqacc r hr => by
      obtain ⟨_, hmem, hnot⟩ := hg_some k q r hr
      by_contra hodd
      simp only [kvLayer, hodd, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not] at hnot
      exact hnot hmem 0 q ⟨hmem, rfl⟩ hqacc
    have hg_covers : ∀ k, A.CoversRank (w k) (g k) (g (k + 1)) := fun k q q' r hr hstep => by
      obtain ⟨hqR, _, hnot⟩ := hg_some k q r hr
      have hq'R : q' ∈ kvReach A w (k + 1) := ⟨q, hqR, hstep⟩
      have hspec := Classical.choose_spec (hex_rank (k + 1) q' hq'R)
      let r' : Fin (2 * Fintype.card Q + 1) :=
        ⟨Classical.choose (hex_rank (k + 1) q' hq'R), hspec.1⟩
      refine ⟨r', by simp only [g, hq'R, ↓reduceDIte, r'], ?_⟩
      by_contra hgt
      have hle : r.val + 1 ≤ r'.val := Nat.succ_le_of_lt (not_le.mp hgt)
      exact hnot (kvLayer_backward A w (r.val + 1) hqR hstep
        (kvLayer_antitone A w hle (k + 1) hspec.2.1))
    let nextO : ℕ → (Q → Bool) → (Q → Bool) := fun k o q' =>
      @ite Bool (∀ q, o q = false) (Classical.propDecidable _)
        (decide (∃ r', g (k + 1) q' = some r' ∧ Even r'.val))
        (decide ((∃ q, o q = true ∧ A.Tr q (w k) q') ∧
          ∃ r', g (k + 1) q' = some r' ∧ Even r'.val))
    let o : ℕ → Q → Bool := Nat.rec (fun _ => false) nextO
    have ho_step : ∀ k, A.NextOblig (w k) (g (k + 1)) (o k) (o (k + 1)) := fun k => by
      rcases Classical.em (∀ q, o k q = false) with hall | hall
      · exact Or.inl ⟨hall, fun q' => by
          change nextO k (o k) q' = true ↔ _
          simp only [nextO, ite_eq_left hall, decide_eq_true_eq]⟩
      · obtain ⟨q, hq⟩ := not_forall.mp hall
        exact Or.inr ⟨⟨q, Bool.eq_true_of_not_eq_false hq⟩, fun q' => by
          change nextO k (o k) q' = true ↔ _
          simp only [nextO, ite_eq_right hall, decide_eq_true_eq]⟩
    refine ⟨⟨fun k => (g k, o k)⟩, ⟨⟨hg_even 0, fun q hq => ?_, fun _ => rfl⟩,
      fun k => ⟨hg_even (k + 1), hg_covers k, ho_step k⟩⟩, frequently_atTop.mpr fun N => ?_⟩
    · simp only [ωSequence.get_fun, g, kvReach, hq, ↓reduceDIte, Option.isSome_some]
    · by_contra hno
      simp only [kvComplement, ωSequence.get_fun, Set.mem_ofPred_eq, not_exists, not_and,
        not_forall] at hno
      let P : ℕ → Set Q := fun d => {q | o (N + d) q = true}
      have hPne : ∀ d, (P d).Nonempty := fun d => by
        obtain ⟨q, hq⟩ := hno (N + d) (by omega)
        exact ⟨q, Bool.eq_true_of_not_eq_false hq⟩
      have hPpred : ∀ d q', q' ∈ P (d + 1) → ∃ q ∈ P d, A.Tr q (w.drop N d) q' := fun d q' hq' => by
        rw [ωSequence.get_drop]
        have hq'1 : o (N + d + 1) q' = true := by
          simpa only [P, Set.mem_ofPred_eq, Nat.add_assoc] using hq'
        rcases ho_step (N + d) with ⟨hall, _⟩ | ⟨_, hiff⟩
        · obtain ⟨q, hq⟩ := hPne d
          exact (Bool.false_ne_true ((hall q).symm.trans hq)).elim
        · exact ((hiff q').mp hq'1).1
      obtain ⟨ρ, hρP, hρstep⟩ :=
        A.toLTS.exists_omegaExecution_in_pred_closed (w.drop N) P hPne hPpred
      have hρrank : ∀ d, ∃ r : Fin (2 * Fintype.card Q + 1),
          g (N + 1 + d) (ρ (d + 1)) = some r ∧ Even r.val := fun d => by
        have hq' : o (N + d + 1) (ρ (d + 1)) = true := by
          simpa only [P, Set.mem_ofPred_eq, Nat.add_assoc] using hρP (d + 1)
        have ⟨r, hr, hev⟩ : ∃ r, g (N + d + 1) (ρ (d + 1)) = some r ∧ Even r.val := by
          rcases ho_step (N + d) with ⟨_, hiff⟩ | ⟨_, hiff⟩
          · exact (hiff (ρ (d + 1))).mp hq'
          · exact ((hiff (ρ (d + 1))).mp hq').2
        exact ⟨r, by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hr, hev⟩
      choose rSeq hrSeq hrEven using hρrank
      have hrAnti : ∀ d, (rSeq (d + 1)).val ≤ (rSeq d).val := fun d => by
        have hstep_d : A.Tr (ρ (d + 1)) (w (N + 1 + d)) (ρ (d + 2)) := by
          simpa only [ωSequence.get_drop, Nat.add_assoc, Nat.add_comm 1 d] using hρstep (d + 1)
        obtain ⟨r', hr', hle⟩ := hg_covers (N + 1 + d) (ρ (d + 1)) (ρ (d + 2)) (rSeq d)
          (hrSeq d) hstep_d
        have hr'eq : g (N + 1 + (d + 1)) (ρ (d + 2)) = some r' := by
          simpa only [Nat.add_assoc] using hr'
        exact Option.some.inj ((hrSeq (d + 1)).symm.trans hr'eq) ▸ hle
      obtain ⟨d₀, hd₀⟩ := WellFoundedLT.antitone_chain_condition
        (antitone_nat_of_succ_le (f := fun d => (rSeq d).val) hrAnti)
      let m := (rSeq d₀).val
      obtain ⟨_, hmem0, hnot0⟩ := hg_some (N + 1 + d₀) (ρ (d₀ + 1)) (rSeq d₀) (hrSeq d₀)
      simp only [kvLayer, hrEven d₀, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_not] at hnot0
      obtain ⟨B, hB⟩ := hnot0 hmem0
      have hmem_at : ∀ t, ρ (d₀ + 1 + t) ∈ kvLayer A w m (N + 1 + d₀ + t) := fun t => by
        have h := (hg_some _ _ _ (hrSeq (d₀ + t))).2.1
        rw [← hd₀ (d₀ + t) (by omega)] at h
        simpa only [Nat.add_assoc, Nat.add_comm 1 t] using h
      have hpath_all : ∀ len : ℕ,
          PathIn A w (kvLayer A w m) (ρ (d₀ + 1)) (N + 1 + d₀) (ρ (d₀ + 1 + len)) len := by
        intro len
        induction len with
        | zero => exact ⟨hmem0, rfl⟩
        | succ len ih =>
          have hstep_len :
              A.Tr (ρ (d₀ + 1 + len)) (w (N + 1 + d₀ + len)) (ρ (d₀ + 1 + (len + 1))) := by
            have h := hρstep (d₀ + 1 + len)
            rwa [ωSequence.get_drop, show d₀ + 1 + len + 1 = d₀ + 1 + (len + 1) by omega,
              show N + (d₀ + 1 + len) = N + 1 + d₀ + len by omega] at h
          exact pathIn_trans ih ⟨hmem_at len, ρ (d₀ + 1 + (len + 1)), hstep_len,
            ⟨by simpa only [Nat.add_assoc] using hmem_at (len + 1), rfl⟩⟩
      exact hB B le_rfl (ρ (d₀ + 1 + B)) (hpath_all B)

end Cslib.Automata.NA.Buchi

namespace Cslib.ωLanguage

/-- Complement closure of ω-regular languages over an arbitrary (possibly empty,
universe-polymorphic) alphabet via Kupferman–Vardi complementation, generalizing upstream
`ωLanguage.IsRegular.compl` (which assumes `Symbol : Type` and `[Inhabited Symbol]`). -/
theorem IsRegular.compl_kv {Symbol : Type*} {p : ωLanguage Symbol} (h : p.IsRegular) :
    pᶜ.IsRegular := by
  classical
  obtain ⟨Q, _, A, rfl⟩ := h
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Automata.Omega.KVState Q, inferInstance, A.kvComplement, A.kvComplement_language_eq⟩

end Cslib.ωLanguage

namespace Cslib.Automata.NA.Buchi

private theorem language_le_of_lasso {P₁ P₂ α : Type*} [Finite P₁] [Finite P₂]
    (B₁ : NA.Buchi P₁ α) (B₂ : NA.Buchi P₂ α)
    (hL : ∀ (u v : List α) (hv : v ≠ []),
      u ++ω ωSequence.cycle v hv ∈ language B₁ → u ++ω ωSequence.cycle v hv ∈ language B₂) :
    language B₁ ≤ language B₂ := by
  classical
  have hreg₁ : (language B₁).IsRegular :=
    ωLanguage.isRegular_iff.mpr ⟨P₁, inferInstance, B₁, rfl⟩
  have hreg₂ : (language B₂)ᶜ.IsRegular :=
    (ωLanguage.isRegular_iff.mpr ⟨P₂, inferInstance, B₂, rfl⟩).compl_kv
  obtain ⟨S, _, C, hC⟩ := hreg₁.inf hreg₂
  have : Fintype S := Fintype.ofFinite S
  intro w hw₁
  by_contra hw₂
  have hne : (language C).toSet.Nonempty := by
    refine ⟨w, ?_⟩
    rw [hC]
    exact ⟨hw₁, hw₂⟩
  obtain ⟨u, v, hv, _, _, hmem⟩ := (nonempty_iff_bounded_lasso C).mp hne
  rw [hC, ωLanguage.mem_inf, ωLanguage.mem_compl] at hmem
  exact hmem.2 (hL u v hv hmem.1)

/-- Lasso extensionality: two finite NBAs have equal ω-languages iff they agree on every
ultimately periodic lasso word `u ++ω v^ω`. -/
theorem language_eq_iff_lasso {Q₁ Q₂ α : Type*} [Finite Q₁] [Finite Q₂]
    (A₁ : NA.Buchi Q₁ α) (A₂ : NA.Buchi Q₂ α) :
    language A₁ = language A₂ ↔
      ∀ (u v : List α) (hv : v ≠ []),
        u ++ω ωSequence.cycle v hv ∈ language A₁ ↔
          u ++ω ωSequence.cycle v hv ∈ language A₂ := by
  constructor
  · intro heq u v hv
    rw [heq]
  · intro hlasso
    exact le_antisymm
      (language_le_of_lasso A₁ A₂ fun u v hv => (hlasso u v hv).mp)
      (language_le_of_lasso A₂ A₁ fun u v hv => (hlasso u v hv).mpr)

end Cslib.Automata.NA.Buchi

namespace Cslib.Automata.Omega

/-! ### Part 2: Michel's (1988) factorial state lower bound for Büchi complementation -/

/-- Michel's `(n + 1)`-state NBA over `Option (Fin n)` (`none` = separator `#` and sole accept
state; `some i` waits to witness a consecutive transition `some i → some j` inside `Fin n`). -/
@[expose] def michelNBA (n : ℕ) : NA.Buchi (Option (Fin n)) (Option (Fin n)) where
  Tr q a q' := match q with
    | none => ∃ j : Fin n, a = some j ∧ q' = some j
    | some i => q' = some i ∨ (a = some i ∧ q' = none)
  start := Set.univ
  accept := {q | q = none}

/-- Periodic fooling word `([some (π 0), …, some (π (n - 1)), none])^ω` for
`π : Equiv.Perm (Fin n)`. -/
@[expose] def michelPermWord {n : ℕ} (π : Equiv.Perm (Fin n)) : ωSequence (Option (Fin n)) :=
  ωSequence.cycle ((List.ofFn fun k : Fin n => some (π k)) ++ [none])
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil none []))

private theorem michelPermWord_apply_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k % (n + 1) < n) : michelPermWord π k = some (π ⟨k % (n + 1), hk⟩) := by
  have hlen : ((List.ofFn fun j : Fin n => some (π j)) ++ [none]).length = n + 1 := by
    simp only [List.length_append, List.length_ofFn, List.length_singleton]
  have hleft : k % ((List.ofFn fun j : Fin n => some (π j)) ++ [none]).length <
      (List.ofFn fun j : Fin n => some (π j)).length := by
    rw [hlen, List.length_ofFn]
    exact hk
  simp only [michelPermWord, ωSequence.get_cycle]
  rw [List.getElem_append_left hleft, List.getElem_ofFn]
  congr 2
  ext
  exact congrArg (k % ·) hlen

private theorem michelPermWord_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k % (n + 1) = n) : michelPermWord π k = none := by
  have hlen : ((List.ofFn fun j : Fin n => some (π j)) ++ [none]).length = n + 1 := by
    simp only [List.length_append, List.length_ofFn, List.length_singleton]
  have hge : (List.ofFn fun j : Fin n => some (π j)).length ≤
      k % ((List.ofFn fun j : Fin n => some (π j)) ++ [none]).length := by
    rw [hlen, List.length_ofFn, hk]
  simp only [michelPermWord, ωSequence.get_cycle]
  rw [List.getElem_append_right hge]
  simp only [hlen, hk, List.length_ofFn, Nat.sub_self, List.getElem_singleton]

/-- Every permutation word `michelPermWord π` belongs to `(language (michelNBA n))ᶜ`. -/
theorem michelPermWord_mem_compl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    michelPermWord π ∈ (language (michelNBA n))ᶜ := by
  classical
  rintro ⟨r, ⟨_, hstep⟩, hinf⟩
  simp only [LTS.OmegaExecution, michelNBA] at hstep
  simp only [frequently_atTop, michelNBA, Set.mem_ofPred_eq] at hinf
  have hex0 : ∃ t, r t = none := by
    obtain ⟨t, _, ht⟩ := hinf 0
    exact ⟨t, ht⟩
  have hexNext : ∀ m, ∃ t, t ≥ m + 1 ∧ r t = none := fun m => hinf (m + 1)
  let v : ℕ → ℕ := Nat.rec (Nat.find hex0) (fun _ c => Nat.find (hexNext c))
  have hv_eq : ∀ m, r (v m) = none := fun m =>
    match m with
    | 0 => Nat.find_spec hex0
    | m + 1 => (Nat.find_spec (hexNext (v m))).2
  have hv_lt : ∀ m, v m + 1 ≤ v (m + 1) := fun m => (Nat.find_spec (hexNext (v m))).1
  have hv_min : ∀ m t, v m < t → t < v (m + 1) → r t ≠ none := by
    intro m t hgt hlt hEq
    exact Nat.find_min (hexNext (v m)) hlt ⟨hgt, hEq⟩
  have hv_sym : ∀ m, ∃ j : Fin n, michelPermWord π (v m) = some j ∧
      r (v m + 1) = some j := by
    intro m
    have hs := hstep (v m)
    rw [hv_eq m] at hs
    exact hs
  choose j hj_word hj_next using hv_sym
  have hj_step : ∀ m, (π.symm (j (m + 1))).val = (π.symm (j m)).val + 1 := by
    intro m
    have hstay : ∀ t, v m + 1 ≤ t → t < v (m + 1) → r t = some (j m) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h1 : v m + 1 ≤ t
        · have hrt := ih h1 (by omega)
          have hs := hstep t
          rw [hrt] at hs
          rcases hs with hsame | ⟨_, hnone⟩
          · exact hsame
          · exact (hv_min m (t + 1) (by omega) ht2 hnone).elim
        · have hteq : t + 1 = v m + 1 := by omega
          rw [hteq]
          exact hj_next m
    have hgt1 : v m + 1 < v (m + 1) := by
      have hle_m := hv_lt m
      by_contra hle
      have heq : v (m + 1) = v m + 1 := by omega
      have h1 := hv_eq (m + 1)
      rw [heq, hj_next m] at h1
      cases h1
    have hprev : r (v (m + 1) - 1) = some (j m) := hstay (v (m + 1) - 1) (by omega) (by omega)
    have hs := hstep (v (m + 1) - 1)
    have hsucc : v (m + 1) - 1 + 1 = v (m + 1) := by omega
    rw [hsucc, hprev, hv_eq (m + 1)] at hs
    rcases hs with hsame | ⟨hw_prev, _⟩
    · cases hsame
    · have hlt_prev : (v (m + 1) - 1) % (n + 1) < n := by
        by_contra hge
        have hlt_mod : (v (m + 1) - 1) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
        have heq : (v (m + 1) - 1) % (n + 1) = n := by omega
        have hnone := michelPermWord_apply_eq π heq
        rw [hw_prev] at hnone
        cases hnone
      have hlt_cur : v (m + 1) % (n + 1) < n := by
        by_contra hge
        have hlt_mod : v (m + 1) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
        have heq : v (m + 1) % (n + 1) = n := by omega
        have hnone := michelPermWord_apply_eq π heq
        rw [hj_word (m + 1)] at hnone
        cases hnone
      have heq_prev : π ⟨(v (m + 1) - 1) % (n + 1), hlt_prev⟩ = j m :=
        Option.some.inj ((michelPermWord_apply_lt π hlt_prev).symm.trans hw_prev)
      have heq_cur : π ⟨v (m + 1) % (n + 1), hlt_cur⟩ = j (m + 1) :=
        Option.some.inj ((michelPermWord_apply_lt π hlt_cur).symm.trans (hj_word (m + 1)))
      have hsym_prev : (π.symm (j m)).val = (v (m + 1) - 1) % (n + 1) := by
        rw [← heq_prev, Equiv.symm_apply_apply]
      have hsym_cur : (π.symm (j (m + 1))).val = v (m + 1) % (n + 1) := by
        rw [← heq_cur, Equiv.symm_apply_apply]
      have hmod : v (m + 1) % (n + 1) = (v (m + 1) - 1) % (n + 1) + 1 := by
        have h1 : v (m + 1) = (v (m + 1) - 1) + 1 := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
        have h2 : (v (m + 1) - 1) % (n + 1) + 1 < n + 1 := by omega
        exact Nat.mod_eq_of_lt h2
      omega
  have hj_linear : ∀ m, (π.symm (j m)).val = (π.symm (j 0)).val + m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih => rw [hj_step m, ih]; omega
  have hlt := (π.symm (j n)).isLt
  have hlin := hj_linear n
  omega

private theorem exists_adj_descent_of_perm_ne {n : ℕ} {π σ : Equiv.Perm (Fin n)} (hne : π ≠ σ) :
    ∃ (k : ℕ) (hk : k + 1 < n),
      (σ.symm (π ⟨k + 1, hk⟩)).val < (σ.symm (π ⟨k, by omega⟩)).val := by
  by_contra hall
  push Not at hall
  let τ : Equiv.Perm (Fin n) := π.trans σ.symm
  have hmono : ∀ a b : Fin n, a.val ≤ b.val → (τ a).val ≤ (τ b).val := by
    intro a b hab
    induction d : b.val - a.val generalizing a b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      exact le_rfl
    | succ d ih =>
      have hlt : a.val + 1 < n := by have := b.isLt; omega
      let a' : Fin n := ⟨a.val + 1, hlt⟩
      have h1 : (τ a).val ≤ (τ a').val := hall a.val hlt
      have ha' : a'.val = a.val + 1 := rfl
      have h2 : (τ a').val ≤ (τ b).val := ih a' b (by omega) (by omega)
      exact le_trans h1 h2
  have hstrict : ∀ a b : Fin n, a.val < b.val → (τ a).val < (τ b).val := by
    intro a b hab
    have hle := hmono a b (le_of_lt hab)
    have hne' : (τ a).val ≠ (τ b).val := fun h => ne_of_lt hab (congrArg Fin.val (τ.injective
      (Fin.ext h)))
    omega
  have hge : ∀ i : Fin n, i.val ≤ (τ i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hstrict ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
      dsimp only at h1 ⊢
      omega
  have hle : ∀ i : Fin n, (τ i).val ≤ i.val := by
    intro i
    induction d : n - 1 - i.val generalizing i with
    | zero =>
      have hi := i.isLt
      have hτ := (τ i).isLt
      omega
    | succ d ih =>
      have hi1 : i.val + 1 < n := by have := i.isLt; omega
      have h1 := ih ⟨i.val + 1, hi1⟩ (by dsimp only; omega)
      have h2 := hstrict i ⟨i.val + 1, hi1⟩ (Nat.lt_succ_self i.val)
      dsimp only at h1
      omega
  have htau_id : ∀ i : Fin n, τ i = i := fun i =>
    Fin.ext (le_antisymm (hle i) (hge i))
  apply hne
  ext i
  have h := congrArg σ (htau_id i)
  have h' : π i = σ i := by simpa only [τ, Equiv.trans_apply, Equiv.apply_symm_apply] using h
  exact congrArg Fin.val h'

private theorem michel_period_step_of_adj {n : ℕ} {L : ℕ} {f : ℕ → Option (Fin n)} {i j : Fin n}
    (h : ∃ p, p + 1 < L ∧ f p = some i ∧ f (p + 1) = some j) :
    ∃ r : ℕ → Option (Fin n), r 0 = some i ∧ r L = some j ∧
      (∃ t < L, r (t + 1) = none) ∧
      ∀ t < L, (michelNBA n).Tr (r t) (f t) (r (t + 1)) := by
  obtain ⟨p, hp, hfp, hfp1⟩ := h
  let r : ℕ → Option (Fin n) := fun t =>
    if t ≤ p then some i else if t = p + 1 then none else some j
  refine ⟨r, by simp only [r, Nat.zero_le, ↓reduceIte], ?_, ⟨p, by omega, ?_⟩, fun t ht => ?_⟩
  · have h1 : ¬ L ≤ p := by omega
    have h2 : ¬ L = p + 1 := by omega
    simp only [r, h1, h2, ↓reduceIte]
  · have h1 : ¬ p + 1 ≤ p := by omega
    simp only [r, h1, ↓reduceIte]
  · by_cases ht1 : t < p
    · have hle : t ≤ p := by omega
      have hle1 : t + 1 ≤ p := by omega
      simp only [r, hle, hle1, ↓reduceIte, michelNBA, true_or]
    · by_cases ht2 : t = p
      · subst ht2
        have hnot : ¬ t + 1 ≤ t := by omega
        simp only [r, le_rfl, hnot, ↓reduceIte, michelNBA, hfp, and_self, or_true]
      · by_cases ht3 : t = p + 1
        · subst ht3
          have h1 : ¬ p + 1 ≤ p := by omega
          have h2 : ¬ p + 1 + 1 ≤ p := by omega
          have h3 : ¬ p + 1 + 1 = p + 1 := by omega
          simp only [r, h1, h2, h3, ↓reduceIte, michelNBA]
          exact ⟨j, hfp1, rfl⟩
        · have h1 : ¬ t ≤ p := by omega
          have h2 : ¬ t = p + 1 := ht3
          have h3 : ¬ t + 1 ≤ p := by omega
          have h4 : ¬ t + 1 = p + 1 := by omega
          simp only [r, h1, h2, h3, h4, ↓reduceIte, michelNBA, true_or]

private theorem exists_perm_block_offset {n : ℕ} (π : Equiv.Perm (Fin n))
    (t₁ t₂ : ℕ) (hlen : 2 * (n + 1) ≤ t₂ - t₁) :
    ∃ off : ℕ, off + n ≤ t₂ - t₁ ∧
      ∀ (k : ℕ) (hk : k < n), michelPermWord π (t₁ + (off + k)) = some (π ⟨k, hk⟩) := by
  let q := (t₁ + n) / (n + 1)
  have hdiv : q * (n + 1) + (t₁ + n) % (n + 1) = t₁ + n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (t₁ + n) (n + 1)
  have hmod_lt : (t₁ + n) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
  let off := q * (n + 1) - t₁
  refine ⟨off, by omega, fun k hk => ?_⟩
  have hsum : t₁ + (off + k) = q * (n + 1) + k := by omega
  rw [hsum]
  have hmod : (q * (n + 1) + k) % (n + 1) = k := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hlt : (q * (n + 1) + k) % (n + 1) < n := by rw [hmod]; exact hk
  rw [michelPermWord_apply_lt π hlt]
  congr 2
  ext
  exact hmod

/-- Michel's (1988) factorial lower bound: for every `n : ℕ`, every finite NBA accepting
`(language (michelNBA n))ᶜ` has at least `n!` states, whereas `michelNBA n` has `n + 1` states. -/
theorem michel_complement_card_ge_factorial (n : ℕ) {Q : Type*} [Fintype Q]
    (B : NA.Buchi Q (Option (Fin n))) (hB : language B = (language (michelNBA n))ᶜ) :
    n.factorial ≤ Fintype.card Q := by
  classical
  have hex_state : ∀ π : Equiv.Perm (Fin n), ∃ q : Q, q ∈ B.accept ∧
      ∃ r : ωSequence Q, B.Run (michelPermWord π) r ∧ ∃ᶠ k in atTop, r k = q := by
    intro π
    have hmem : michelPermWord π ∈ language B := hB.symm ▸ michelPermWord_mem_compl π
    obtain ⟨r, hrun, hinf⟩ := hmem
    obtain ⟨q, hqacc, hqinf⟩ := ωSequence.frequently_in_finite_type.mp hinf
    exact ⟨q, hqacc, r, hrun, hqinf⟩
  choose f hf_acc r_of hr_run hf_inf using hex_state
  have hinj : Function.Injective f := by
    intro π σ hfeq
    by_contra hne
    let q := f π
    have hq_acc : q ∈ B.accept := hf_acc π
    have hq_inf_π : ∀ N, ∃ t ≥ N, r_of π t = q := frequently_atTop.mp (hf_inf π)
    have hq_inf_σ : ∀ N, ∃ t ≥ N, r_of σ t = q := by
      have : q = f σ := hfeq
      rw [this]
      exact frequently_atTop.mp (hf_inf σ)
    obtain ⟨t₀, _, ht₀⟩ := hq_inf_π 0
    obtain ⟨t₁, _, ht₁⟩ := hq_inf_π 0
    obtain ⟨t₂, ht₂ge, ht₂⟩ := hq_inf_π (t₁ + 2 * (n + 1))
    obtain ⟨s₁, _, hs₁⟩ := hq_inf_σ 0
    obtain ⟨s₂, hs₂ge, hs₂⟩ := hq_inf_σ (s₁ + 2 * (n + 1))
    let lx : ℕ := t₂ - t₁
    let ly : ℕ := s₂ - s₁
    let L : ℕ := lx + ly
    have hlx_pos : 0 < lx := by omega
    have hly_pos : 0 < ly := by omega
    have hL_pos : 0 < L := by omega
    let segWord : ℕ → Option (Fin n) := fun d =>
      if d < lx then michelPermWord π (t₁ + d) else michelPermWord σ (s₁ + (d - lx))
    let wSplice : ωSequence (Option (Fin n)) := ⟨fun k =>
      if k < t₀ then michelPermWord π k else segWord ((k - t₀) % L)⟩
    let rB : ωSequence Q := ⟨fun k =>
      if k < t₀ then r_of π k
      else
        let d := (k - t₀) % L
        if d < lx then r_of π (t₁ + d) else r_of σ (s₁ + (d - lx))⟩
    have hw_in_B : wSplice ∈ language B := by
      refine ⟨rB, ⟨?_, fun k => ?_⟩, frequently_atTop.mpr fun N => ?_⟩
      · by_cases h0 : 0 < t₀
        · simp only [rB, ωSequence.get_fun, h0, ↓reduceIte]
          exact (hr_run π).start
        · have ht0_zero : t₀ = 0 := by omega
          simp only [rB, ωSequence.get_fun, ht0_zero, lt_irrefl, ↓reduceIte, Nat.sub_zero,
            Nat.zero_mod, hlx_pos, Nat.add_zero, ht₁, ← ht₀]
          exact (hr_run π).start
      · by_cases hk : k < t₀
        · by_cases hk1 : k + 1 < t₀
          · simp only [rB, wSplice, ωSequence.get_fun, hk, hk1, ↓reduceIte]
            exact (hr_run π).trans k
          · have hkt : k + 1 = t₀ := by omega
            simp only [rB, wSplice, ωSequence.get_fun, hk, hk1, ↓reduceIte]
            rw [hkt, Nat.sub_self, Nat.zero_mod, ite_eq_left_of_eq_true _ _ (eq_true hlx_pos),
              Nat.add_zero, ht₁, ← ht₀, ← hkt]
            exact (hr_run π).trans k
        · have hk1 : ¬ k + 1 < t₀ := by omega
          simp only [rB, wSplice, ωSequence.get_fun, hk, hk1, ↓reduceIte]
          have hmod_next : (k + 1 - t₀) % L = ((k - t₀) % L + 1) % L := by
            rw [show k + 1 - t₀ = (k - t₀) + 1 by omega, Nat.mod_add_mod]
          rw [hmod_next]
          generalize hd_eq_var : (k - t₀) % L = d
          have hd : d < L := hd_eq_var ▸ Nat.mod_lt _ hL_pos
          by_cases hdx : d < lx
          · simp only [segWord, hdx, ↓reduceIte]
            have hstep := (hr_run π).trans (t₁ + d)
            have hmod_d1 : (d + 1) % L = d + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod_d1]
            by_cases hdx1 : d + 1 < lx
            · simp only [hdx1, ↓reduceIte]
              simpa only [Nat.add_assoc] using hstep
            · have heq_x : t₁ + d + 1 = t₂ := by omega
              have hsub0 : d + 1 - lx = 0 := by omega
              simp only [hdx1, ↓reduceIte, hsub0, Nat.add_zero, hs₁, ← ht₂, ← heq_x]
              exact hstep
          · simp only [segWord, hdx, ↓reduceIte]
            have hstep := (hr_run σ).trans (s₁ + (d - lx))
            by_cases hdL : d + 1 < L
            · have hmod_d1 : (d + 1) % L = d + 1 := Nat.mod_eq_of_lt hdL
              have hnotx : ¬ d + 1 < lx := by omega
              have hsub : d + 1 - lx = (d - lx) + 1 := by omega
              rw [hmod_d1]
              simp only [hnotx, ↓reduceIte, hsub]
              simpa only [Nat.add_assoc] using hstep
            · have hd_eq : d + 1 = L := by omega
              have heq_y : s₁ + (d - lx) + 1 = s₂ := by omega
              rw [hd_eq, Nat.mod_self]
              simp only [hlx_pos, ↓reduceIte, Nat.add_zero, ht₁, ← hs₂, ← heq_y]
              exact hstep
      · refine ⟨t₀ + N * L, by
          have : N ≤ N * L := Nat.le_mul_of_pos_right N hL_pos
          omega, ?_⟩
        have hnot : ¬ t₀ + N * L < t₀ := by omega
        simp only [rB, ωSequence.get_fun, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
          Nat.mul_mod_left, hlx_pos, Nat.add_zero, ht₁]
        exact hq_acc
    rw [hB] at hw_in_B
    apply hw_in_B
    obtain ⟨k, hk, hdesc⟩ := exists_adj_descent_of_perm_ne hne
    let a : Fin n := π ⟨k, by omega⟩
    let b : Fin n := π ⟨k + 1, hk⟩
    let i₁ : ℕ := (σ.symm b).val
    let i₂ : ℕ := (σ.symm a).val
    have hi₁₂ : i₁ < i₂ := hdesc
    have hi₂_lt : i₂ < n := (σ.symm a).isLt
    obtain ⟨offX, hoffX, hgetX⟩ := exists_perm_block_offset π t₁ t₂ (by omega)
    obtain ⟨offY, hoffY, hgetY⟩ := exists_perm_block_offset σ s₁ s₂ (by omega)
    have hadj_ab : ∃ p, p + 1 < L ∧ segWord p = some a ∧ segWord (p + 1) = some b := by
      refine ⟨offX + k, by omega, ?_, ?_⟩
      · have hlt : offX + k < lx := by omega
        simp only [segWord, hlt, ↓reduceIte]
        exact hgetX k (by omega)
      · have hlt : offX + (k + 1) < lx := by omega
        rw [Nat.add_assoc]
        simp only [segWord, hlt, ↓reduceIte]
        exact hgetX (k + 1) hk
    have hadj_σ : ∀ (i : ℕ) (hi : i + 1 < n), ∃ p, p + 1 < L ∧
        segWord p = some (σ ⟨i, by omega⟩) ∧ segWord (p + 1) = some (σ ⟨i + 1, hi⟩) := by
      intro i hi
      refine ⟨lx + (offY + i), by omega, ?_, ?_⟩
      · have hnot : ¬ lx + (offY + i) < lx := by omega
        simp only [segWord, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        exact hgetY i (by omega)
      · have hnot : ¬ lx + (offY + i) + 1 < lx := by omega
        have heq : lx + (offY + i) + 1 - lx = offY + (i + 1) := by omega
        simp only [segWord, hnot, ↓reduceIte, heq]
        exact hgetY (i + 1) hi
    let M : ℕ := i₂ - i₁ + 1
    have hMpos : 0 < M := by omega
    let stateOf : ℕ → Fin n := fun c => σ ⟨i₁ + c % M, by
      have := Nat.mod_lt c hMpos
      omega⟩
    have hperRun : ∀ c : ℕ, ∃ rC : ℕ → Option (Fin n),
        rC 0 = some (stateOf c) ∧ rC L = some (stateOf (c + 1)) ∧
        (∃ t < L, rC (t + 1) = none) ∧
        ∀ t < L, (michelNBA n).Tr (rC t) (segWord t) (rC (t + 1)) := by
      intro c
      by_cases hlast : c % M < i₂ - i₁
      · have hmod1 : (c + 1) % M = c % M + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
          exact Nat.mod_eq_of_lt (by omega)
        have hst1 : stateOf (c + 1) = σ ⟨i₁ + c % M + 1, by omega⟩ := by
          simp only [stateOf, hmod1, Nat.add_assoc]
        rw [hst1]
        exact michel_period_step_of_adj (hadj_σ (i₁ + c % M) (by omega))
      · have hcm : c % M = i₂ - i₁ := by
          have := Nat.mod_lt c hMpos
          omega
        have hmod1 : (c + 1) % M = 0 := by
          rw [Nat.add_mod, hcm, Nat.mod_eq_of_lt (by omega : 1 < M)]
          have heq : i₂ - i₁ + 1 = M := rfl
          rw [heq, Nat.mod_self]
        have hst0 : stateOf c = a := by
          simp only [stateOf, hcm]
          have heq : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin n) = σ.symm a := by
            apply Fin.ext
            dsimp only
            omega
          rw [heq, Equiv.apply_symm_apply]
        have hst1 : stateOf (c + 1) = b := by
          simp only [stateOf, hmod1, Nat.add_zero]
          have heq : (⟨i₁, by omega⟩ : Fin n) = σ.symm b := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
        rw [hst0, hst1]
        exact michel_period_step_of_adj hadj_ab
    choose rC hrC0 hrClen hrCacc hrCstep using hperRun
    let rM : ωSequence (Option (Fin n)) := ⟨fun t =>
      if t < t₀ then some (stateOf 0)
      else rC ((t - t₀) / L) ((t - t₀) % L)⟩
    refine ⟨rM, ⟨trivial, fun t => ?_⟩, frequently_atTop.mpr fun N => ?_⟩
    · by_cases ht : t < t₀
      · by_cases ht1 : t + 1 < t₀
        · simp only [rM, ωSequence.get_fun, ht, ht1, ↓reduceIte, michelNBA, true_or]
        · have hteq : t + 1 = t₀ := by omega
          simp only [rM, ωSequence.get_fun, ht, ht1, ↓reduceIte]
          rw [hteq, Nat.sub_self, Nat.zero_div, Nat.zero_mod, hrC0]
          exact Or.inl rfl
      · have ht1 : ¬ t + 1 < t₀ := by omega
        simp only [rM, wSplice, ωSequence.get_fun, ht, ht1, ↓reduceIte]
        let c := (t - t₀) / L
        let d := (t - t₀) % L
        have hd : d < L := Nat.mod_lt _ hL_pos
        have hdiv_eq : t - t₀ = L * c + d := (Nat.div_add_mod (t - t₀) L).symm
        by_cases hd1 : d + 1 < L
        · have hdiv_next : (t + 1 - t₀) / L = c := by
            have heq : t + 1 - t₀ = L * c + (d + 1) := by omega
            rw [heq, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hd1, Nat.add_zero]
          have hmod_next : (t + 1 - t₀) % L = d + 1 := by
            have heq : t + 1 - t₀ = L * c + (d + 1) := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hd1]
          rw [hdiv_next, hmod_next]
          exact hrCstep c d hd
        · have hdlen : d + 1 = L := by omega
          have hdiv_next : (t + 1 - t₀) / L = c + 1 := by
            have heq : t + 1 - t₀ = (c + 1) * L := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c L]
              omega
            rw [heq, Nat.mul_div_cancel _ hL_pos]
          have hmod_next : (t + 1 - t₀) % L = 0 := by
            have heq : t + 1 - t₀ = (c + 1) * L := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c L]
              omega
            rw [heq, Nat.mul_mod_left]
          rw [hdiv_next, hmod_next, hrC0]
          have hs := hrCstep c d hd
          rw [hdlen, hrClen] at hs
          exact hs
    · obtain ⟨tAcc, htAcc_lt, htAcc_eq⟩ := hrCacc N
      let pos := t₀ + N * L + (tAcc + 1)
      have hpos_ge : pos ≥ N := by
        have : N ≤ N * L := Nat.le_mul_of_pos_right N hL_pos
        omega
      refine ⟨pos, hpos_ge, ?_⟩
      have hnot : ¬ pos < t₀ := by omega
      simp only [rM, ωSequence.get_fun, hnot, ↓reduceIte, michelNBA, Set.mem_ofPred_eq]
      by_cases hlt1 : tAcc + 1 < L
      · have hdiv : (pos - t₀) / L = N := by
          have heq : pos - t₀ = L * N + (tAcc + 1) := by
            rw [Nat.mul_comm L N]
            omega
          rw [heq, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
        have hmod : (pos - t₀) % L = tAcc + 1 := by
          have heq : pos - t₀ = L * N + (tAcc + 1) := by
            rw [Nat.mul_comm L N]
            omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
        rw [hdiv, hmod, htAcc_eq]
      · have heq_len : tAcc + 1 = L := by omega
        have hnone := htAcc_eq
        rw [heq_len, hrClen] at hnone
        cases hnone
  calc
    n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by
      simp only [Fintype.card_perm, Fintype.card_fin]
    _ ≤ Fintype.card Q := Fintype.card_le_of_injective f hinj

/-- Reindexed `Fin m` form of Michel's lower bound: for every `m ≥ 1`, an explicit `m`-state NBA
over `Fin m` requires at least `(m - 1)!` states in every complementing NBA. -/
theorem exists_fin_nba_complement_ge_pred_factorial {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : NA.Buchi (Fin m) (Fin m),
      ∀ (Q : Type*) [Fintype Q] (B : NA.Buchi Q (Fin m)),
        language B = (language A)ᶜ → (m - 1).factorial ≤ Fintype.card Q := by
  let n := m - 1
  let e : Option (Fin n) ≃ Fin m := {
    toFun := fun
      | none => ⟨0, by omega⟩
      | some i => ⟨i.val + 1, by omega⟩
    invFun := fun j => if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
    left_inv := fun
      | none => by simp only [↓reduceDIte]
      | some i => by
        have h : i.val + 1 ≠ 0 := by omega
        simp only [h, ↓reduceDIte, Nat.add_sub_cancel]
    right_inv := fun j => by
      by_cases h : j.val = 0
      · simp only [h, ↓reduceDIte]
        ext
        exact h.symm
      · simp only [h, ↓reduceDIte]
        ext
        dsimp only
        omega
  }
  let A₀ : NA.Buchi (Fin m) (Option (Fin n)) := {
    Tr := fun s x t => (michelNBA n).Tr (e.symm s) x (e.symm t)
    start := e.symm ⁻¹' (michelNBA n).start
    accept := e.symm ⁻¹' (michelNBA n).accept
  }
  have hA₀ : language A₀ = language (michelNBA n) := by
    apply ωLanguage.mem_ext
    intro xs
    constructor
    · rintro ⟨ss, ⟨h₀, hstep⟩, hacc⟩
      exact ⟨ss.map e.symm, ⟨h₀, fun k => hstep k⟩, hacc⟩
    · rintro ⟨ss, ⟨h₀, hstep⟩, hacc⟩
      exact ⟨ss.map e, ⟨by simpa [A₀] using h₀, fun k => by simpa [A₀] using hstep k⟩,
        by simpa [A₀] using hacc⟩
  let A : NA.Buchi (Fin m) (Fin m) := A₀.preimage e.symm
  refine ⟨A, fun Q _ B hB => ?_⟩
  have hB'_eq : language (B.preimage e) = (language (michelNBA n))ᶜ := by
    rw [NA.Buchi.preimage_language_eq, hB, NA.Buchi.preimage_language_eq,
      hA₀, ωLanguage.preimage_compl, ← ωLanguage.preimage_comp,
      Equiv.symm_comp_self, ωLanguage.preimage_id]
  exact michel_complement_card_ge_factorial n (B.preimage e) hB'_eq

/-- Tight `2^{Θ(n log n)}` Büchi complementation state-complexity pincer combining
Kupferman–Vardi and Michel. -/
theorem buchi_complementation_tight_pincer (n : ℕ) :
    (∃ (Q : Type) (_ : Fintype Q) (B : NA.Buchi Q (Option (Fin n))),
      language B = (language (michelNBA n))ᶜ ∧
      Fintype.card Q = (4 * n + 8) ^ (n + 1)) ∧
    ∀ (Q : Type*) [Fintype Q] (B : NA.Buchi Q (Option (Fin n))),
      language B = (language (michelNBA n))ᶜ → n.factorial ≤ Fintype.card Q := by
  refine ⟨⟨KVState (Option (Fin n)), inferInstance, (michelNBA n).kvComplement,
    (michelNBA n).kvComplement_language_eq, ?_⟩,
    fun Q _ B hB => michel_complement_card_ge_factorial n B hB⟩
  rw [card_kvState]
  simp only [Fintype.card_option, Fintype.card_fin]
  have hbase : 4 * (n + 1) + 4 = 4 * n + 8 := by omega
  rw [hbase]

end Cslib.Automata.Omega
