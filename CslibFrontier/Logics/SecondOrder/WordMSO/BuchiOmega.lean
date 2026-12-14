/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.SecondOrder.WordMSO.OfRegular
import Cslib.Computability.Languages.Congruences.BuchiCongruence
import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Büchi's theorem for ω-words (`S1S = ω-regular`) and computable `S1S` decidability

This module formalizes Büchi's theorem [Buchi1962] (see also [Thomas1990], [Thomas1997]) on
infinite words (`Cslib.ωSequence α`), reusing CSLib's canonical nondeterministic Büchi automata
(`Cslib.Automata.NA.Buchi`), ω-languages (`Cslib.ωLanguage`), ω-regular languages
(`Cslib.ωLanguage.IsRegular`), projection (`NA.Buchi.map`, `ωLanguage.IsRegular.map`) and
bounded-lasso nonemptiness (`NA.Buchi.decideNonempty`) from `NA.Map` / `NA.OmegaHierarchy`,
universe-polymorphic complementation (`ωLanguage.IsRegular.compl_kv`) from
`Omega.KupfermanVardiAndMichel`, and `Cslib.Logic.WordMSO`'s monadic second-order syntax
(`Formula`, `Sentence`, `ExtLetter`, `Formula.exSets`).

## Main definitions

* `Cslib.Logic.WordMSO.Formula.OmegaRealize`, `Cslib.Logic.WordMSO.Sentence.omegaLanguage`,
  `Cslib.Logic.WordMSO.OmegaDefinable`: monadic second-order semantics over `(ℕ, <)` (`S1S`) for
  infinite words `ωSequence α`.
* `Cslib.Logic.WordMSO.Formula.omegaExtLanguage`: the ω-language of an MSO formula with free
  variables over the extended alphabet `ExtLetter α m n`.
* `Cslib.Logic.WordMSO.buchiSentence`: the `S1S` sentence describing accepting runs of a finite
  nondeterministic Büchi automaton.
* `Cslib.Logic.WordMSO.FinBuchi`, `Cslib.Logic.WordMSO.FinBuchi.isNonempty`,
  `Cslib.Logic.WordMSO.FinBuchi.compl`, `Cslib.Logic.WordMSO.formulaToFinBuchi`,
  `Cslib.Logic.WordMSO.sentenceToFinBuchi`, `Cslib.Logic.WordMSO.s1sSatTest`,
  `Cslib.Logic.WordMSO.s1sValidTest`: computable finite Büchi automata, computable Büchi
  complementation via transition-matrix profiles, and computable `S1S` satisfiability and validity
  decision procedures.

## Main results

* `Cslib.Logic.WordMSO.Formula.isRegular_omegaExtLanguage`,
  `Cslib.Logic.WordMSO.Sentence.isRegular_omegaLanguage`,
  `Cslib.Logic.WordMSO.OmegaDefinable.isRegular`: **`S1S ⇒ ω-regular`**, over any alphabet.
* `Cslib.Logic.WordMSO.buchiSentence_omegaLanguage`,
  `Cslib.Logic.WordMSO.omegaDefinable_of_isRegular`: **`ω-regular ⇒ S1S`**, over any finite
  alphabet.
* `Cslib.Logic.WordMSO.omegaDefinable_iff_isRegular`: **Büchi's theorem (1962)** — over a finite
  alphabet, an ω-language is `S1S`-definable iff it is ω-regular (accepted by a finite
  nondeterministic Büchi automaton).
* `Cslib.Logic.WordMSO.FinBuchi.isNonempty_eq_true_iff`,
  `Cslib.Logic.WordMSO.FinBuchi.compl_language_eq`,
  `Cslib.Logic.WordMSO.formulaToFinBuchi_language_eq`,
  `Cslib.Logic.WordMSO.sentenceToFinBuchi_language_eq`,
  `Cslib.Logic.WordMSO.s1sSatTest_eq_true_iff`, `Cslib.Logic.WordMSO.s1sValidTest_eq_true_iff`,
  `Cslib.Logic.WordMSO.decidableS1SSatisfiable`, `Cslib.Logic.WordMSO.decidableS1SValid`:
  correctness of computable Büchi complementation and computable decidability of `S1S`.

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
* [W. Thomas, *Languages, Automata, and Logic*][Thomas1997]
-/

public section

open Set Filter Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor

/-! ### Part 1: Computable `FinBuchi` primitives -/

namespace Cslib.Logic.WordMSO

universe u

/-- Computable finite-state nondeterministic Büchi automaton with state space `Fin numStates`.
Its accepted ω-language is defined directly via `toBuchi : NA.Buchi (Fin numStates) Symbol`. -/
structure FinBuchi (Symbol : Type u) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Start-state indicator. -/
  start : Fin numStates → Bool
  /-- Accepting-state indicator. -/
  accept : Fin numStates → Bool
  /-- Transition relation indicator `step s a t`. -/
  step : Fin numStates → Symbol → Fin numStates → Bool

namespace FinBuchi

variable {Symbol : Type u}

/-- Embed a computable `FinBuchi` into CSLib's canonical `Cslib.Automata.NA.Buchi`. -/
@[expose] def toBuchi (A : FinBuchi Symbol) : NA.Buchi (Fin A.numStates) Symbol where
  Tr s a t := A.step s a t = true
  start := {s | A.start s = true}
  accept := {s | A.accept s = true}

/-- Empty 0-state `FinBuchi`. -/
@[expose] def bot : FinBuchi Symbol where
  numStates := 0
  start := Fin.elim0
  accept := Fin.elim0
  step s := s.elim0

/-- `FinBuchi.bot` accepts the empty ω-language. -/
theorem bot_language_eq : language (bot (Symbol := Symbol)).toBuchi = ⊥ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.notMem_bot, iff_false]
  rintro ⟨ss, -, -⟩
  exact (ss 0).elim0

/-- Universal 1-state `FinBuchi`. -/
@[expose] def top : FinBuchi Symbol where
  numStates := 1
  start _ := true
  accept _ := true
  step _ _ _ := true

/-- `FinBuchi.top` accepts every ω-word. -/
theorem top_language_eq : language (top (Symbol := Symbol)).toBuchi = ⊤ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_top, iff_true]
  exact ⟨ωSequence.const ⟨0, Nat.zero_lt_one⟩, ⟨rfl, fun _ => rfl⟩,
    Filter.Frequently.of_forall fun _ => rfl⟩

/-- 1-state `FinBuchi` accepting ω-words where every letter satisfies `p`. -/
@[expose] def forallPred (p : Symbol → Bool) : FinBuchi Symbol where
  numStates := 1
  start _ := true
  accept _ := true
  step _ a _ := p a

private theorem forallPred_language_eq (p : Symbol → Bool) :
    language (forallPred p).toBuchi = ⟨{w | ∀ k, p (w k) = true}⟩ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨_, htr⟩, _⟩ k => htr k, fun hw =>
    ⟨ωSequence.const ⟨0, Nat.zero_lt_one⟩, ⟨rfl, hw⟩, Filter.Frequently.of_forall fun _ => rfl⟩⟩

/-- 2-state `FinBuchi` accepting ω-words where a unique position satisfies `p`. -/
@[expose] def existsUniquePred (p : Symbol → Bool) : FinBuchi Symbol where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t :=
    if s.val == 0 then
      if t.val == 0 then !p a else p a
    else
      if t.val == 1 then !p a else false

private theorem exists_succ_find_eq {State : Type*} [DecidableEq State] {ss : ωSequence State}
    {s : State} (h0 : ss 0 ≠ s) (hex : ∃ k, ss k = s) :
    ∃ i, Nat.find hex = i + 1 ∧ ss (i + 1) = s ∧ ∀ j ≤ i, ss j ≠ s := by
  cases h : Nat.find hex with
  | zero => exact absurd (h ▸ Nat.find_spec hex) h0
  | succ i =>
    exact ⟨i, rfl, h ▸ Nat.find_spec hex, fun j hj => Nat.find_min hex (by omega)⟩

private theorem existsUniquePred_mem_of_run (p : Symbol → Bool) {w : ωSequence Symbol}
    (hw : w ∈ language (existsUniquePred p).toBuchi) : ∃! k : ℕ, p (w k) = true := by
  let s0 : Fin (existsUniquePred p).numStates := ⟨0, Nat.zero_lt_two⟩
  let s1 : Fin (existsUniquePred p).numStates := ⟨1, Nat.one_lt_two⟩
  rcases hw with ⟨ss, ⟨hinit, htr⟩, hinf⟩
  obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
  have hex : ∃ n, ss n = s1 := ⟨m, Fin.ext (beq_iff_eq.1 hm)⟩
  classical
  let k := Nat.find hex
  have hk : ss k = s1 := Nat.find_spec hex
  have hstay : ∀ n, k ≤ n → ss n = s1 := fun n hn => by
    induction n with
    | zero => exact (Nat.eq_zero_of_le_zero hn) ▸ hk
    | succ n ih =>
      by_cases hkn : k ≤ n
      · have hstep : (existsUniquePred p).step (ss n) (w n) (ss (n + 1)) = true := htr n
        rw [ih hkn] at hstep
        rcases hnext : ss (n + 1) with ⟨_ | _ | _, hv⟩
        · rw [hnext] at hstep
          exact Bool.noConfusion hstep
        · rfl
        · change _ < 2 at hv
          omega
      · exact (show n + 1 = k by omega) ▸ hk
  obtain ⟨i, hk0, hsi1, hne_le⟩ :=
    exists_succ_find_eq (fun h => absurd (beq_iff_eq.1 hinit) (by simp [h, s1])) hex
  have hk_eq : k = i + 1 := hk0
  have hlt_zero : ∀ j ≤ i, ss j = s0 := fun j hj => by
    have hne : ss j ≠ s1 := hne_le j hj
    rcases h : ss j with ⟨_ | _ | _, hv⟩
    · rfl
    · exact absurd (h.symm ▸ rfl) hne
    · change _ < 2 at hv
      omega
  have hi_step : (existsUniquePred p).step (ss i) (w i) (ss (i + 1)) = true := htr i
  rw [hlt_zero i le_rfl, hsi1] at hi_step
  refine ⟨i, hi_step, fun j hj => ?_⟩
  by_contra hne
  have hstep : (existsUniquePred p).step (ss j) (w j) (ss (j + 1)) = true := htr j
  rcases lt_or_gt_of_ne hne with hji | hij
  · rw [hlt_zero j (by omega), hlt_zero (j + 1) (by omega)] at hstep
    dsimp only [existsUniquePred, s0] at hstep
    rw [hj] at hstep
    exact Bool.noConfusion hstep
  · rw [hstay j (by omega), hstay (j + 1) (by omega)] at hstep
    dsimp only [existsUniquePred, s1] at hstep
    rw [hj] at hstep
    exact Bool.noConfusion hstep

private theorem existsUniquePred_run_of_mem (p : Symbol → Bool) {w : ωSequence Symbol}
    (hw : ∃! k : ℕ, p (w k) = true) : w ∈ language (existsUniquePred p).toBuchi := by
  let s0 : Fin (existsUniquePred p).numStates := ⟨0, Nat.zero_lt_two⟩
  let s1 : Fin (existsUniquePred p).numStates := ⟨1, Nat.one_lt_two⟩
  rcases hw with ⟨i, hi, huniq⟩
  let ss : ωSequence (Fin (existsUniquePred p).numStates) := ⟨fun k => if i < k then s1 else s0⟩
  refine ⟨ss, ⟨rfl, fun k => ?_⟩, Filter.frequently_atTop.2 fun n =>
    ⟨max n (i + 1), le_max_left _ _, by
      change ((if i < max n (i + 1) then s1 else s0).val == 1) = true
      have hgt : i < max n (i + 1) := by omega
      simp [hgt, s1]⟩⟩
  change (existsUniquePred p).step (if i < k then s1 else s0) (w k)
    (if i < k + 1 then s1 else s0) = true
  by_cases h1 : i < k
  · have h2 : i < k + 1 := by omega
    have hpk : p (w k) = false := Bool.eq_false_iff.2 fun h => absurd (huniq k h) (by omega)
    simp [existsUniquePred, h1, h2, hpk, s1]
  · by_cases h2 : i < k + 1
    · have heq : k = i := by omega
      subst k
      simp [existsUniquePred, hi, s0, s1]
    · have hpk : p (w k) = false := Bool.eq_false_iff.2 fun h => absurd (huniq k h) (by omega)
      simp [existsUniquePred, h1, h2, hpk, s0]

private theorem existsUniquePred_language_eq (p : Symbol → Bool) :
    language (existsUniquePred p).toBuchi = ⟨{w | ∃! k : ℕ, p (w k) = true}⟩ :=
  ωLanguage.mem_ext fun _ => ⟨existsUniquePred_mem_of_run p, existsUniquePred_run_of_mem p⟩

/-- 3-state `FinBuchi` accepting ω-words with `i < j` such that `p (w i)` and `q (w j)`. -/
@[expose] def existsLtPred (p q : Symbol → Bool) : FinBuchi Symbol where
  numStates := 3
  start s := s.val == 0
  accept s := s.val == 2
  step s a t :=
    match s.val, t.val with
    | 0, 0 => true
    | 0, 1 => p a
    | 1, 1 => true
    | 1, 2 => q a
    | 2, 2 => true
    | _, _ => false

private theorem existsLtPred_mem_of_run (p q : Symbol → Bool) {w : ωSequence Symbol}
    (hw : w ∈ language (existsLtPred p q).toBuchi) :
    ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true := by
  let s1 : Fin (existsLtPred p q).numStates := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let s2 : Fin (existsLtPred p q).numStates := ⟨2, Nat.lt_succ_self 2⟩
  rcases hw with ⟨ss, ⟨hinit, htr⟩, hinf⟩
  obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
  have hex2 : ∃ n, ss n = s2 := ⟨m, Fin.ext (beq_iff_eq.1 hm)⟩
  classical
  obtain ⟨j, -, hsj1, hne2_le⟩ :=
    exists_succ_find_eq (fun h => absurd (beq_iff_eq.1 hinit) (by simp [h, s2])) hex2
  have hj_step : (existsLtPred p q).step (ss j) (w j) (ss (j + 1)) = true := htr j
  rw [hsj1] at hj_step
  have hj1 : ss j = s1 ∧ q (w j) = true := by
    rcases h : ss j with ⟨_ | _ | _ | _, hlt⟩
    · rw [h] at hj_step
      exact Bool.noConfusion hj_step
    · rw [h] at hj_step
      exact ⟨rfl, hj_step⟩
    · exact absurd h (hne2_le j le_rfl)
    · change _ < 3 at hlt
      omega
  have hex1 : ∃ n, ss n = s1 := ⟨j, hj1.1⟩
  have hk1_le : Nat.find hex1 ≤ j := Nat.find_min' hex1 hj1.1
  obtain ⟨i, hk1_eq, hsi1, hne1_le⟩ :=
    exists_succ_find_eq (fun h => absurd (beq_iff_eq.1 hinit) (by simp [h, s1])) hex1
  have hi_step : (existsLtPred p q).step (ss i) (w i) (ss (i + 1)) = true := htr i
  rw [hsi1] at hi_step
  have hi0 : p (w i) = true := by
    rcases h : ss i with ⟨_ | _ | _ | _, hlt⟩
    · rw [h] at hi_step
      exact hi_step
    · exact absurd h (hne1_le i le_rfl)
    · exact absurd h (hne2_le i (by omega))
    · change _ < 3 at hlt
      omega
  exact ⟨i, j, by omega, hi0, hj1.2⟩

private theorem existsLtPred_run_of_mem (p q : Symbol → Bool) {w : ωSequence Symbol}
    (hw : ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true) :
    w ∈ language (existsLtPred p q).toBuchi := by
  let s0 : Fin (existsLtPred p q).numStates := ⟨0, Nat.zero_lt_succ 2⟩
  let s1 : Fin (existsLtPred p q).numStates := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let s2 : Fin (existsLtPred p q).numStates := ⟨2, Nat.lt_succ_self 2⟩
  rcases hw with ⟨i, j, hij, hi, hj⟩
  let ss : ωSequence (Fin (existsLtPred p q).numStates) :=
    ⟨fun k => if k ≤ i then s0 else if k ≤ j then s1 else s2⟩
  refine ⟨ss, ⟨rfl, fun k => ?_⟩, Filter.frequently_atTop.2 fun n =>
    ⟨max n (j + 1), le_max_left _ _, by
      change ((if max n (j + 1) ≤ i then s0 else if max n (j + 1) ≤ j then s1 else s2).val == 2) =
        true
      have h1 : ¬ max n (j + 1) ≤ i := by omega
      have h2 : ¬ max n (j + 1) ≤ j := by omega
      simp [h1, h2, s2]⟩⟩
  change (existsLtPred p q).step (if k ≤ i then s0 else if k ≤ j then s1 else s2) (w k)
    (if k + 1 ≤ i then s0 else if k + 1 ≤ j then s1 else s2) = true
  by_cases hk1 : k ≤ i
  · by_cases hk2 : k + 1 ≤ i
    · simp [existsLtPred, hk1, hk2, s0]
    · have heq : k = i := by omega
      subst k
      have hk2' : i + 1 ≤ j := by omega
      simp [existsLtPred, hk2', hi, s0, s1]
  · by_cases hk2 : k ≤ j
    · by_cases hk3 : k + 1 ≤ j
      · have hk1' : ¬ k + 1 ≤ i := by omega
        simp [existsLtPred, hk1, hk2, hk1', hk3, s1]
      · have heq : k = j := by omega
        subst k
        have hk1' : ¬ j + 1 ≤ i := by omega
        simp [existsLtPred, hk1, hk1', hj, s1, s2]
    · have hk1' : ¬ k + 1 ≤ i := by omega
      have hk2' : ¬ k + 1 ≤ j := by omega
      simp [existsLtPred, hk1, hk2, hk1', hk2', s2]

private theorem existsLtPred_language_eq (p q : Symbol → Bool) :
    language (existsLtPred p q).toBuchi =
      ⟨{w | ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true}⟩ :=
  ωLanguage.mem_ext fun _ => ⟨existsLtPred_mem_of_run p q, existsLtPred_run_of_mem p q⟩

end FinBuchi

end Cslib.Logic.WordMSO

namespace Cslib.ωLanguage

private theorem isRegular_setOf_forall {Symbol : Type*} (p : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∀ k, p (w k)}⟩ : ωLanguage Symbol).IsRegular := by
  classical
  refine ⟨_, inferInstance,
    (Logic.WordMSO.FinBuchi.forallPred fun a => decide (p a)).toBuchi, ?_⟩
  simpa only [decide_eq_true_eq] using
    Logic.WordMSO.FinBuchi.forallPred_language_eq (fun a : Symbol => decide (p a))

private theorem isRegular_setOf_existsUnique {Symbol : Type*} (p : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∃! k : ℕ, p (w k)}⟩ : ωLanguage Symbol).IsRegular := by
  classical
  refine ⟨_, inferInstance,
    (Logic.WordMSO.FinBuchi.existsUniquePred fun a => decide (p a)).toBuchi, ?_⟩
  simpa only [decide_eq_true_eq] using
    Logic.WordMSO.FinBuchi.existsUniquePred_language_eq (fun a : Symbol => decide (p a))

private theorem isRegular_setOf_exists_lt {Symbol : Type*} (p q : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∃ i j : ℕ, i < j ∧ p (w i) ∧ q (w j)}⟩ :
      ωLanguage Symbol).IsRegular := by
  classical
  refine ⟨_, inferInstance, (Logic.WordMSO.FinBuchi.existsLtPred
    (fun a => decide (p a)) (fun a => decide (q a))).toBuchi, ?_⟩
  simpa only [decide_eq_true_eq] using Logic.WordMSO.FinBuchi.existsLtPred_language_eq
    (fun a : Symbol => decide (p a)) (fun a : Symbol => decide (q a))

private theorem isRegular_setOf_forall_index {Symbol ι : Type*} [Finite ι]
    {P : ι → ωSequence Symbol → Prop}
    (h : ∀ i, (⟨{w | P i w}⟩ : ωLanguage Symbol).IsRegular) :
    (⟨{w | ∀ i, P i w}⟩ : ωLanguage Symbol).IsRegular := by
  have heq : (⟨{w | ∀ i, P i w}⟩ : ωLanguage Symbol) =
      ⨅ i ∈ (Set.univ : Set ι), (⟨{w | P i w}⟩ : ωLanguage Symbol) := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_iInf, Set.mem_univ, forall_const]
    rfl
  rw [heq]
  exact IsRegular.iInf fun i _ => h i

end Cslib.ωLanguage

/-! ### Part 2: `S1S` semantics and Büchi's theorem (`S1S = ω-regular`) -/

namespace Cslib.Logic.WordMSO

universe u

namespace Formula

variable {α : Type u}

/-- Satisfaction of a `WordMSO.Formula α m n` in the infinite-word structure `(ℕ, <, (P_a)_{a ∈ α})`
of `w : ωSequence α` (`S1S` semantics), under position assignment `v : Fin m → ℕ` and monadic set
assignment `V : Fin n → Set ℕ`. -/
@[expose] def OmegaRealize (w : ωSequence α) :
    {m n : ℕ} → Formula α m n → (Fin m → ℕ) → (Fin n → Set ℕ) → Prop
  | _, _, .letter a x, v, _ => w (v x) = a
  | _, _, .lt x y, v, _ => v x < v y
  | _, _, .mem x X, v, V => v x ∈ V X
  | _, _, .falsum, _, _ => False
  | _, _, .imp φ ψ, v, V => φ.OmegaRealize w v V → ψ.OmegaRealize w v V
  | _, _, .ex φ, v, V => ∃ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => ∃ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S)

section OmegaRealize

variable {m n : ℕ} {w : ωSequence α} {v : Fin m → ℕ} {V : Fin n → Set ℕ}

@[simp] theorem omegaRealize_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).OmegaRealize w v V ↔ w (v x) = a := Iff.rfl

@[simp] theorem omegaRealize_lt (x y : Fin m) :
    (lt x y : Formula α m n).OmegaRealize w v V ↔ v x < v y := Iff.rfl

@[simp] theorem omegaRealize_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).OmegaRealize w v V ↔ v x ∈ V X := Iff.rfl

@[simp] theorem omegaRealize_falsum :
    (falsum : Formula α m n).OmegaRealize w v V ↔ False := Iff.rfl

@[simp] theorem omegaRealize_imp {φ ψ : Formula α m n} :
    (imp φ ψ).OmegaRealize w v V ↔ (φ.OmegaRealize w v V → ψ.OmegaRealize w v V) := Iff.rfl

@[simp] theorem omegaRealize_ex {φ : Formula α (m + 1) n} :
    (ex φ).OmegaRealize w v V ↔ ∃ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V := Iff.rfl

@[simp] theorem omegaRealize_exSet {φ : Formula α m (n + 1)} :
    (exSet φ).OmegaRealize w v V ↔ ∃ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S) := Iff.rfl

@[simp] theorem omegaRealize_not {φ : Formula α m n} :
    (not φ).OmegaRealize w v V ↔ ¬ φ.OmegaRealize w v V := by rfl

@[simp] theorem omegaRealize_top : (top : Formula α m n).OmegaRealize w v V := by
  exact fun h => h

@[simp] theorem omegaRealize_and {φ ψ : Formula α m n} :
    (and φ ψ).OmegaRealize w v V ↔ φ.OmegaRealize w v V ∧ ψ.OmegaRealize w v V := by
  simp only [and, omegaRealize_not, omegaRealize_imp]
  tauto

@[simp] theorem omegaRealize_or {φ ψ : Formula α m n} :
    (or φ ψ).OmegaRealize w v V ↔ φ.OmegaRealize w v V ∨ ψ.OmegaRealize w v V := by
  simp only [or, omegaRealize_not, omegaRealize_imp]
  tauto

@[simp] theorem omegaRealize_all {φ : Formula α (m + 1) n} :
    (all φ).OmegaRealize w v V ↔ ∀ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V := by
  simp only [all, omegaRealize_not, omegaRealize_ex, not_exists, not_not]

@[simp] theorem omegaRealize_allSet {φ : Formula α m (n + 1)} :
    (allSet φ).OmegaRealize w v V ↔ ∀ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S) := by
  simp only [allSet, omegaRealize_not, omegaRealize_exSet, not_exists, not_not]

@[simp] theorem omegaRealize_eq (x y : Fin m) :
    (eq x y : Formula α m n).OmegaRealize w v V ↔ v x = v y := by
  simp only [eq, omegaRealize_and, omegaRealize_not, omegaRealize_lt, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ => le_antisymm h₂ h₁, fun h => ⟨h.ge, h.le⟩⟩

private theorem omegaRealize_foldr_and (l : List (Formula α m n)) :
    (l.foldr and top).OmegaRealize w v V ↔ ∀ φ ∈ l, φ.OmegaRealize w v V := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private theorem omegaRealize_foldr_or (l : List (Formula α m n)) :
    (l.foldr or falsum).OmegaRealize w v V ↔ ∃ φ ∈ l, φ.OmegaRealize w v V := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp] theorem omegaRealize_iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iInf s φ).OmegaRealize w v V ↔ ∀ i ∈ s, (φ i).OmegaRealize w v V := by
  simp [iInf, omegaRealize_foldr_and]

@[simp] theorem omegaRealize_iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iSup s φ).OmegaRealize w v V ↔ ∃ i ∈ s, (φ i).OmegaRealize w v V := by
  simp [iSup, omegaRealize_foldr_or]

@[simp] theorem omegaRealize_first (x : Fin m) :
    (first x : Formula α m n).OmegaRealize w v V ↔ v x = 0 := by
  simp only [first, omegaRealize_all, omegaRealize_not, omegaRealize_lt, Fin.snoc_last,
    Fin.snoc_castSucc, not_lt]
  exact ⟨fun h => Nat.eq_zero_of_le_zero (h 0), fun h i => by omega⟩

@[simp] theorem omegaRealize_succ (x y : Fin m) :
    (succ x y : Formula α m n).OmegaRealize w v V ↔ v y = v x + 1 := by
  simp only [succ, omegaRealize_and, omegaRealize_lt, omegaRealize_all, omegaRealize_not,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun ⟨hxy, h⟩ => ?_, fun h => ⟨by omega, fun i ⟨h₁, h₂⟩ => by omega⟩⟩
  by_contra hne
  exact h (v x + 1) ⟨by omega, by omega⟩

@[simp] theorem omegaRealize_exSets {V : Fin 0 → Set ℕ} (φ : Formula α m n) :
    (exSets φ).OmegaRealize w v V ↔ ∃ W : Fin n → Set ℕ, φ.OmegaRealize w v W := by
  induction n with
  | zero => exact ⟨fun h => ⟨V, h⟩, fun ⟨W, h⟩ => Subsingleton.elim V W ▸ h⟩
  | succ n ih =>
    rw [exSets, ih]
    simp only [omegaRealize_exSet]
    exact ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩,
      fun ⟨W, h⟩ => ⟨Fin.init W, W (Fin.last n), by rwa [Fin.snoc_init_self]⟩⟩

end OmegaRealize

end Formula

/-- The ω-language defined by an `S1S` sentence `φ : Sentence α`. -/
@[expose] def Sentence.omegaLanguage {α : Type u} (φ : Sentence α) : ωLanguage α :=
  ⟨{w | φ.OmegaRealize w Fin.elim0 Fin.elim0}⟩

@[simp] theorem Sentence.mem_omegaLanguage {α : Type u} {φ : Sentence α} {w : ωSequence α} :
    w ∈ φ.omegaLanguage ↔ φ.OmegaRealize w Fin.elim0 Fin.elim0 :=
  Iff.rfl

/-- An ω-language is **`S1S`-definable** (`OmegaDefinable`) when it is the ω-language of some
`WordMSO.Sentence α`. -/
@[expose] def OmegaDefinable {α : Type u} (p : ωLanguage α) : Prop :=
  ∃ φ : Sentence α, φ.omegaLanguage = p

/-! #### Direction 1: `S1S ⇒ ω-regular` -/

namespace Formula

variable {α : Type u} {m n : ℕ}

/-- The ω-language of `φ : Formula α m n` over the extended alphabet `ExtLetter α m n`: the
extended ω-words in which every first-order variable `x` is marked at a unique position `v x : ℕ`
and whose underlying ω-word and encoded assignment satisfy `φ`. -/
@[expose] def omegaExtLanguage (φ : Formula α m n) : ωLanguage (ExtLetter α m n) :=
  ⟨{u | ∃ v : Fin m → ℕ, (∀ i x, (u i).vars x = true ↔ v x = i) ∧
    φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true})}⟩

theorem mem_omegaExtLanguage {φ : Formula α m n} {u : ωSequence (ExtLetter α m n)} :
    u ∈ φ.omegaExtLanguage ↔
      ∃ v : Fin m → ℕ, (∀ i x, (u i).vars x = true ↔ v x = i) ∧
        φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}) :=
  Iff.rfl

private def OmegaMarks (u : ωSequence (ExtLetter α m n)) (v : Fin m → ℕ) : Prop :=
  ∀ i x, (u i).vars x = true ↔ v x = i

private def OmegaValid (u : ωSequence (ExtLetter α m n)) : Prop :=
  ∃ v : Fin m → ℕ, OmegaMarks u v

private theorem OmegaMarks.unique {u : ωSequence (ExtLetter α m n)} {v v' : Fin m → ℕ}
    (hv : OmegaMarks u v) (hv' : OmegaMarks u v') : v = v' :=
  funext fun x => ((hv' (v x) x).1 ((hv (v x) x).2 rfl)).symm

private theorem omegaValid_iff (u : ωSequence (ExtLetter α m n)) :
    OmegaValid u ↔ ∀ x : Fin m, ∃! i : ℕ, (u i).vars x = true := by
  constructor
  · rintro ⟨v, hv⟩ x
    exact ⟨v x, (hv _ x).2 rfl, fun i hi => ((hv i x).1 hi).symm⟩
  · intro h
    choose v hv huniq using h
    exact ⟨v, fun i x => ⟨fun hi => (huniq x i hi).symm, fun hi => hi ▸ hv x⟩⟩

private theorem isRegular_omegaValid :
    (⟨{u : ωSequence (ExtLetter α m n) | OmegaValid u}⟩ :
      ωLanguage (ExtLetter α m n)).IsRegular := by
  have heq : (⟨{u : ωSequence (ExtLetter α m n) | OmegaValid u}⟩ :
      ωLanguage (ExtLetter α m n)) =
      ⟨{u | ∀ x : Fin m, ∃! i : ℕ, (u i).vars x = true}⟩ :=
    ωLanguage.mem_ext fun u => omegaValid_iff u
  rw [heq]
  exact ωLanguage.isRegular_setOf_forall_index fun x =>
    ωLanguage.isRegular_setOf_existsUnique fun e : ExtLetter α m n => e.vars x = true

private theorem omegaExt_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ ⟨{u | ∀ i, (u i).vars x = true → (u i).letter = a}⟩ := by
  apply ωLanguage.mem_ext
  intro u
  rw [mem_omegaExtLanguage, ωLanguage.mem_inf]
  change (∃ v : Fin m → ℕ, OmegaMarks u v ∧ (u (v x)).letter = a) ↔
    OmegaValid u ∧ ∀ i, (u i).vars x = true → (u i).letter = a
  constructor
  · rintro ⟨v, hv, ha⟩
    exact ⟨⟨v, hv⟩, fun i hi => (hv i x).1 hi ▸ ha⟩
  · rintro ⟨⟨v, hv⟩, ha⟩
    exact ⟨v, hv, ha (v x) ((hv _ x).2 rfl)⟩

private theorem omegaExt_lt (x y : Fin m) :
    (lt x y : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓
        ⟨{u | ∃ i j : ℕ, i < j ∧ (u i).vars x = true ∧ (u j).vars y = true}⟩ := by
  apply ωLanguage.mem_ext
  intro u
  rw [mem_omegaExtLanguage, ωLanguage.mem_inf]
  change (∃ v : Fin m → ℕ, OmegaMarks u v ∧ v x < v y) ↔
    OmegaValid u ∧ ∃ i j : ℕ, i < j ∧ (u i).vars x = true ∧ (u j).vars y = true
  constructor
  · rintro ⟨v, hv, hlt⟩
    exact ⟨⟨v, hv⟩, v x, v y, hlt, (hv _ x).2 rfl, (hv _ y).2 rfl⟩
  · rintro ⟨⟨v, hv⟩, i, j, hij, hi, hj⟩
    refine ⟨v, hv, ?_⟩
    rwa [(hv i x).1 hi, (hv j y).1 hj]

private theorem omegaExt_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ ⟨{u | ∀ i, (u i).vars x = true → (u i).sets X = true}⟩ := by
  apply ωLanguage.mem_ext
  intro u
  rw [mem_omegaExtLanguage, ωLanguage.mem_inf]
  change (∃ v : Fin m → ℕ, OmegaMarks u v ∧ (u (v x)).sets X = true) ↔
    OmegaValid u ∧ ∀ i, (u i).vars x = true → (u i).sets X = true
  constructor
  · rintro ⟨v, hv, hX⟩
    exact ⟨⟨v, hv⟩, fun i hi => (hv i x).1 hi ▸ hX⟩
  · rintro ⟨⟨v, hv⟩, hX⟩
    exact ⟨v, hv, hX (v x) ((hv _ x).2 rfl)⟩

private theorem omegaExt_falsum : (falsum : Formula α m n).omegaExtLanguage = ⊥ := by
  apply ωLanguage.mem_ext
  intro u
  simp [mem_omegaExtLanguage]

private theorem omegaExt_imp (φ ψ : Formula α m n) :
    (imp φ ψ).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ (φ.omegaExtLanguageᶜ ⊔ ψ.omegaExtLanguage) := by
  classical
  apply ωLanguage.mem_ext
  intro u
  rw [mem_omegaExtLanguage, ωLanguage.mem_inf, ωLanguage.mem_sup, ωLanguage.mem_compl,
    mem_omegaExtLanguage, mem_omegaExtLanguage]
  change (∃ v, OmegaMarks u v ∧
      (φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}) →
        ψ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}))) ↔
    OmegaValid u ∧
      ((¬ ∃ v, OmegaMarks u v ∧
          φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true})) ∨
        ∃ v, OmegaMarks u v ∧
          ψ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}))
  constructor
  · rintro ⟨v, hv, himp⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    by_cases hφ : ∃ v', OmegaMarks u v' ∧
        φ.OmegaRealize (u.map ExtLetter.letter) v' (fun X => {i | (u i).sets X = true})
    · obtain ⟨v', hv', hφ'⟩ := hφ
      exact Or.inr ⟨v, hv, himp ((OmegaMarks.unique hv hv').symm ▸ hφ')⟩
    · exact Or.inl hφ
  · rintro ⟨⟨v, hv⟩, hnot | ⟨v', hv', hψ⟩⟩
    · exact ⟨v, hv, fun hφ => absurd ⟨v, hv, hφ⟩ hnot⟩
    · exact ⟨v, hv, fun _ => (OmegaMarks.unique hv hv').symm ▸ hψ⟩

private theorem omegaExt_ex (φ : Formula α (m + 1) n) :
    (ex φ).omegaExtLanguage = φ.omegaExtLanguage.map ExtLetter.dropVar := by
  classical
  apply ωLanguage.mem_ext
  intro u'
  rw [mem_omegaExtLanguage, ωLanguage.mem_def, ωLanguage.map_def]
  simp only [Set.mem_image, ← ωLanguage.mem_def, mem_omegaExtLanguage, omegaRealize_ex]
  constructor
  · rintro ⟨v, hv, j, hφ⟩
    let u : ωSequence (ExtLetter α (m + 1) n) :=
      ⟨fun i => ⟨(u' i).letter, Fin.snoc (u' i).vars (decide (i = j)), (u' i).sets⟩⟩
    have hu : ∀ i, u i = ⟨(u' i).letter, Fin.snoc (u' i).vars (decide (i = j)), (u' i).sets⟩ :=
      fun _ => rfl
    have hmap : u.map ExtLetter.dropVar = u' := by
      ext i
      rw [ωSequence.get_map, hu]
      simp [ExtLetter.dropVar, Fin.init_snoc]
    have hlet : u.map ExtLetter.letter = u'.map ExtLetter.letter := by
      ext i
      rfl
    refine ⟨u, ⟨Fin.snoc v j, fun i x => ?_, ?_⟩, hmap⟩
    · rw [hu]
      refine Fin.lastCases ?_ (fun x => ?_) x
      · simp [eq_comm]
      · simpa only [Fin.snoc_castSucc] using hv i x
    · rw [hlet]
      exact hφ
  · rintro ⟨u, ⟨v, hv, hφ⟩, rfl⟩
    refine ⟨Fin.init v, fun i x => hv i x.castSucc, v (Fin.last m), ?_⟩
    have hlet : (u.map ExtLetter.dropVar).map ExtLetter.letter = u.map ExtLetter.letter := by
      ext i
      rfl
    rw [hlet, Fin.snoc_init_self]
    exact hφ

private theorem omegaExt_exSet (φ : Formula α m (n + 1)) :
    (exSet φ).omegaExtLanguage = φ.omegaExtLanguage.map ExtLetter.dropSet := by
  classical
  apply ωLanguage.mem_ext
  intro u'
  rw [mem_omegaExtLanguage, ωLanguage.mem_def, ωLanguage.map_def]
  simp only [Set.mem_image, ← ωLanguage.mem_def, mem_omegaExtLanguage, omegaRealize_exSet]
  constructor
  · rintro ⟨v, hv, S, hφ⟩
    let u : ωSequence (ExtLetter α m (n + 1)) :=
      ⟨fun i => ⟨(u' i).letter, (u' i).vars, Fin.snoc (u' i).sets (decide (i ∈ S))⟩⟩
    have hu : ∀ i, u i = ⟨(u' i).letter, (u' i).vars, Fin.snoc (u' i).sets (decide (i ∈ S))⟩ :=
      fun _ => rfl
    have hmap : u.map ExtLetter.dropSet = u' := by
      ext i
      rw [ωSequence.get_map, hu]
      simp [ExtLetter.dropSet, Fin.init_snoc]
    have hlet : u.map ExtLetter.letter = u'.map ExtLetter.letter := by
      ext i
      rfl
    refine ⟨u, ⟨v, hv, ?_⟩, hmap⟩
    rw [hlet]
    have hsets : (fun X : Fin (n + 1) => {i | (u i).sets X = true}) =
        Fin.snoc (fun X : Fin n => {i | (u' i).sets X = true}) S := by
      funext X
      refine Fin.lastCases ?_ (fun X => ?_) X
      · simp only [Fin.snoc_last]
        ext i
        simp [u]
      · simp only [Fin.snoc_castSucc]
        ext i
        simp [u]
    rwa [hsets]
  · rintro ⟨u, ⟨v, hv, hφ⟩, rfl⟩
    refine ⟨v, hv, {i | (u i).sets (Fin.last n) = true}, ?_⟩
    have hlet : (u.map ExtLetter.dropSet).map ExtLetter.letter = u.map ExtLetter.letter := by
      ext i
      rfl
    rw [hlet]
    have hsets : Fin.snoc (fun X : Fin n => {i | (u.map ExtLetter.dropSet i).sets X = true})
        {i | (u i).sets (Fin.last n) = true} =
        fun X : Fin (n + 1) => {i | (u i).sets X = true} := by
      funext X
      refine Fin.lastCases ?_ (fun X => ?_) X
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
        rfl
    rwa [hsets]

/-- **`S1S ⇒ ω-regular`, with free variables.** The extended-alphabet ω-language of any MSO formula
over any alphabet `α : Type u` is ω-regular [Buchi1962], [Thomas1997]. -/
theorem isRegular_omegaExtLanguage {α : Type u} :
    ∀ {m n : ℕ} (φ : Formula α m n), φ.omegaExtLanguage.IsRegular
  | _, _, .letter a x => by
    rw [omegaExt_letter]
    exact isRegular_omegaValid.inf (ωLanguage.isRegular_setOf_forall fun e : ExtLetter α _ _ =>
      e.vars x = true → e.letter = a)
  | _, _, .lt x y => by
    rw [omegaExt_lt]
    exact isRegular_omegaValid.inf (ωLanguage.isRegular_setOf_exists_lt
      (fun e : ExtLetter α _ _ => e.vars x = true)
      (fun e : ExtLetter α _ _ => e.vars y = true))
  | _, _, .mem x X => by
    rw [omegaExt_mem]
    exact isRegular_omegaValid.inf (ωLanguage.isRegular_setOf_forall fun e : ExtLetter α _ _ =>
      e.vars x = true → e.sets X = true)
  | _, _, .falsum => by
    rw [omegaExt_falsum]
    exact ωLanguage.IsRegular.bot
  | _, _, .imp φ ψ => by
    rw [omegaExt_imp]
    exact isRegular_omegaValid.inf
      ((isRegular_omegaExtLanguage φ).compl_kv.sup (isRegular_omegaExtLanguage ψ))
  | _, _, .ex φ => by
    rw [omegaExt_ex]
    exact (isRegular_omegaExtLanguage φ).map ExtLetter.dropVar
  | _, _, .exSet φ => by
    rw [omegaExt_exSet]
    exact (isRegular_omegaExtLanguage φ).map ExtLetter.dropSet

end Formula

private theorem Sentence.omegaLanguage_eq_map {α : Type u} (φ : Sentence α) :
    φ.omegaLanguage = φ.omegaExtLanguage.map ExtLetter.letter := by
  apply ωLanguage.mem_ext
  intro w
  rw [Sentence.mem_omegaLanguage, ωLanguage.mem_def, ωLanguage.map_def]
  simp only [Set.mem_image, ← ωLanguage.mem_def, Formula.mem_omegaExtLanguage]
  constructor
  · intro h
    let u : ωSequence (ExtLetter α 0 0) := ⟨fun i => ⟨w i, Fin.elim0, Fin.elim0⟩⟩
    have hlet : u.map ExtLetter.letter = w := by
      ext i
      rfl
    refine ⟨u, ⟨Fin.elim0, fun _ x => x.elim0, ?_⟩, hlet⟩
    rwa [hlet, Subsingleton.elim (fun X : Fin 0 => {i | (u i).sets X = true}) Fin.elim0]
  · rintro ⟨u, ⟨v, -, h⟩, rfl⟩
    rwa [Subsingleton.elim v Fin.elim0,
      Subsingleton.elim (fun X : Fin 0 => {i | (u i).sets X = true}) Fin.elim0] at h

/-- **`S1S ⇒ ω-regular`.** The ω-language of every `S1S` sentence over any alphabet `α : Type u` is
ω-regular [Buchi1962]. -/
theorem Sentence.isRegular_omegaLanguage {α : Type u} (φ : Sentence α) :
    φ.omegaLanguage.IsRegular :=
  Sentence.omegaLanguage_eq_map φ ▸ φ.isRegular_omegaExtLanguage.map ExtLetter.letter

/-- **`S1S`-definable ω-languages are ω-regular**, over any alphabet `α : Type u`. -/
theorem OmegaDefinable.isRegular {α : Type u} {p : ωLanguage α} (h : OmegaDefinable p) :
    p.IsRegular := by
  obtain ⟨φ, rfl⟩ := h
  exact φ.isRegular_omegaLanguage

/-! #### Direction 2: `ω-regular ⇒ S1S` and Büchi's theorem -/

section BuchiToS1S

open Formula

open Classical in
/-- The `S1S` sentence describing accepting runs of a finite nondeterministic Büchi automaton
`na : NA.Buchi σ α`. Existentially quantifying one monadic set variable `X_q` per state `q : σ`
(indexed via `Fintype.equivFin σ`), it asserts that the sets partition `ℕ` into a valid run:
* every position belongs to a unique `X_q`;
* position `0` belongs to `X_q` for some `q ∈ na.start`;
* whenever `y = x + 1`, `x ∈ X_q`, and `P_a(x)`, there is `q'` with `na.Tr q a q'` and `y ∈ X_{q'}`;
* for every `x`, there exists `y > x` in `X_q` for some `q ∈ na.accept`. -/
noncomputable def buchiSentence {σ α : Type*} [Fintype σ] [Fintype α]
    (na : NA.Buchi σ α) : Sentence α :=
  let k := Fintype.card σ
  let X : σ → Fin k := Fintype.equivFin σ
  let x0 : Fin 1 := Fin.last 0
  let y0 : Fin 2 := Fin.castSucc (Fin.last 0)
  let y1 : Fin 2 := Fin.last 1
  let cover : Formula α 0 k :=
    all (Formula.iSup (Finset.univ : Finset σ) fun q => mem x0 (X q))
  let disj : Formula α 0 k :=
    all (Formula.iInf (Finset.univ : Finset σ) fun q =>
      Formula.iInf ((Finset.univ : Finset σ).filter fun q' => q' ≠ q) fun q' =>
        not (and (mem x0 (X q)) (mem x0 (X q'))))
  let init : Formula α 0 k :=
    all (imp (first x0)
      (Formula.iSup ((Finset.univ : Finset σ).filter (· ∈ na.start)) fun q => mem x0 (X q)))
  let trans : Formula α 0 k :=
    all (all (imp (succ y0 y1)
      (Formula.iInf (Finset.univ : Finset σ) fun q =>
        Formula.iInf (Finset.univ : Finset α) fun a =>
          imp (and (mem y0 (X q)) (letter a y0))
            (Formula.iSup ((Finset.univ : Finset σ).filter (na.Tr q a ·)) fun q' =>
              mem y1 (X q')))))
  let acc : Formula α 0 k :=
    all (ex (and (lt y0 y1)
      (Formula.iSup ((Finset.univ : Finset σ).filter (· ∈ na.accept)) fun q => mem y1 (X q))))
  exSets (and cover (and disj (and init (and trans acc))))

/-- **`ω-regular ⇒ S1S`.** The sentence `buchiSentence na` defines `ωAcceptor.language na`. -/
theorem buchiSentence_omegaLanguage {σ α : Type*} [Fintype σ] [Fintype α]
    (na : NA.Buchi σ α) : (buchiSentence na).omegaLanguage = language na := by
  classical
  apply ωLanguage.mem_ext
  intro w
  rw [Sentence.mem_omegaLanguage, mem_language, Accepts]
  let X : σ → Fin (Fintype.card σ) := Fintype.equivFin σ
  have hX : ∀ q q' : σ, X q = X q' ↔ q = q' := fun q q' => (Fintype.equivFin σ).apply_eq_iff_eq
  simp only [buchiSentence, omegaRealize_exSets, omegaRealize_and, omegaRealize_all,
    omegaRealize_iSup, omegaRealize_iInf, omegaRealize_not, omegaRealize_imp, omegaRealize_first,
    omegaRealize_succ, omegaRealize_ex, omegaRealize_lt, omegaRealize_mem, omegaRealize_letter,
    Finset.mem_univ, Finset.mem_filter, true_and, true_implies, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨W, hcov, hdisj, hinit, htrans, hacc⟩
    choose ss hss using hcov
    have huniq : ∀ (i : ℕ) (q : σ), i ∈ W (X q) → q = ss i := fun i q hq => by
      by_contra hne
      exact hdisj i (ss i) q hne ⟨hss i, hq⟩
    refine ⟨⟨ss⟩, ⟨?_, fun i => ?_⟩, Filter.frequently_atTop.2 fun n => ?_⟩
    · change ss 0 ∈ na.start
      obtain ⟨q0, hq0_s, hq0_m⟩ := hinit 0 rfl
      exact huniq 0 q0 hq0_m ▸ hq0_s
    · change na.Tr (ss i) (w i) (ss (i + 1))
      obtain ⟨q', htr, hq'm⟩ := htrans i (i + 1) rfl (ss i) (w i) ⟨hss i, rfl⟩
      exact huniq (i + 1) q' hq'm ▸ htr
    · obtain ⟨j, hj_gt, q, hq_a, hq_m⟩ := hacc n
      refine ⟨j, by omega, ?_⟩
      change ss j ∈ na.accept
      exact huniq j q hq_m ▸ hq_a
  · rintro ⟨ss, ⟨hinit, htrans⟩, hinf⟩
    refine ⟨fun c => {i : ℕ | X (ss i) = c}, fun i => ⟨ss i, rfl⟩,
      fun i q q' hne ⟨h1, h2⟩ => hne (((hX _ _).1 h2).symm.trans ((hX _ _).1 h1)),
      fun i hi => ?_, fun i j hij q a ⟨hq, ha⟩ => ?_, fun i => ?_⟩
    · subst hi
      exact ⟨ss 0, hinit, rfl⟩
    · subst hij ha
      obtain rfl := (hX _ _).1 hq
      exact ⟨ss (i + 1), htrans i, rfl⟩
    · obtain ⟨j, hj, hj_acc⟩ := Filter.frequently_atTop.1 hinf (i + 1)
      exact ⟨j, by omega, ss j, hj_acc, rfl⟩

/-- **`ω-regular ⇒ S1S`.** Every ω-regular language over a finite alphabet `α : Type u` is
`S1S`-definable [Buchi1962]. -/
theorem omegaDefinable_of_isRegular {α : Type u} [Finite α] {p : ωLanguage α} (h : p.IsRegular) :
    OmegaDefinable p := by
  have := Fintype.ofFinite α
  obtain ⟨σ, hfin, na, rfl⟩ := h
  have := Fintype.ofFinite σ
  exact ⟨buchiSentence na, buchiSentence_omegaLanguage na⟩

/-- **Büchi's theorem (1962).** Over a finite alphabet `α : Type u`, an ω-language is
`S1S`-definable if and only if it is ω-regular (accepted by a finite nondeterministic Büchi
automaton) [Buchi1962], [Thomas1997]. -/
theorem omegaDefinable_iff_isRegular {α : Type u} [Finite α] {p : ωLanguage α} :
    OmegaDefinable p ↔ p.IsRegular :=
  ⟨OmegaDefinable.isRegular, omegaDefinable_of_isRegular⟩

end BuchiToS1S

/-! ### Part 3: Computable Büchi automata, Ramsey complementation, and `S1S` decidability -/

section ComputableEncodings

/-- Computable equivalence `ExtLetter α m n ≃ α × Fin (2 ^ m) × Fin (2 ^ n)`. -/
@[expose] def extLetterEquivFin (α : Type u) (m n : ℕ) :
    ExtLetter α m n ≃ α × Fin (2 ^ m) × Fin (2 ^ n) where
  toFun e := (e.letter, BitString.equivFin m e.vars, BitString.equivFin n e.sets)
  invFun := fun (a, x, y) =>
    ⟨a, (BitString.equivFin m).symm x, (BitString.equivFin n).symm y⟩
  left_inv e := by
    cases e
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨a, x, y⟩
    simp only [Equiv.apply_symm_apply]

/-- Computable `Fintype` instance on `ExtLetter α m n` via `extLetterEquivFin`. -/
@[instance_reducible, expose] def extLetterFintype {α : Type u} [Fintype α] (m n : ℕ) :
    Fintype (ExtLetter α m n) :=
  Fintype.ofEquiv (α × Fin (2 ^ m) × Fin (2 ^ n)) (extLetterEquivFin α m n).symm

/-- Pair of `n × n` Boolean matrices representing reachability (`fst`) and reachability via an
accepting state (`snd`) in Büchi's transition-profile congruence. -/
abbrev BuchiProfile (n : ℕ) : Type :=
  (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)

/-- Computable equivalence `BuchiProfile n ≃ Fin (2 ^ (n * n) * 2 ^ (n * n))`. -/
@[expose] def buchiProfileEquivFin (n : ℕ) :
    BuchiProfile n ≃ Fin (2 ^ (n * n) * 2 ^ (n * n)) :=
  let matEquiv : (Fin n → Fin n → Bool) ≃ Fin (2 ^ (n * n)) :=
    (Equiv.curry (Fin n) (Fin n) Bool).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans (BitString.equivFin (n * n)))
  (Equiv.prodCongr matEquiv matEquiv).trans finProdFinEquiv

end ComputableEncodings

namespace FinBuchi

variable {Symbol : Type u}

/-- Computable nonemptiness test for a `FinBuchi` over a finite alphabet `Symbol`, delegating
directly to `NA.Buchi.decideNonempty`. -/
@[expose] def isNonempty [Fintype Symbol] (A : FinBuchi Symbol) : Bool :=
  @NA.Buchi.decideNonempty (Fin A.numStates) Symbol _ _ _ A.toBuchi
    (fun s => inferInstanceAs (Decidable (A.start s = true)))
    (fun s => inferInstanceAs (Decidable (A.accept s = true)))
    (fun s a t => inferInstanceAs (Decidable (A.step s a t = true)))

/-- Soundness and completeness of `FinBuchi.isNonempty`. -/
theorem isNonempty_eq_true_iff [Fintype Symbol] (A : FinBuchi Symbol) :
    A.isNonempty = true ↔ (language A.toBuchi).toSet.Nonempty :=
  @NA.Buchi.decideNonempty_eq_true_iff (Fin A.numStates) Symbol _ _ _ A.toBuchi
    (fun s => inferInstanceAs (Decidable (A.start s = true)))
    (fun s => inferInstanceAs (Decidable (A.accept s = true)))
    (fun s a t => inferInstanceAs (Decidable (A.step s a t = true)))

/-- Computable disjoint union of two `FinBuchi` automata. -/
@[expose] def union (A B : FinBuchi Symbol) : FinBuchi Symbol where
  numStates := A.numStates + B.numStates
  start s := match finSumFinEquiv.symm s with
    | .inl s₁ => A.start s₁
    | .inr s₂ => B.start s₂
  accept s := match finSumFinEquiv.symm s with
    | .inl s₁ => A.accept s₁
    | .inr s₂ => B.accept s₂
  step s a t := match finSumFinEquiv.symm s, finSumFinEquiv.symm t with
    | .inl s₁, .inl t₁ => A.step s₁ a t₁
    | .inr s₂, .inr t₂ => B.step s₂ a t₂
    | _, _ => false

private theorem mem_language_of_embed {A B : FinBuchi Symbol}
    (f : Fin A.numStates → Fin B.numStates) (h0 : ∀ s, B.start (f s) = A.start s)
    (ht : ∀ s a t, B.step (f s) a (f t) = A.step s a t) (ha : ∀ s, B.accept (f s) = A.accept s)
    {w : ωSequence Symbol} (hw : w ∈ language A.toBuchi) : w ∈ language B.toBuchi := by
  obtain ⟨ss, ⟨hinit, htr⟩, hinf⟩ := hw
  refine ⟨ss.map f, ⟨?_, fun k => ?_⟩, hinf.mono fun k hk => ?_⟩
  · change B.start (f (ss 0)) = true
    rw [h0]
    exact hinit
  · change B.step (f (ss k)) (w k) (f (ss (k + 1))) = true
    rw [ht]
    exact htr k
  · change B.accept (f (ss k)) = true
    rw [ha]
    exact hk

private theorem mem_left_of_union_run {A B : FinBuchi Symbol} {w : ωSequence Symbol}
    {ss : ωSequence (Fin (A.numStates + B.numStates))}
    (hinit : (A.union B).start (ss 0) = true)
    (htr : ∀ k, (A.union B).step (ss k) (w k) (ss (k + 1)) = true)
    (hinf : ∃ᶠ k in Filter.atTop, (A.union B).accept (ss k) = true)
    {s₀ : Fin A.numStates} (h0 : finSumFinEquiv.symm (ss 0) = .inl s₀) :
    w ∈ language A.toBuchi := by
  have hleft : ∀ k, ∃ s, finSumFinEquiv.symm (ss k) = .inl s := fun k => by
    induction k with
    | zero => exact ⟨s₀, h0⟩
    | succ k ih =>
      obtain ⟨sk, hsk⟩ := ih
      have hstep := htr k
      dsimp only [union] at hstep
      rw [hsk] at hstep
      cases hk1 : finSumFinEquiv.symm (ss (k + 1)) with
      | inl tk => exact ⟨tk, rfl⟩
      | inr tk =>
        rw [hk1] at hstep
        exact Bool.noConfusion hstep
  choose ss₁ hss₁ using hleft
  refine ⟨⟨ss₁⟩, ⟨?_, fun k => ?_⟩, hinf.mono fun k hk => ?_⟩
  · dsimp only [union] at hinit
    rwa [hss₁ 0] at hinit
  · have hstep := htr k
    dsimp only [union] at hstep
    rwa [hss₁ k, hss₁ (k + 1)] at hstep
  · dsimp only [union] at hk
    rwa [hss₁ k] at hk

/-- `A.union B` accepts the union of the ω-languages of `A` and `B`. -/
theorem union_language_eq (A B : FinBuchi Symbol) :
    language (A.union B).toBuchi = language A.toBuchi ⊔ language B.toBuchi := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup]
  constructor
  · rintro ⟨ss₀, ⟨hinit, htr⟩, hinf⟩
    let ss : ωSequence (Fin (A.numStates + B.numStates)) := ⟨fun k => ss₀ k⟩
    change (A.union B).start (ss 0) = true at hinit
    change ∀ k, (A.union B).step (ss k) (w k) (ss (k + 1)) = true at htr
    change ∃ᶠ k in Filter.atTop, (A.union B).accept (ss k) = true at hinf
    cases h0 : finSumFinEquiv.symm (ss 0) with
    | inl s₀ => exact Or.inl (mem_left_of_union_run hinit htr hinf h0)
    | inr s₀ =>
      let sw : Fin (A.numStates + B.numStates) → Fin (B.numStates + A.numStates) :=
        fun s => finSumFinEquiv (Sum.swap (finSumFinEquiv.symm s))
      refine Or.inr (mem_left_of_union_run (ss := ss.map sw) ?_ (fun k => ?_)
        (hinf.mono fun k hk => ?_) (s₀ := s₀) ?_)
      · dsimp only [union] at hinit ⊢
        simp only [ωSequence.get_map, sw, Equiv.symm_apply_apply, h0, Sum.swap_inr]
        rwa [h0] at hinit
      · have hstep := htr k
        dsimp only [union] at hstep ⊢
        simp only [ωSequence.get_map, sw, Equiv.symm_apply_apply]
        cases h1 : finSumFinEquiv.symm (ss k) <;> cases h2 : finSumFinEquiv.symm (ss (k + 1)) <;>
          simp_all
      · dsimp only [union] at hk ⊢
        simp only [ωSequence.get_map, sw, Equiv.symm_apply_apply]
        cases h1 : finSumFinEquiv.symm (ss k) <;> simp_all
      · simp [sw, h0]
  · rintro (h | h)
    · exact mem_language_of_embed (fun s => finSumFinEquiv (.inl s))
        (fun s => by simp [union]) (fun s a t => by simp [union]) (fun s => by simp [union]) h
    · exact mem_language_of_embed (fun s => finSumFinEquiv (.inr s))
        (fun s => by simp [union]) (fun s a t => by simp [union]) (fun s => by simp [union]) h

/-- Computable 2-flag product intersection of two `FinBuchi` automata. -/
@[expose] def inter (A B : FinBuchi Symbol) : FinBuchi Symbol :=
  let eqv : (Fin A.numStates × Fin B.numStates) × Bool ≃
      Fin ((A.numStates * B.numStates) * 2) :=
    (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv
  { numStates := (A.numStates * B.numStates) * 2
    start s :=
      let ((s₁, s₂), flag) := eqv.symm s
      A.start s₁ && B.start s₂ && !flag
    accept s :=
      let ((s₁, _), flag) := eqv.symm s
      !flag && A.accept s₁
    step s a t :=
      let ((s₁, s₂), flag) := eqv.symm s
      let ((t₁, t₂), flag') := eqv.symm t
      let nextFlag := if flag then !B.accept s₂ else A.accept s₁
      A.step s₁ a t₁ && B.step s₂ a t₂ && (flag' == nextFlag) }

private theorem inter_mem_of_run (A B : FinBuchi Symbol) {w : ωSequence Symbol}
    (hw : w ∈ language (A.inter B).toBuchi) :
    w ∈ language A.toBuchi ∧ w ∈ language B.toBuchi := by
  let eqv : (Fin A.numStates × Fin B.numStates) × Bool ≃
      Fin ((A.numStates * B.numStates) * 2) :=
    (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv
  rcases hw with ⟨ss, ⟨hinit, htr⟩, hinf⟩
  let s₁ : ωSequence (Fin A.numStates) := ⟨fun k => (eqv.symm (ss k)).1.1⟩
  let s₂ : ωSequence (Fin B.numStates) := ⟨fun k => (eqv.symm (ss k)).1.2⟩
  let fl : ℕ → Bool := fun k => (eqv.symm (ss k)).2
  have hinit' : A.start (s₁ 0) = true ∧ B.start (s₂ 0) = true ∧ fl 0 = false := by
    change (A.start (s₁ 0) && B.start (s₂ 0) && !fl 0) = true at hinit
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit
    exact ⟨hinit.1.1, hinit.1.2, hinit.2⟩
  have htr' : ∀ k, A.step (s₁ k) (w k) (s₁ (k + 1)) = true ∧
      B.step (s₂ k) (w k) (s₂ (k + 1)) = true ∧
      fl (k + 1) = (if fl k then !B.accept (s₂ k) else A.accept (s₁ k)) := fun k => by
    have hk := htr k
    change (A.step (s₁ k) (w k) (s₁ (k + 1)) && B.step (s₂ k) (w k) (s₂ (k + 1)) &&
      (fl (k + 1) == (if fl k then !B.accept (s₂ k) else A.accept (s₁ k)))) = true at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨hk.1.1, hk.1.2, hk.2⟩
  have hinf' : ∃ᶠ k in Filter.atTop, fl k = false ∧ A.accept (s₁ k) = true := hinf.mono fun k hk =>
    by
      change (!fl k && A.accept (s₁ k)) = true at hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      exact hk
  refine ⟨⟨s₁, ⟨hinit'.1, fun k => (htr' k).1⟩, hinf'.mono fun k hk => hk.2⟩,
    ⟨s₂, ⟨hinit'.2.1, fun k => (htr' k).2.1⟩, Filter.frequently_atTop.2 fun N => ?_⟩⟩
  obtain ⟨k₁, hk₁_ge, hfl₁, hacc₁⟩ := Filter.frequently_atTop.1 hinf' N
  have hfl_next : fl (k₁ + 1) = true := by
    rw [(htr' k₁).2.2, hfl₁]
    simpa using hacc₁
  obtain ⟨k₂, hk₂_ge, hfl₂, -⟩ := Filter.frequently_atTop.1 hinf' (k₁ + 1)
  have hex : ∃ d, fl (k₁ + 1 + d) = false := ⟨k₂ - (k₁ + 1), by
    have : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
    rwa [this]⟩
  classical
  let d := Nat.find hex
  have hd_f : fl (k₁ + 1 + d) = false := Nat.find_spec hex
  cases hd0 : d with
  | zero =>
    rw [hd0, add_zero] at hd_f
    exact Bool.noConfusion (hfl_next.symm.trans hd_f)
  | succ d' =>
    have hd'_t : fl (k₁ + 1 + d') = true := by
      have hne : fl (k₁ + 1 + d') ≠ false := Nat.find_min hex (by omega)
      cases h : fl (k₁ + 1 + d') <;> simp_all
    have hstep := (htr' (k₁ + 1 + d')).2.2
    rw [hd'_t, show k₁ + 1 + d' + 1 = k₁ + 1 + d by omega, hd_f] at hstep
    simp only [↓reduceIte] at hstep
    refine ⟨k₁ + 1 + d', by omega, ?_⟩
    change B.accept (s₂ (k₁ + 1 + d')) = true
    cases h : B.accept (s₂ (k₁ + 1 + d'))
    · rw [h] at hstep
      exact Bool.noConfusion hstep
    · rfl

private theorem inter_flag_frequently_accept (p q : ℕ → Bool)
    (hp : ∃ᶠ k in Filter.atTop, p k = true) (hq : ∃ᶠ k in Filter.atTop, q k = true) :
    let fl : ℕ → Bool := Nat.rec false fun k prev => if prev then !q k else p k
    ∃ᶠ k in Filter.atTop, fl k = false ∧ p k = true := by
  intro fl
  have hflS : ∀ k, fl (k + 1) = if fl k then !q k else p k := fun _ => rfl
  rw [Filter.frequently_atTop]
  intro N
  have hreach_false : ∃ m ≥ N, fl m = false := by
    cases hN : fl N with
    | false => exact ⟨N, le_rfl, hN⟩
    | true =>
      obtain ⟨j, hj_ge, hj_acc⟩ := Filter.frequently_atTop.1 hq N
      by_cases hex : ∃ m, N ≤ m ∧ m ≤ j ∧ fl m = false
      · obtain ⟨m, hm1, -, hm3⟩ := hex
        exact ⟨m, hm1, hm3⟩
      · have hj_t : fl j = true := by
          cases h : fl j with
          | false => exact absurd ⟨j, hj_ge, le_rfl, h⟩ hex
          | true => rfl
        refine ⟨j + 1, by omega, ?_⟩
        rw [hflS j, hj_t]
        simp [hj_acc]
  obtain ⟨m, hm_ge, hm_f⟩ := hreach_false
  obtain ⟨r, hr_ge, hr_acc⟩ := Filter.frequently_atTop.1 hp m
  have hex : ∃ d, p (m + d) = true := ⟨r - m, by
    have : m + (r - m) = r := by omega
    rwa [this]⟩
  classical
  let d := Nat.find hex
  have hd_acc : p (m + d) = true := Nat.find_spec hex
  have hd_fl : ∀ j ≤ d, fl (m + j) = false := by
    intro j hj
    induction j with
    | zero => simpa using hm_f
    | succ j ih =>
      have hprev := ih (by omega)
      have hnot : p (m + j) ≠ true := Nat.find_min hex (by omega)
      have hfalse : p (m + j) = false := by
        cases h : p (m + j) <;> simp_all
      rw [← Nat.add_assoc, hflS (m + j), hprev, hfalse]
      rfl
  exact ⟨m + d, by omega, hd_fl d le_rfl, hd_acc⟩

private theorem inter_run_of_mem (A B : FinBuchi Symbol) {w : ωSequence Symbol}
    (hw : w ∈ language A.toBuchi ∧ w ∈ language B.toBuchi) :
    w ∈ language (A.inter B).toBuchi := by
  let eqv : (Fin A.numStates × Fin B.numStates) × Bool ≃
      Fin ((A.numStates * B.numStates) * 2) :=
    (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv
  rcases hw with ⟨⟨s₁, ⟨hinit₁, htr₁⟩, hinf₁⟩, ⟨s₂, ⟨hinit₂, htr₂⟩, hinf₂⟩⟩
  let fl : ℕ → Bool :=
    Nat.rec false fun k prev => if prev then !B.accept (s₂ k) else A.accept (s₁ k)
  let ss : ωSequence (Fin ((A.numStates * B.numStates) * 2)) :=
    ⟨fun k => eqv ((s₁ k, s₂ k), fl k)⟩
  have hss : ∀ k, eqv.symm (ss k) = ((s₁ k, s₂ k), fl k) := fun k => eqv.symm_apply_apply _
  refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
  · change (A.start (eqv.symm (ss 0)).1.1 && B.start (eqv.symm (ss 0)).1.2 &&
      !(eqv.symm (ss 0)).2) = true
    rw [hss 0]
    have h1 : A.start (s₁ 0) = true := hinit₁
    have h2 : B.start (s₂ 0) = true := hinit₂
    simp [fl, h1, h2]
  · intro k
    change (A.step (eqv.symm (ss k)).1.1 (w k) (eqv.symm (ss (k + 1))).1.1 &&
      B.step (eqv.symm (ss k)).1.2 (w k) (eqv.symm (ss (k + 1))).1.2 &&
      ((eqv.symm (ss (k + 1))).2 ==
        (if (eqv.symm (ss k)).2 then !B.accept (eqv.symm (ss k)).1.2
         else A.accept (eqv.symm (ss k)).1.1))) = true
    rw [hss k, hss (k + 1)]
    have h1 : A.step (s₁ k) (w k) (s₁ (k + 1)) = true := htr₁ k
    have h2 : B.step (s₂ k) (w k) (s₂ (k + 1)) = true := htr₂ k
    simp [fl, h1, h2]
  · refine (inter_flag_frequently_accept (fun k => A.accept (s₁ k)) (fun k => B.accept (s₂ k))
      hinf₁ hinf₂).mono fun k ⟨hfl, hacc⟩ => ?_
    change (!(eqv.symm (ss k)).2 && A.accept (eqv.symm (ss k)).1.1) = true
    simp [hss k, fl, hfl, hacc]

/-- `A.inter B` accepts the intersection of the ω-languages of `A` and `B`. -/
theorem inter_language_eq (A B : FinBuchi Symbol) :
    language (A.inter B).toBuchi = language A.toBuchi ⊓ language B.toBuchi :=
  ωLanguage.mem_ext fun _ => by
    rw [ωLanguage.mem_inf]
    exact ⟨inter_mem_of_run A B, inter_run_of_mem A B⟩

private theorem language_eq_map_of_step {Symbol' : Type u} (A : FinBuchi Symbol)
    (step' : Fin A.numStates → Symbol' → Fin A.numStates → Bool) (f : Symbol → Symbol')
    (htr : ∀ s b t, step' s b t = true ↔ ∃ a, f a = b ∧ A.step s a t = true) :
    language (FinBuchi.mk A.numStates A.start A.accept step').toBuchi =
      (language A.toBuchi).map f := by
  rw [← NA.Buchi.map_language_eq f A.toBuchi]
  apply ωLanguage.mem_ext
  intro w
  simp only [mem_language, Accepts, toBuchi, NA.Buchi.map]
  exact exists_congr fun ss =>
    and_congr ⟨fun ⟨h0, ht⟩ => ⟨h0, fun k => (htr _ _ _).1 (ht k)⟩,
      fun ⟨h0, ht⟩ => ⟨h0, fun k => (htr _ _ _).2 (ht k)⟩⟩ Iff.rfl

private theorem language_eq_map_of_boolLift {Symbol' : Type u} (A : FinBuchi Symbol)
    (f : Symbol → Symbol') (lift : Symbol' → Bool → Symbol) (bitOf : Symbol → Bool)
    (hlift : ∀ b bit, f (lift b bit) = b) (hret : ∀ a, lift (f a) (bitOf a) = a) :
    language (FinBuchi.mk A.numStates A.start A.accept
      (fun s b t => A.step s (lift b false) t || A.step s (lift b true) t)).toBuchi =
      (language A.toBuchi).map f := by
  refine language_eq_map_of_step A _ f fun s b t => ?_
  rw [Bool.or_eq_true]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨lift b false, hlift b false, h⟩
    · exact ⟨lift b true, hlift b true, h⟩
  · rintro ⟨a, rfl, ha⟩
    have h := hret a
    cases hb : bitOf a
    · rw [hb] at h
      exact Or.inl (by rwa [h])
    · rw [hb] at h
      exact Or.inr (by rwa [h])

/-- Computable `O(2)` projection forgetting the last first-order variable bit. -/
@[expose] def projVar {α : Type u} {m n : ℕ} (A : FinBuchi (ExtLetter α (m + 1) n)) :
    FinBuchi (ExtLetter α m n) where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s e t :=
    A.step s ⟨e.letter, Fin.snoc e.vars false, e.sets⟩ t ||
    A.step s ⟨e.letter, Fin.snoc e.vars true, e.sets⟩ t

private theorem projVar_language_eq {α : Type u} {m n : ℕ}
    (A : FinBuchi (ExtLetter α (m + 1) n)) :
    language A.projVar.toBuchi = (language A.toBuchi).map ExtLetter.dropVar :=
  language_eq_map_of_boolLift A ExtLetter.dropVar
    (fun e bit => ⟨e.letter, Fin.snoc e.vars bit, e.sets⟩) (fun a => a.vars (Fin.last m))
    (fun ⟨_, _, _⟩ _ => by simp [ExtLetter.dropVar, Fin.init_snoc])
    (fun ⟨_, _, _⟩ => by simp [ExtLetter.dropVar, Fin.snoc_init_self])

/-- Computable `O(2)` projection forgetting the last monadic set variable bit. -/
@[expose] def projSet {α : Type u} {m n : ℕ} (A : FinBuchi (ExtLetter α m (n + 1))) :
    FinBuchi (ExtLetter α m n) where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s e t :=
    A.step s ⟨e.letter, e.vars, Fin.snoc e.sets false⟩ t ||
    A.step s ⟨e.letter, e.vars, Fin.snoc e.sets true⟩ t

private theorem projSet_language_eq {α : Type u} {m n : ℕ}
    (A : FinBuchi (ExtLetter α m (n + 1))) :
    language A.projSet.toBuchi = (language A.toBuchi).map ExtLetter.dropSet :=
  language_eq_map_of_boolLift A ExtLetter.dropSet
    (fun e bit => ⟨e.letter, e.vars, Fin.snoc e.sets bit⟩) (fun a => a.sets (Fin.last n))
    (fun ⟨_, _, _⟩ _ => by simp [ExtLetter.dropSet, Fin.init_snoc])
    (fun ⟨_, _, _⟩ => by simp [ExtLetter.dropSet, Fin.snoc_init_self])

/-- Computable `O(1)` stripping of empty variable tuples from `ExtLetter α 0 0` to `α`. -/
@[expose] def unext {α : Type u} (A : FinBuchi (ExtLetter α 0 0)) : FinBuchi α where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s a t := A.step s ⟨a, Fin.elim0, Fin.elim0⟩ t

private theorem unext_language_eq {α : Type u} (A : FinBuchi (ExtLetter α 0 0)) :
    language A.unext.toBuchi = (language A.toBuchi).map ExtLetter.letter :=
  language_eq_map_of_step A _ ExtLetter.letter fun s a t =>
    ⟨fun h => ⟨⟨a, Fin.elim0, Fin.elim0⟩, rfl, h⟩, fun ⟨⟨_, vs, ss⟩, rfl, he⟩ => by
      cases Subsingleton.elim vs Fin.elim0
      cases Subsingleton.elim ss Fin.elim0
      exact he⟩

/-! #### Computable Büchi complementation via transition-matrix congruence and infinite Ramsey -/

/-- Identity Büchi transition profile (empty word `[]`). -/
@[expose] def profOne (A : FinBuchi Symbol) : BuchiProfile A.numStates :=
  (fun s t => decide (s = t), fun s t => decide (s = t ∧ A.accept s = true))

/-- Single-letter Büchi transition profile (`[a]`). -/
@[expose] def profChar (A : FinBuchi Symbol) (a : Symbol) : BuchiProfile A.numStates :=
  (fun s t => A.step s a t, fun s t => A.step s a t && (A.accept s || A.accept t))

/-- Composition of two Büchi transition profiles. -/
@[expose] def profMul {n : ℕ} (P Q : BuchiProfile n) : BuchiProfile n :=
  (fun s t => decide (∃ r : Fin n, P.1 s r = true ∧ Q.1 r t = true),
   fun s t => decide (∃ r : Fin n,
     (P.2 s r = true ∧ Q.1 r t = true) ∨ (P.1 s r = true ∧ Q.2 r t = true)))

private def evalProfile (A : FinBuchi Symbol) (u : List Symbol) : BuchiProfile A.numStates :=
  u.foldl (fun P a => profMul P (A.profChar a)) A.profOne

private theorem profChar_spec (A : FinBuchi Symbol) (a : Symbol) :
    (∀ s t, (A.profChar a).1 s t = true ↔ [a] ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (A.profChar a).2 s t = true ↔
      [a] ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  refine ⟨fun s t => ?_, fun s t => ?_⟩
  · simp only [profChar, LTS.mem_pairLang, LTS.MTr.cons_iff, LTS.MTr.nil_iff, exists_eq_right]
    rfl
  · simp only [profChar, Bool.and_eq_true, Bool.or_eq_true, LTS.mem_pairViaLang]
    constructor
    · rintro ⟨hst, hs | ht⟩
      · exact ⟨s, hs, [], [a], LTS.MTr.refl, LTS.MTr.stepL hst LTS.MTr.refl, rfl⟩
      · exact ⟨t, ht, [a], [], LTS.MTr.stepL hst LTS.MTr.refl, LTS.MTr.refl, by simp⟩
    · rintro ⟨r, hr, u₁, u₂, h₁, h₂, heq⟩
      cases u₁ with
      | nil =>
        have hu₂ : u₂ = [a] := by simpa using heq
        subst hu₂
        have hsr : s = r := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 h₁
        subst hsr
        obtain ⟨u, htr, hut⟩ := LTS.MTr.cons_iff.1 h₂
        have hut' : u = t := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 hut
        subst hut'
        exact ⟨htr, Or.inl hr⟩
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hnil⟩ := heq
        have hxs : xs = [] := (List.append_eq_nil_iff.1 hnil).1
        have hu₂ : u₂ = [] := (List.append_eq_nil_iff.1 hnil).2
        subst hxs hu₂
        have hrt : r = t := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 h₂
        subst hrt
        obtain ⟨u, htr, hur⟩ := LTS.MTr.cons_iff.1 h₁
        have hur' : u = r := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 hur
        subst hur'
        exact ⟨htr, Or.inr hr⟩

private theorem profMul_char_spec (A : FinBuchi Symbol) {P : BuchiProfile A.numStates}
    {v : List Symbol}
    (hP1 : ∀ s t, P.1 s t = true ↔ v ∈ A.toBuchi.pairLang s t)
    (hP2 : ∀ s t, P.2 s t = true ↔ v ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) (a : Symbol) :
    (∀ s t, (profMul P (A.profChar a)).1 s t = true ↔ v ++ [a] ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (profMul P (A.profChar a)).2 s t = true ↔
      v ++ [a] ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  have ⟨hchar1, hchar2⟩ := A.profChar_spec a
  refine ⟨fun s t => ?_, fun s t => ?_⟩
  · simp only [profMul, decide_eq_true_eq, hP1, hchar1]
    exact ⟨fun ⟨r, h1, h2⟩ => LTS.pairLang_append h1 h2, fun h => LTS.pairLang_split h⟩
  · simp only [profMul, decide_eq_true_eq, hP1, hP2, hchar1, hchar2]
    constructor
    · rintro ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact LTS.pairViaLang_append_pairLang h1 h2
      · exact LTS.pairLang_append_pairViaLang h1 h2
    · exact LTS.pairViaLang_split

private theorem evalProfile_spec (A : FinBuchi Symbol) (u : List Symbol) :
    (∀ s t, (A.evalProfile u).1 s t = true ↔ u ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (A.evalProfile u).2 s t = true ↔ u ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  have hgen : ∀ (w v : List Symbol) (P : BuchiProfile A.numStates),
      ((∀ s t, P.1 s t = true ↔ v ∈ A.toBuchi.pairLang s t) ∧
       (∀ s t, P.2 s t = true ↔ v ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t)) →
      (∀ s t, (w.foldl (fun Q a => profMul Q (A.profChar a)) P).1 s t = true ↔
        v ++ w ∈ A.toBuchi.pairLang s t) ∧
      (∀ s t, (w.foldl (fun Q a => profMul Q (A.profChar a)) P).2 s t = true ↔
        v ++ w ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
    intro w
    induction w with
    | nil =>
      intro v P hP
      simpa using hP
    | cons a w ih =>
      intro v P ⟨hP1, hP2⟩
      simp only [List.foldl_cons]
      have h' := ih (v ++ [a]) (profMul P (A.profChar a)) (A.profMul_char_spec hP1 hP2 a)
      simpa [List.append_assoc] using h'
  have hone : (∀ s t, A.profOne.1 s t = true ↔ [] ∈ A.toBuchi.pairLang s t) ∧
      (∀ s t, A.profOne.2 s t = true ↔ [] ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
    refine ⟨fun s t => ?_, fun s t => ?_⟩
    · simp only [profOne, decide_eq_true_eq, LTS.mem_pairLang, LTS.MTr.nil_iff]
    · simp only [profOne, decide_eq_true_eq, LTS.mem_pairViaLang, List.append_eq_nil_iff]
      constructor
      · rintro ⟨rfl, hs⟩
        exact ⟨s, hs, [], [], LTS.MTr.refl, LTS.MTr.refl, rfl, rfl⟩
      · rintro ⟨r, hr, u₁, u₂, h₁, h₂, rfl, rfl⟩
        have h1 : s = r := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 h₁
        have h2 : r = t := (LTS.MTr.nil_iff A.toBuchi.toLTS _ _).1 h₂
        subst h1 h2
        exact ⟨rfl, hr⟩
  simpa [evalProfile] using hgen u [] A.profOne hone

private theorem evalProfile_append_singleton (A : FinBuchi Symbol) (u : List Symbol) (a : Symbol) :
    A.evalProfile (u ++ [a]) = profMul (A.evalProfile u) (A.profChar a) := by
  simp [evalProfile, List.foldl_append]

private theorem evalProfile_eq_iff_buchiCongruence (A : FinBuchi Symbol) (u v : List Symbol) :
    A.evalProfile u = A.evalProfile v ↔ A.toBuchi.BuchiCongruence.eq u v := by
  have hu := A.evalProfile_spec u
  have hv := A.evalProfile_spec v
  constructor
  · intro heq s t
    rw [← hu.1, ← hu.2, ← hv.1, ← hv.2, heq]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro hcong
    apply Prod.ext <;> funext s t <;> apply Bool.eq_iff_iff.2
    · rw [hu.1, hv.1]
      exact (hcong s t).1
    · rw [hu.2, hv.2]
      exact (hcong s t).2

/-- State-encoding equivalence for `FinBuchi.profileClass`. -/
@[expose] def profileClassStateEquiv (n : ℕ) :
    BuchiProfile n ⊕ (BuchiProfile n × Bool) ≃
      Fin (2 ^ (n * n) * 2 ^ (n * n) + 2 ^ (n * n) * 2 ^ (n * n) * 2) :=
  let eqP := buchiProfileEquivFin n
  (Equiv.sumCongr eqP ((Equiv.prodCongr eqP finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Computable `FinBuchi` accepting `L_P * (L_Q - 1)^ω`, where `L_R = {u | A.evalProfile u = R}`.
States encode `BuchiProfile n ⊕ (BuchiProfile n × Bool)`: left states accumulate the prefix `u`,
right states accumulate nonempty blocks `v` with `evalProfile v = Q`, and the unique accepting
state `inr (profOne, true)` is visited precisely at block boundaries. -/
@[expose] def profileClass (A : FinBuchi Symbol) (P Q : BuchiProfile A.numStates) :
    FinBuchi Symbol :=
  let eqv := profileClassStateEquiv A.numStates
  { numStates :=
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2
    start s := match eqv.symm s with
      | .inl R => decide (R = A.profOne)
      | .inr (R, b) => decide (P = A.profOne ∧ R = A.profOne ∧ b = true)
    accept s := match eqv.symm s with
      | .inr (R, b) => decide (R = A.profOne ∧ b = true)
      | .inl _ => false
    step s a t :=
      match eqv.symm s, eqv.symm t with
      | .inl R, .inl R' => decide (R' = profMul R (A.profChar a))
      | .inl R, .inr (R', b') =>
        decide (profMul R (A.profChar a) = P ∧ R' = A.profOne ∧ b' = true)
      | .inr (R, _), .inr (R', b') =>
        let next := profMul R (A.profChar a)
        decide ((R' = next ∧ b' = false) ∨ (next = Q ∧ R' = A.profOne ∧ b' = true))
      | .inr _, .inl _ => false }

private theorem profileClass_prefix_eval (A : FinBuchi Symbol) (P Q : BuchiProfile A.numStates)
    {w : ωSequence Symbol}
    {ss : ωSequence (Fin (2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2))}
    (hinit : (A.profileClass P Q).start (ss 0) = true)
    (htr : ∀ k, (A.profileClass P Q).step (ss k) (w k) (ss (k + 1)) = true) {k₀ : ℕ}
    (hk₀ : (profileClassStateEquiv A.numStates).symm (ss k₀) = .inr (A.profOne, true))
    (hmin : ∀ i < k₀, (profileClassStateEquiv A.numStates).symm (ss i) ≠ .inr (A.profOne, true)) :
    A.evalProfile (w.take k₀) = P := by
  have hpre_inl : ∀ i < k₀,
      ∃ R, (profileClassStateEquiv A.numStates).symm (ss i) = .inl R ∧
        R = A.evalProfile (w.take i) := by
    intro i hi
    induction i with
    | zero =>
      dsimp only [profileClass] at hinit
      cases h0 : (profileClassStateEquiv A.numStates).symm (ss 0) with
      | inl R =>
        rw [h0] at hinit
        simp only [decide_eq_true_eq] at hinit
        exact ⟨R, rfl, by simp [hinit, evalProfile, ωSequence.take]⟩
      | inr Rb =>
        rcases Rb with ⟨R, b⟩
        rw [h0] at hinit
        simp only [decide_eq_true_eq] at hinit
        exact absurd (by rw [h0, hinit.2.1, hinit.2.2]) (hmin 0 hi)
    | succ i ih =>
      obtain ⟨R, hRi, hReq⟩ := ih (by omega)
      have hstep := htr i
      dsimp only [profileClass] at hstep
      rw [hRi] at hstep
      cases hnext : (profileClassStateEquiv A.numStates).symm (ss (i + 1)) with
      | inl R' =>
        rw [hnext] at hstep
        simp only [decide_eq_true_eq] at hstep
        refine ⟨R', rfl, ?_⟩
        rw [ωSequence.take_succ', evalProfile_append_singleton, ← hReq, hstep]
      | inr Rb =>
        rcases Rb with ⟨R', b'⟩
        rw [hnext] at hstep
        simp only [decide_eq_true_eq] at hstep
        exact absurd (by rw [hnext, hstep.2.1, hstep.2.2]) (hmin (i + 1) hi)
  cases k₀ with
  | zero =>
    dsimp only [profileClass] at hinit
    rw [hk₀] at hinit
    simp only [decide_eq_true_eq] at hinit
    simp [evalProfile, ωSequence.take, hinit.1]
  | succ i =>
    obtain ⟨R, hRi, hReq⟩ := hpre_inl i (Nat.lt_succ_self i)
    have hstep := htr i
    dsimp only [profileClass] at hstep
    rw [hRi, hk₀] at hstep
    simp only [decide_eq_true_eq] at hstep
    rw [ωSequence.take_succ', evalProfile_append_singleton, ← hReq, hstep.1]

private theorem profileClass_next_visit (A : FinBuchi Symbol) (P Q : BuchiProfile A.numStates)
    {w : ωSequence Symbol}
    {ss : ωSequence (Fin (2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2))}
    (htr : ∀ k, (A.profileClass P Q).step (ss k) (w k) (ss (k + 1)) = true)
    (hinf' : ∃ᶠ k in Filter.atTop,
      (profileClassStateEquiv A.numStates).symm (ss k) = .inr (A.profOne, true))
    {a : ℕ} (hss_a : (profileClassStateEquiv A.numStates).symm (ss a) = .inr (A.profOne, true)) :
    ∃ b > a, (profileClassStateEquiv A.numStates).symm (ss b) = .inr (A.profOne, true) ∧
      A.evalProfile (w.extract a b) = Q := by
  have hinr_after : ∀ d,
      ∃ R b, (profileClassStateEquiv A.numStates).symm (ss (a + d)) = .inr (R, b) := fun d => by
    induction d with
    | zero => exact ⟨A.profOne, true, by simpa using hss_a⟩
    | succ d ih =>
      obtain ⟨R, b, hR⟩ := ih
      have hstep := htr (a + d)
      dsimp only [profileClass] at hstep
      rw [hR] at hstep
      cases hnext : (profileClassStateEquiv A.numStates).symm (ss (a + d + 1)) with
      | inl _ =>
        rw [hnext] at hstep
        exact Bool.noConfusion hstep
      | inr Rb => exact ⟨Rb.1, Rb.2, rfl⟩
  obtain ⟨m, hm_ge, hm_acc⟩ := Filter.frequently_atTop.1 hinf' (a + 1)
  obtain ⟨b, hab, -, hss_b, hb_min⟩ := Nat.exists_least_between
    (P := fun b => (profileClassStateEquiv A.numStates).symm (ss b) = .inr (A.profOne, true))
    hm_ge hm_acc
  have hmid : ∀ d, a + d < b →
      (profileClassStateEquiv A.numStates).symm (ss (a + d)) =
        .inr (A.evalProfile (w.extract a (a + d)), decide (d = 0)) := by
    intro d hd
    induction d with
    | zero => simpa [evalProfile, ωSequence.extract, ωSequence.take] using hss_a
    | succ d ih =>
      have hprev := ih (by omega)
      have hstep := htr (a + d)
      dsimp only [profileClass] at hstep
      obtain ⟨R', b', hnext⟩ := hinr_after (d + 1)
      rw [← Nat.add_assoc] at hnext
      rw [hprev, hnext] at hstep
      simp only [decide_eq_true_eq] at hstep
      rcases hstep with ⟨hR', hb'⟩ | ⟨-, hR', hb'⟩
      · rw [← Nat.add_assoc, ωSequence.extract_succ_right (Nat.le_add_right a d),
          evalProfile_append_singleton]
        simpa [hR', hb'] using hnext
      · exact absurd (by rw [hnext, hR', hb'])
          (hb_min (a + d + 1) (by omega) (by omega))
  refine ⟨b, hab, hss_b, ?_⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  have hprev := hmid d (by omega)
  have hstep := htr (a + d)
  dsimp only [profileClass] at hstep
  rw [hprev, ← hd_eq, hss_b] at hstep
  simp only [decide_eq_true_eq] at hstep
  rcases hstep with ⟨-, hcontra⟩ | ⟨hQ, -, -⟩
  · exact Bool.noConfusion hcontra
  · rw [hd_eq, ωSequence.extract_succ_right (Nat.le_add_right a d), evalProfile_append_singleton]
    exact hQ

private theorem profileClass_mem_of_run (A : FinBuchi Symbol)
    (P Q : BuchiProfile A.numStates) {w : ωSequence Symbol}
    (hw : w ∈ language (A.profileClass P Q).toBuchi) :
    ∃ k₀, A.evalProfile (w.take k₀) = P ∧
      ∃ g : ℕ → ℕ, StrictMono g ∧ g 0 = 0 ∧
        ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q := by
  rcases hw with ⟨ss₀, ⟨hinit, htr⟩, hinf⟩
  let ss : ωSequence (Fin (2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2)) :=
    ⟨fun k => ss₀ k⟩
  change (A.profileClass P Q).start (ss 0) = true at hinit
  change ∀ k, (A.profileClass P Q).step (ss k) (w k) (ss (k + 1)) = true at htr
  change ∃ᶠ k in Filter.atTop, (A.profileClass P Q).accept (ss k) = true at hinf
  have hinf' : ∃ᶠ k in Filter.atTop,
      (profileClassStateEquiv A.numStates).symm (ss k) = .inr (A.profOne, true) :=
    hinf.mono fun k hk => by
      dsimp only [profileClass] at hk
      cases h : (profileClassStateEquiv A.numStates).symm (ss k) with
      | inl _ =>
        rw [h] at hk
        exact Bool.noConfusion hk
      | inr Rb =>
        rcases Rb with ⟨R, b⟩
        rw [h] at hk
        simp only [decide_eq_true_eq] at hk
        rw [hk.1, hk.2]
  obtain ⟨m0, -, hm0⟩ := Filter.frequently_atTop.1 hinf' 0
  classical
  have hex0 : ∃ n, (profileClassStateEquiv A.numStates).symm (ss n) = .inr (A.profOne, true) :=
    ⟨m0, hm0⟩
  let k₀ := Nat.find hex0
  have hk₀ : (profileClassStateEquiv A.numStates).symm (ss k₀) = .inr (A.profOne, true) :=
    Nat.find_spec hex0
  have hu_eq : A.evalProfile (w.take k₀) = P :=
    profileClass_prefix_eval A P Q hinit htr hk₀ fun i hi => Nat.find_min hex0 hi
  let stepPair :
      (p : {a : ℕ // k₀ ≤ a ∧
        (profileClassStateEquiv A.numStates).symm (ss a) = .inr (A.profOne, true)}) →
      {b : ℕ // k₀ ≤ b ∧
        (profileClassStateEquiv A.numStates).symm (ss b) = .inr (A.profOne, true)} := fun p =>
    let h := profileClass_next_visit A P Q htr hinf' p.property.2
    ⟨Classical.choose h, by have := (Classical.choose_spec h).1; omega,
      (Classical.choose_spec h).2.1⟩
  let gSub : ℕ → {a : ℕ // k₀ ≤ a ∧
      (profileClassStateEquiv A.numStates).symm (ss a) = .inr (A.profOne, true)} :=
    Nat.rec ⟨k₀, le_rfl, hk₀⟩ (fun _ prev => stepPair prev)
  refine ⟨k₀, hu_eq, fun m => (gSub m).val - k₀, ?_, by simp [gSub], fun m => ?_⟩
  · refine strictMono_nat_of_lt_succ fun m => ?_
    have hgt : (gSub m).val < (gSub (m + 1)).val :=
      (Classical.choose_spec (profileClass_next_visit A P Q htr hinf' (gSub m).property.2)).1
    have hge := (gSub m).property.1
    omega
  · have hge1 := (gSub m).property.1
    have hge2 := (gSub (m + 1)).property.1
    have hspec :=
      (Classical.choose_spec (profileClass_next_visit A P Q htr hinf' (gSub m).property.2)).2.2
    rw [ωSequence.extract_drop, Nat.add_sub_of_le hge1, Nat.add_sub_of_le hge2]
    exact hspec

private theorem strictMono_block_index {k₀ : ℕ} {g : ℕ → ℕ} (hg_mono : StrictMono g)
    (hg0 : g 0 = 0) :
    ∃ idx : ℕ → ℕ,
      (∀ n, k₀ ≤ n → k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1)) ∧
      (∀ n, k₀ ≤ n → n + 1 = k₀ + g (idx n + 1) → idx (n + 1) = idx n + 1) ∧
      (∀ n, k₀ ≤ n → n + 1 ≠ k₀ + g (idx n + 1) → idx (n + 1) = idx n) ∧
      (∀ N, g (idx (k₀ + g N)) = g N) := by
  classical
  have hg_le : ∀ m, m ≤ g m := hg_mono.id_le
  let idx (n : ℕ) : ℕ :=
    if k₀ ≤ n then
      Nat.find (⟨n - k₀ + 1, by have := hg_le (n - k₀ + 1); omega⟩ : ∃ m, n < k₀ + g m) - 1
    else 0
  have hspec : ∀ n, k₀ ≤ n → k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1) := fun n hn => by
    have hex : ∃ m, n < k₀ + g m := ⟨n - k₀ + 1, by have := hg_le (n - k₀ + 1); omega⟩
    let r := Nat.find hex
    have hr_gt : n < k₀ + g r := Nat.find_spec hex
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, hg0, add_zero] at hr_gt
      omega
    have hr_min : ¬ n < k₀ + g (r - 1) := Nat.find_min hex (by omega)
    have hidx_eq : idx n = r - 1 := by simp [idx, hn, r]
    rw [hidx_eq]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hr_pos]⟩
  have huniq : ∀ n m, k₀ ≤ n → k₀ + g m ≤ n → n < k₀ + g (m + 1) → idx n = m :=
    fun n m hn hm1 hm2 => by
      obtain ⟨h1, h2⟩ := hspec n hn
      have hle1 : m ≤ idx n := by
        by_contra hlt
        have : g (idx n + 1) ≤ g m := hg_mono.monotone (by omega)
        omega
      have hle2 : idx n ≤ m := by
        by_contra hgt
        have : g (m + 1) ≤ g (idx n) := hg_mono.monotone (by omega)
        omega
      omega
  refine ⟨idx, hspec, fun n hn hbd => ?_, fun n hn hbd => ?_, fun N => ?_⟩
  · exact huniq (n + 1) (idx n + 1) (by omega) (by omega)
      (by have := hg_mono (Nat.lt_add_one (idx n + 1)); omega)
  · obtain ⟨h1, h2⟩ := hspec n hn
    exact huniq (n + 1) (idx n) (by omega) (by omega) (by omega)
  · exact congrArg g (huniq (k₀ + g N) N (Nat.le_add_right _ _) le_rfl
      (by have := hg_mono (Nat.lt_add_one N); omega))

private theorem profileClass_run_step (A : FinBuchi Symbol)
    (P Q : BuchiProfile A.numStates) {w : ωSequence Symbol} {k₀ : ℕ}
    (hu_eq : A.evalProfile (w.take k₀) = P) {g idx : ℕ → ℕ}
    (hg_eval : ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q)
    (hidx_spec : ∀ n, k₀ ≤ n → k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1))
    (hidx_step : ∀ n, k₀ ≤ n → n + 1 = k₀ + g (idx n + 1) → idx (n + 1) = idx n + 1)
    (hidx_stay : ∀ n, k₀ ≤ n → n + 1 ≠ k₀ + g (idx n + 1) → idx (n + 1) = idx n)
    (n : ℕ) :
    let stateOf (m : ℕ) : BuchiProfile A.numStates ⊕ (BuchiProfile A.numStates × Bool) :=
      if k₀ ≤ m then
        let a := k₀ + g (idx m)
        .inr (A.evalProfile (w.extract a m), decide (m = a))
      else .inl (A.evalProfile (w.take m))
    (A.profileClass P Q).step ((profileClassStateEquiv A.numStates) (stateOf n)) (w n)
      ((profileClassStateEquiv A.numStates) (stateOf (n + 1))) = true := by
  intro stateOf
  dsimp only [profileClass]
  rw [(profileClassStateEquiv A.numStates).symm_apply_apply,
    (profileClassStateEquiv A.numStates).symm_apply_apply]
  by_cases hn : k₀ ≤ n
  · have hn1 : k₀ ≤ n + 1 := by omega
    obtain ⟨ha1, _⟩ := hidx_spec n hn
    simp only [stateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
    by_cases hbd : n + 1 = k₀ + g (idx n + 1)
    · right
      have hidx_next := hidx_step n hn hbd
      have hQ_eq : profMul (A.evalProfile (w.extract (k₀ + g (idx n)) n)) (A.profChar (w n)) =
          Q := by
        rw [← evalProfile_append_singleton, ← ωSequence.extract_succ_right ha1, hbd,
          ← ωSequence.extract_drop]
        exact hg_eval (idx n)
      refine ⟨hQ_eq, ?_, ?_⟩
      · rw [hidx_next, ← hbd]
        simp [ωSequence.extract, evalProfile]
      · rw [hidx_next, ← hbd]
    · left
      rw [hidx_stay n hn hbd, ωSequence.extract_succ_right ha1, evalProfile_append_singleton]
      exact ⟨rfl, decide_eq_false (by omega)⟩
  · by_cases hn1 : k₀ ≤ n + 1
    · have heq : n + 1 = k₀ := by omega
      have hidx_k0 : g (idx (n + 1)) = 0 := by
        have := hidx_spec (n + 1) hn1
        omega
      simp only [stateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [← evalProfile_append_singleton, ← ωSequence.take_succ', heq]
        exact hu_eq
      · rw [hidx_k0, add_zero, heq]
        simp [ωSequence.extract, evalProfile]
      · rw [hidx_k0, add_zero, heq]
    · simp only [stateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
      rw [ωSequence.take_succ', evalProfile_append_singleton]

private theorem profileClass_run_of_mem (A : FinBuchi Symbol)
    (P Q : BuchiProfile A.numStates) {w : ωSequence Symbol} {k₀ : ℕ}
    (hu_eq : A.evalProfile (w.take k₀) = P) {g : ℕ → ℕ} (hg_mono : StrictMono g) (hg0 : g 0 = 0)
    (hg_eval : ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q) :
    w ∈ language (A.profileClass P Q).toBuchi := by
  obtain ⟨idx, hidx_spec, hidx_step, hidx_stay, hidx_g⟩ := strictMono_block_index (k₀ := k₀)
    hg_mono hg0
  let stateOf (n : ℕ) : BuchiProfile A.numStates ⊕ (BuchiProfile A.numStates × Bool) :=
    if k₀ ≤ n then
      let a := k₀ + g (idx n)
      .inr (A.evalProfile (w.extract a n), decide (n = a))
    else .inl (A.evalProfile (w.take n))
  let ss : ωSequence (Fin (2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2)) :=
    ⟨fun n => (profileClassStateEquiv A.numStates) (stateOf n)⟩
  have hss : ∀ n, (profileClassStateEquiv A.numStates).symm (ss n) = stateOf n :=
    fun n => (profileClassStateEquiv A.numStates).symm_apply_apply _
  refine ⟨ss, ⟨?_, fun n => profileClass_run_step A P Q hu_eq hg_eval hidx_spec hidx_step
      hidx_stay n⟩, Filter.frequently_atTop.2 fun N => ?_⟩
  · change (A.profileClass P Q).start (ss 0) = true
    dsimp only [profileClass]
    rw [hss 0]
    by_cases hk0 : k₀ = 0
    · subst hk0
      have h0 := hidx_spec 0 le_rfl
      have hidx0 : g (idx 0) = 0 := by omega
      simp only [stateOf, le_rfl, ↓reduceIte, zero_add, hidx0, ωSequence.extract, tsub_self,
        ωSequence.take, evalProfile, List.foldl_nil, decide_true, decide_eq_true_eq, and_true]
      simpa [ωSequence.take, evalProfile] using hu_eq.symm
    · have hnot : ¬ k₀ ≤ 0 := by omega
      simp [stateOf, hnot, ωSequence.take, evalProfile]
  · refine ⟨k₀ + g N, by have : N ≤ g N := hg_mono.id_le N; omega, ?_⟩
    change (A.profileClass P Q).accept (ss (k₀ + g N)) = true
    dsimp only [profileClass]
    rw [hss (k₀ + g N)]
    simp [stateOf, hidx_g N, ωSequence.extract, evalProfile]

private theorem profileClass_language_eq [Inhabited Symbol] (A : FinBuchi Symbol)
    (P Q : BuchiProfile A.numStates) :
    let LP : Language Symbol := {u | A.evalProfile u = P}
    let LQ : Language Symbol := {v | A.evalProfile v = Q}
    language (A.profileClass P Q).toBuchi = LP * LQ^ω := by
  intro LP LQ
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.hmul_seq_prop]
  simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωLanguage.omegaPow_seq_prop]
  exact ⟨profileClass_mem_of_run A P Q, fun ⟨_, hu, _, hmono, h0, heval⟩ =>
    profileClass_run_of_mem A P Q hu hmono h0 heval⟩

/-- Computable union of a list of `FinBuchi` automata. -/
@[expose] def unionList : List (FinBuchi Symbol) → FinBuchi Symbol
  | [] => bot
  | A :: rest => A.union (unionList rest)

private theorem unionList_language_eq (As : List (FinBuchi Symbol)) :
    language (unionList As).toBuchi = ⨆ A ∈ As, language A.toBuchi := by
  induction As with
  | nil =>
    rw [unionList, bot_language_eq]
    apply ωLanguage.mem_ext
    intro w
    simp
  | cons A rest ih =>
    rw [unionList, union_language_eq, ih]
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_sup, ωLanguage.mem_iSup, List.mem_cons]
    constructor
    · rintro (h | ⟨B, hB, hw⟩)
      · exact ⟨A, Or.inl rfl, h⟩
      · exact ⟨B, Or.inr hB, hw⟩
    · rintro ⟨B, rfl | hB, hw⟩
      · exact Or.inl hw
      · exact Or.inr ⟨B, hB, hw⟩

/-- **Computable Büchi complementation**: eagerly filters all transition-profile pairs `(P, Q)` to
those disjoint from `A` (evaluating `FinBuchi.isNonempty` once per pair via `List.filterMap`) and
takes their `unionList` [Buchi1962]. -/
@[expose] def compl {Symbol : Type} [Fintype Symbol] (A : FinBuchi Symbol) : FinBuchi Symbol :=
  let M := 2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates)
  let eqP : BuchiProfile A.numStates ≃ Fin M := buchiProfileEquivFin A.numStates
  let surviving : List (FinBuchi Symbol) :=
    (List.finRange (M * M)).filterMap fun idx =>
      let (i, j) := finProdFinEquiv.symm idx
      let C := A.profileClass (eqP.symm i) (eqP.symm j)
      if (C.inter A).isNonempty then none else some C
  unionList surviving

private theorem profileClass_eq_buchiFamily {Symbol : Type} [Inhabited Symbol]
    (A : FinBuchi Symbol) (a b : Quotient A.toBuchi.BuchiCongruence.eq) :
    language (A.profileClass (A.evalProfile a.out) (A.evalProfile b.out)).toBuchi =
      A.toBuchi.buchiFamily (a, b) := by
  rw [profileClass_language_eq]
  let LP : Language Symbol := {u | A.evalProfile u = A.evalProfile a.out}
  let LQ : Language Symbol := {v | A.evalProfile v = A.evalProfile b.out}
  have heqv (c : Quotient A.toBuchi.BuchiCongruence.eq) :
      ({u | A.evalProfile u = A.evalProfile c.out} : Language Symbol) =
        A.toBuchi.BuchiCongruence.eqvCls c := by
    ext u
    change A.evalProfile u = A.evalProfile c.out ↔ ⟦u⟧ = c
    rw [evalProfile_eq_iff_buchiCongruence]
    exact ⟨fun h => (Quotient.sound h).trans (Quotient.out_eq c),
      fun h => Quotient.exact (h.trans (Quotient.out_eq c).symm)⟩
  change LP * LQ^ω = _
  have hP : LP = _ := heqv a
  have hQ : LQ = _ := heqv b
  rw [hP, hQ]
  rfl

/-- **Correctness of computable Büchi complementation** (via Büchi's transition-profile congruence
and infinite Ramsey's theorem `NA.Buchi.buchiFamily_cover` / `buchiFamily_saturation`)
[Buchi1962]. -/
theorem compl_language_eq {Symbol : Type} [Fintype Symbol] (A : FinBuchi Symbol) :
    language A.compl.toBuchi = (language A.toBuchi)ᶜ := by
  rcases isEmpty_or_nonempty Symbol with hE | hN
  · rw [ωLanguage.eq_bot_ofIsEmpty (language A.compl.toBuchi),
      ωLanguage.eq_bot_ofIsEmpty (language A.toBuchi)ᶜ]
  · have : Inhabited Symbol := Classical.inhabited_of_nonempty hN
    let M := 2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates)
    let eqP : BuchiProfile A.numStates ≃ Fin M := buchiProfileEquivFin A.numStates
    have hsat := NA.Buchi.buchiFamily_saturation (na := A.toBuchi)
    have hcov := NA.Buchi.buchiFamily_cover (na := A.toBuchi)
    apply ωLanguage.mem_ext
    intro w
    rw [ωLanguage.mem_compl]
    unfold compl
    rw [unionList_language_eq]
    simp only [ωLanguage.mem_iSup, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨C, ⟨idx, hfilt⟩, hw⟩ hwA
      split_ifs at hfilt with hne
      cases hfilt
      have hnonempty : (language ((A.profileClass (eqP.symm (finProdFinEquiv.symm idx).1)
          (eqP.symm (finProdFinEquiv.symm idx).2)).inter A).toBuchi).toSet.Nonempty := by
        refine ⟨w, ?_⟩
        rw [← ωLanguage.mem_def, inter_language_eq, ωLanguage.mem_inf]
        exact ⟨hw, hwA⟩
      exact hne ((isNonempty_eq_true_iff _).2 hnonempty)
    · intro hnotA
      have hw_top : w ∈ ⨆ ab, A.toBuchi.buchiFamily ab := by
        rw [hcov]
        exact ωLanguage.mem_top w
      rw [ωLanguage.mem_iSup] at hw_top
      obtain ⟨⟨a, b⟩, hw_ab⟩ := hw_top
      let P := A.evalProfile a.out
      let Q := A.evalProfile b.out
      have hclass_eq := profileClass_eq_buchiFamily A a b
      have hdisj : ¬ ((A.profileClass P Q).inter A).isNonempty = true := by
        rw [isNonempty_eq_true_iff]
        rintro ⟨w', hw'⟩
        rw [← ωLanguage.mem_def, inter_language_eq, ωLanguage.mem_inf, hclass_eq] at hw'
        exact hnotA (hsat (a, b) ⟨w', hw'.1, hw'.2⟩ hw_ab)
      refine ⟨A.profileClass P Q, ⟨finProdFinEquiv (eqP P, eqP Q), ?_⟩, ?_⟩
      · rw [Equiv.symm_apply_apply]
        dsimp only
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right hdisj]
      · rwa [hclass_eq]

end FinBuchi

/-! #### Computable `S1S` → `FinBuchi` compiler and computable `S1S` decidability -/

/-- Recursive helper intersecting `existsUniquePred` over variables `0, …, k - 1`. -/
@[expose] def validFinBuchiAux (α : Type) (m n : ℕ) :
    (k : ℕ) → k ≤ m → FinBuchi (ExtLetter α m n)
  | 0, _ => FinBuchi.top
  | 1, hk => FinBuchi.existsUniquePred fun e : ExtLetter α m n => e.vars ⟨0, by omega⟩
  | k + 2, hk =>
    (FinBuchi.existsUniquePred fun e : ExtLetter α m n => e.vars ⟨k + 1, by omega⟩).inter
      (validFinBuchiAux α m n (k + 1) (by omega))

/-- Computable `FinBuchi` checking that every free first-order variable `x : Fin m` is marked at a
unique position (`OmegaValid`). -/
@[expose] def validFinBuchi (α : Type) (m n : ℕ) : FinBuchi (ExtLetter α m n) :=
  validFinBuchiAux α m n m le_rfl

private theorem validFinBuchiAux_language_eq (α : Type) (m n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      language (validFinBuchiAux α m n k hk).toBuchi =
        ⟨{u : ωSequence (ExtLetter α m n) |
          ∀ j (hj : j < k), ∃! i : ℕ, (u i).vars ⟨j, by omega⟩ = true}⟩
  | 0, _ => by
    rw [validFinBuchiAux, FinBuchi.top_language_eq]
    apply ωLanguage.mem_ext
    intro u
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωLanguage.top_def, Set.mem_univ, true_iff]
    intro j hj
    omega
  | 1, hk => by
    rw [validFinBuchiAux, FinBuchi.existsUniquePred_language_eq]
    apply ωLanguage.mem_ext
    intro u
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq]
    constructor
    · intro h j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact h
    · intro h
      exact h 0 Nat.zero_lt_one
  | k + 2, hk => by
    rw [validFinBuchiAux, FinBuchi.inter_language_eq, FinBuchi.existsUniquePred_language_eq,
      validFinBuchiAux_language_eq α m n (k + 1) (by omega)]
    apply ωLanguage.mem_ext
    intro u
    rw [ωLanguage.mem_inf]
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk1, hprev⟩ j hj
      by_cases hlt : j < k + 1
      · exact hprev j hlt
      · have heq : j = k + 1 := by omega
        subst heq
        exact hk1
    · intro h
      exact ⟨h (k + 1) (Nat.lt_succ_self _), fun j hj => h j (by omega)⟩

private theorem validFinBuchi_language_eq (α : Type) (m n : ℕ) :
    language (validFinBuchi α m n).toBuchi =
      ⟨{u : ωSequence (ExtLetter α m n) | Formula.OmegaValid u}⟩ := by
  rw [validFinBuchi, validFinBuchiAux_language_eq]
  apply ωLanguage.mem_ext
  intro u
  rw [ωLanguage.mem_def, ωLanguage.mem_def]
  change (∀ j (hj : j < m), ∃! i : ℕ, (u i).vars ⟨j, hj⟩ = true) ↔ Formula.OmegaValid u
  rw [Formula.omegaValid_iff]
  exact ⟨fun h x => h x.val x.isLt, fun h j hj => h ⟨j, hj⟩⟩

/-- **Computable `S1S` → `FinBuchi` compiler**: translates any `WordMSO.Formula α m n` over a
finite decidable alphabet `α : Type` into an equivalent computable `FinBuchi (ExtLetter α m n)`. -/
@[expose] def formulaToFinBuchi {α : Type} [Fintype α] [DecidableEq α] :
    {m n : ℕ} → Formula α m n → FinBuchi (ExtLetter α m n)
  | m, n, .letter a x =>
    (validFinBuchi α m n).inter
      (FinBuchi.forallPred fun e : ExtLetter α m n => !e.vars x || decide (e.letter = a))
  | m, n, .lt x y =>
    (validFinBuchi α m n).inter
      (FinBuchi.existsLtPred (fun e : ExtLetter α m n => e.vars x)
        (fun e : ExtLetter α m n => e.vars y))
  | m, n, .mem x X =>
    (validFinBuchi α m n).inter
      (FinBuchi.forallPred fun e : ExtLetter α m n => !e.vars x || e.sets X)
  | _, _, .falsum => FinBuchi.bot
  | 0, n, .imp φ ψ =>
    (@FinBuchi.compl _ (extLetterFintype 0 n) (formulaToFinBuchi φ)).union (formulaToFinBuchi ψ)
  | m + 1, n, .imp φ ψ =>
    (validFinBuchi α (m + 1) n).inter
      ((@FinBuchi.compl _ (extLetterFintype (m + 1) n) (formulaToFinBuchi φ)).union
        (formulaToFinBuchi ψ))
  | _, _, .ex φ => (formulaToFinBuchi φ).projVar
  | _, _, .exSet φ => (formulaToFinBuchi φ).projSet

/-- Correctness of the computable `S1S` → `FinBuchi` compiler for arbitrary open formulas. -/
theorem formulaToFinBuchi_language_eq {α : Type} [Fintype α] [DecidableEq α] :
    ∀ {m n : ℕ} (φ : Formula α m n),
      language (formulaToFinBuchi φ).toBuchi = φ.omegaExtLanguage
  | m, n, .letter a x => by
    rw [formulaToFinBuchi, FinBuchi.inter_language_eq, validFinBuchi_language_eq,
      FinBuchi.forallPred_language_eq, Formula.omegaExt_letter]
    congr 1
    apply ωLanguage.mem_ext
    intro u
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine forall_congr' fun i => ?_
    cases (u i).vars x <;> simp
  | m, n, .lt x y => by
    rw [formulaToFinBuchi, FinBuchi.inter_language_eq, validFinBuchi_language_eq,
      FinBuchi.existsLtPred_language_eq, Formula.omegaExt_lt]
  | m, n, .mem x X => by
    rw [formulaToFinBuchi, FinBuchi.inter_language_eq, validFinBuchi_language_eq,
      FinBuchi.forallPred_language_eq, Formula.omegaExt_mem]
    congr 1
    apply ωLanguage.mem_ext
    intro u
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine forall_congr' fun i => ?_
    cases (u i).vars x <;> simp
  | _, _, .falsum => by
    rw [formulaToFinBuchi, FinBuchi.bot_language_eq, Formula.omegaExt_falsum]
  | 0, n, .imp φ ψ => by
    rw [formulaToFinBuchi, FinBuchi.union_language_eq,
      @FinBuchi.compl_language_eq _ (extLetterFintype 0 n),
      formulaToFinBuchi_language_eq φ, formulaToFinBuchi_language_eq ψ, Formula.omegaExt_imp]
    have htop : (⟨{u : ωSequence (ExtLetter α 0 n) | Formula.OmegaValid u}⟩ :
        ωLanguage (ExtLetter α 0 n)) = ⊤ := by
      apply ωLanguage.mem_ext
      intro u
      simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωLanguage.top_def, Set.mem_univ, iff_true]
      exact ⟨Fin.elim0, fun _ x => x.elim0⟩
    rw [htop, top_inf_eq]
  | m + 1, n, .imp φ ψ => by
    rw [formulaToFinBuchi, FinBuchi.inter_language_eq, validFinBuchi_language_eq,
      FinBuchi.union_language_eq, @FinBuchi.compl_language_eq _ (extLetterFintype (m + 1) n),
      formulaToFinBuchi_language_eq φ, formulaToFinBuchi_language_eq ψ, Formula.omegaExt_imp]
  | _, _, .ex φ => by
    rw [formulaToFinBuchi, FinBuchi.projVar_language_eq, formulaToFinBuchi_language_eq φ,
      Formula.omegaExt_ex]
  | _, _, .exSet φ => by
    rw [formulaToFinBuchi, FinBuchi.projSet_language_eq, formulaToFinBuchi_language_eq φ,
      Formula.omegaExt_exSet]

/-- Computable compiler from an `S1S` sentence `φ : Sentence α` to an equivalent `FinBuchi α`. -/
@[expose] def sentenceToFinBuchi {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    FinBuchi α :=
  (formulaToFinBuchi φ).unext

/-- Correctness of `sentenceToFinBuchi`. -/
theorem sentenceToFinBuchi_language_eq {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    language (sentenceToFinBuchi φ).toBuchi = φ.omegaLanguage := by
  rw [sentenceToFinBuchi, FinBuchi.unext_language_eq, formulaToFinBuchi_language_eq,
    ← Sentence.omegaLanguage_eq_map]

/-- **Computable `S1S` satisfiability decision procedure** [Buchi1962]: compiles `φ : Sentence α`
to a finite Büchi automaton and runs the computable lasso nonemptiness test. -/
@[expose] def s1sSatTest {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  (sentenceToFinBuchi φ).isNonempty

/-- Soundness and completeness of the computable `S1S` satisfiability test [Buchi1962]. -/
theorem s1sSatTest_eq_true_iff {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s1sSatTest φ = true ↔ (φ.omegaLanguage).toSet.Nonempty := by
  rw [s1sSatTest, FinBuchi.isNonempty_eq_true_iff, sentenceToFinBuchi_language_eq]

/-- **Computable `S1S` validity decision procedure** [Buchi1962]: `φ` is valid over all ω-words
iff its negation `φ → ⊥` is unsatisfiable. -/
@[expose] def s1sValidTest {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  !s1sSatTest (.imp φ .falsum)

/-- Soundness and completeness of the computable `S1S` validity test [Buchi1962]. -/
theorem s1sValidTest_eq_true_iff {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s1sValidTest φ = true ↔ φ.omegaLanguage = ⊤ := by
  rw [s1sValidTest, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, s1sSatTest_eq_true_iff]
  constructor
  · intro h
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_top, iff_true, Sentence.mem_omegaLanguage]
    by_contra hnw
    exact h ⟨w, hnw⟩
  · rintro h ⟨w, hw⟩
    have hw' : w ∈ φ.omegaLanguage := by
      rw [h]
      exact ωLanguage.mem_top w
    exact hw hw'

/-- Computable decidability of `S1S` satisfiability over any finite alphabet [Buchi1962]. -/
@[expose] def decidableS1SSatisfiable {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable (φ.omegaLanguage).toSet.Nonempty :=
  decidable_of_iff (s1sSatTest φ = true) (s1sSatTest_eq_true_iff φ)

/-- Computable decidability of `S1S` validity over any finite decidable alphabet [Buchi1962]. -/
@[expose] def decidableS1SValid {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable (φ.omegaLanguage = ⊤) :=
  decidable_of_iff (s1sValidTest φ = true) (s1sValidTest_eq_true_iff φ)

end Cslib.Logic.WordMSO
