/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Automata.DA.ToNA
public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Deterministic co-Büchi automata and Miyano–Hayashi breakpoint determinization

Extends `Cslib.Automata.DA` with deterministic co-Büchi automata (`DA.CoBuchi`), exact
complementation duality with `DA.Buchi`, and the Miyano–Hayashi (1984) computable breakpoint
determinization of finite-state nondeterministic co-Büchi automata [MiyanoHayashi1984,
Staiger1997, Thomas1990]:

1. **`DA.CoBuchi` and duality with `DA.Buchi`:** `DA.CoBuchi` accepts iff the unique run eventually
   stays inside `safe`. `DA.Buchi.compl` and `DA.CoBuchi.compl` swap the two classes under
   complementation without changing the state space.
2. **Miyano–Hayashi breakpoint determinization (`NA.CoBuchi.toDACoBuchi`):** compiles any finite
   `NA.CoBuchi Q α` with decidable fields into a computable equivalent `DA.CoBuchi (Finset Q ×
   Finset Q) α` over any alphabet `α` (finite, infinite, or empty). Soundness reuses the shared
   finite-state König extraction `LTS.exists_omegaExecution_in_pred_closed` and
   `LTS.OmegaExecution.append`.

## Main definitions

* `Cslib.Automata.DA.CoBuchi`: deterministic co-Büchi automaton.
* `Cslib.Automata.DA.Buchi.compl`, `Cslib.Automata.DA.CoBuchi.compl`: exact complementation duality
  between `DA.Buchi` and `DA.CoBuchi`.
* `Cslib.Automata.DA.CoBuchi.toNACoBuchi`: embedding of `DA.CoBuchi` into `NA.CoBuchi`.
* `Cslib.Automata.NA.CoBuchi.toDACoBuchi`: computable Miyano–Hayashi breakpoint determinization.

## Main results

* `Cslib.Automata.DA.Buchi.compl_language_eq`, `Cslib.Automata.DA.CoBuchi.compl_language_eq`:
  exact complementation duality between `DA.Buchi` and `DA.CoBuchi`.
* `Cslib.Automata.DA.CoBuchi.toNACoBuchi_language_eq`: `language da.toNACoBuchi = language da`.
* `Cslib.Automata.NA.CoBuchi.toDACoBuchi_language_eq`: every finite nondeterministic co-Büchi
  automaton is determinizable to an equivalent `DA.CoBuchi` over an arbitrary alphabet
  [MiyanoHayashi1984, Staiger1997].

## References

* [S. Miyano and T. Hayashi, *Alternating Finite Automata on ω-Words*][MiyanoHayashi1984]
* [L. Staiger, *ω-Languages*][Staiger1997]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

namespace Cslib.Automata

open ωSequence ωLanguage ωAcceptor

/-! ### Part 1: Deterministic co-Büchi automata and duality with `DA.Buchi` -/

namespace DA

/-- Deterministic co-Büchi automaton: accepts iff its unique run eventually stays in `safe`. -/
structure CoBuchi (State Symbol : Type*) extends DA State Symbol where
  /-- Safe state set within which an accepting run must eventually remain. -/
  safe : Set State

namespace CoBuchi

/-- An infinite run of a deterministic co-Büchi automaton is accepting iff it eventually stays
inside `safe`. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (CoBuchi State Symbol) Symbol where
  Accepts a xs := ∀ᶠ k in atTop, a.run xs k ∈ a.safe

/-- Complement a deterministic co-Büchi automaton to a deterministic Büchi automaton on the same
state space. -/
@[expose] def compl {State Symbol : Type*} (da : CoBuchi State Symbol) :
    DA.Buchi State Symbol where
  toDA := da.toDA
  accept := da.safeᶜ

/-- `da.compl` accepts `(language da)ᶜ`. -/
@[simp]
theorem compl_language_eq {State Symbol : Type*} (da : CoBuchi State Symbol) :
    language da.compl = (language da)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  change (∃ᶠ k in atTop, da.run xs k ∉ da.safe) ↔ ¬ ∀ᶠ k in atTop, da.run xs k ∈ da.safe
  rw [Filter.not_eventually]

/-- Embed a deterministic co-Büchi automaton into `NA.CoBuchi`. -/
@[expose] def toNACoBuchi {State Symbol : Type*} (da : CoBuchi State Symbol) :
    NA.CoBuchi State Symbol where
  toNA := da.toNA
  safe := da.safe

/-- `da.toNACoBuchi` accepts the exact ω-language of `da`. -/
@[simp]
theorem toNACoBuchi_language_eq {State Symbol : Type*} (da : CoBuchi State Symbol) :
    language da.toNACoBuchi = language da := by
  apply ωLanguage.mem_ext
  intro xs
  change (∃ ss, da.toNA.Run xs ss ∧ ∀ᶠ k in atTop, ss k ∈ da.safe) ↔
    ∀ᶠ k in atTop, da.run xs k ∈ da.safe
  simp only [DA.toNA_run, exists_eq_left']

end CoBuchi

namespace Buchi

/-- Complement a deterministic Büchi automaton to a deterministic co-Büchi automaton on the same
state space. -/
@[expose] def compl {State Symbol : Type*} (da : DA.Buchi State Symbol) :
    DA.CoBuchi State Symbol where
  toDA := da.toDA
  safe := da.acceptᶜ

/-- `da.compl` accepts `(language da)ᶜ`. -/
@[simp]
theorem compl_language_eq {State Symbol : Type*} (da : DA.Buchi State Symbol) :
    language da.compl = (language da)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  change (∀ᶠ k in atTop, da.run xs k ∉ da.accept) ↔ ¬ ∃ᶠ k in atTop, da.run xs k ∈ da.accept
  rw [Filter.not_frequently]

end Buchi

end DA

/-! ### Part 2: Miyano–Hayashi computable breakpoint determinization of `NA.CoBuchi` -/

namespace NA.CoBuchi

section Breakpoint

variable {State Symbol : Type*} [Fintype State] [DecidableEq State]
  (C : NA.CoBuchi State Symbol) [DecidablePred (· ∈ C.start)]
  [DecidablePred (· ∈ C.safe)] [∀ q a q', Decidable (C.Tr q a q')]

/-- Computable Miyano–Hayashi (1984) breakpoint determinization of a finite nondeterministic
co-Büchi automaton `C` into an equivalent `DA.CoBuchi (Finset State × Finset State) Symbol`
[MiyanoHayashi1984, Staiger1997]. State `(S, O)` tracks reachable states `S` and safe-run
candidates `O ⊆ S ∩ C.safe`, resetting `O` whenever it becomes empty. -/
@[expose] def toDACoBuchi : DA.CoBuchi (Finset State × Finset State) Symbol where
  tr p a :=
    let post (S : Finset State) : Finset State := univ.filter fun q' => ∃ q ∈ S, C.Tr q a q'
    let S' := post p.1
    let O' := (if p.2 = ∅ then S' else post p.2).filter (· ∈ C.safe)
    (S', O')
  start :=
    let S₀ := univ.filter (· ∈ C.start)
    (S₀, S₀.filter (· ∈ C.safe))
  safe := {p | p.2 ≠ ∅}

private theorem toDACoBuchi_run_fst_succ (xs : ωSequence Symbol) (k : ℕ) :
    (C.toDACoBuchi.run xs (k + 1)).1 =
      univ.filter fun q' => ∃ q ∈ (C.toDACoBuchi.run xs k).1, C.Tr q (xs k) q' := rfl

private theorem toDACoBuchi_run_snd_succ (xs : ωSequence Symbol) (k : ℕ) :
    (C.toDACoBuchi.run xs (k + 1)).2 =
      (if (C.toDACoBuchi.run xs k).2 = ∅ then
          univ.filter fun q' => ∃ q ∈ (C.toDACoBuchi.run xs k).1, C.Tr q (xs k) q'
       else
          univ.filter fun q' => ∃ q ∈ (C.toDACoBuchi.run xs k).2, C.Tr q (xs k) q').filter
        (· ∈ C.safe) := rfl

private theorem toDACoBuchi_fst_mem_of_run {xs : ωSequence Symbol} {ss : ωSequence State}
    (hrun : C.Run xs ss) (k : ℕ) : ss k ∈ (C.toDACoBuchi.run xs k).1 := by
  induction k with
  | zero =>
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrun.start
  | succ k ih =>
    rw [toDACoBuchi_run_fst_succ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ss k, ih, hrun.trans k⟩

private theorem toDACoBuchi_snd_subset (xs : ωSequence Symbol) (k : ℕ) :
    ∀ q ∈ (C.toDACoBuchi.run xs k).2, q ∈ (C.toDACoBuchi.run xs k).1 ∧ q ∈ C.safe := by
  induction k with
  | zero =>
    intro q hq
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq
  | succ k ih =>
    intro q hq
    rw [toDACoBuchi_run_snd_succ, Finset.mem_filter] at hq
    refine ⟨?_, hq.2⟩
    rw [toDACoBuchi_run_fst_succ]
    by_cases hempty : (C.toDACoBuchi.run xs k).2 = ∅
    · simp only [hempty, ↓reduceIte] at hq
      exact hq.1
    · simp only [hempty, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨q₀, hq₀, htr⟩ := hq.1
      exact ⟨q₀, (ih q₀ hq₀).1, htr⟩

private theorem exists_mTr_of_mem_toDACoBuchi_fst (xs : ωSequence Symbol) :
    ∀ (k : ℕ) (q : State), q ∈ (C.toDACoBuchi.run xs k).1 →
      ∃ q₀ ∈ C.start, C.MTr q₀ (xs.take k) q
  | 0, q, hq => by
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q, hq, by rw [take_zero]; exact LTS.MTr.refl⟩
  | k + 1, q', hq' => by
    rw [toDACoBuchi_run_fst_succ] at hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    obtain ⟨q, hq, htr⟩ := hq'
    obtain ⟨q₀, hq₀, hmtr⟩ := exists_mTr_of_mem_toDACoBuchi_fst xs k q hq
    refine ⟨q₀, hq₀, ?_⟩
    rw [← extract_eq_take, extract_succ_right (Nat.zero_le k), extract_eq_take]
    exact LTS.MTr.stepR C.toLTS hmtr htr

/-- **Miyano–Hayashi (1984) co-Büchi determinization:** `C.toDACoBuchi` accepts the exact
ω-language of any finite nondeterministic co-Büchi automaton `C`, over any alphabet
[MiyanoHayashi1984, Staiger1997]. -/
@[simp]
theorem toDACoBuchi_language_eq : language C.toDACoBuchi = language C := by
  apply ωLanguage.mem_ext
  intro xs
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    let P : ℕ → Set State := fun k => {q | q ∈ (C.toDACoBuchi.run xs (N + k)).2}
    have hne : ∀ k, (P k).Nonempty := fun k =>
      Finset.ne_empty_iff_nonempty.mp (hN (N + k) (Nat.le_add_right N k))
    have hpred : ∀ k q', q' ∈ P (k + 1) → ∃ q ∈ P k, C.Tr q ((xs.drop N) k) q' := by
      intro k q' hq'
      have hk : (C.toDACoBuchi.run xs (N + k)).2 ≠ ∅ := hN (N + k) (Nat.le_add_right N k)
      change q' ∈ (C.toDACoBuchi.run xs (N + k + 1)).2 at hq'
      rw [toDACoBuchi_run_snd_succ, Finset.mem_filter] at hq'
      simp only [hk, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      obtain ⟨⟨q, hq, htr⟩, _⟩ := hq'
      exact ⟨q, hq, by simpa only [get_drop] using htr⟩
    obtain ⟨suf, hsufP, hsufExec⟩ :=
      C.toLTS.exists_omegaExecution_in_pred_closed (xs.drop N) P hne hpred
    obtain ⟨q₀, hq₀, hmtr⟩ := exists_mTr_of_mem_toDACoBuchi_fst C xs N (suf 0)
      (toDACoBuchi_snd_subset C xs N (suf 0) (hsufP 0)).1
    obtain ⟨r, hrExec, hr0, _, hrDrop⟩ := LTS.OmegaExecution.append hmtr hsufExec rfl
    rw [append_take_drop] at hrExec
    rw [length_take] at hrDrop
    refine ⟨r, ⟨hr0 ▸ hq₀, hrExec⟩, eventually_atTop.mpr ⟨N, fun k hk => ?_⟩⟩
    have hrk : r k = suf (k - N) := by
      have h := congrArg (fun seq => seq (k - N)) hrDrop
      simpa only [get_drop, Nat.add_sub_of_le hk] using h
    rw [hrk]
    exact (toDACoBuchi_snd_subset C xs (N + (k - N)) _ (hsufP (k - N))).2
  · rintro ⟨ss, hrun, hsafe⟩
    obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
    have hstay : ∀ m ≥ N, ss m ∈ (C.toDACoBuchi.run xs m).2 →
        ∀ d : ℕ, ss (m + d) ∈ (C.toDACoBuchi.run xs (m + d)).2 := by
      intro m hm hmem d
      induction d with
      | zero => exact hmem
      | succ d ih =>
        have hne : (C.toDACoBuchi.run xs (m + d)).2 ≠ ∅ := Finset.ne_empty_of_mem ih
        rw [← Nat.add_assoc, toDACoBuchi_run_snd_succ, Finset.mem_filter]
        simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨ss (m + d), ih, hrun.trans (m + d)⟩, hsafe (m + d + 1) (by omega)⟩
    by_cases hbreak : ∃ m ≥ N, (C.toDACoBuchi.run xs m).2 = ∅
    · obtain ⟨m, hmN, hmEmpty⟩ := hbreak
      have hmem1 : ss (m + 1) ∈ (C.toDACoBuchi.run xs (m + 1)).2 := by
        rw [toDACoBuchi_run_snd_succ, Finset.mem_filter]
        simp only [hmEmpty, ↓reduceIte]
        exact ⟨toDACoBuchi_fst_mem_of_run C hrun (m + 1), hsafe (m + 1) (by omega)⟩
      refine eventually_atTop.mpr ⟨m + 1, fun k hk => ?_⟩
      have hmemk := hstay (m + 1) (by omega) hmem1 (k - (m + 1))
      rw [show m + 1 + (k - (m + 1)) = k by omega] at hmemk
      exact Finset.ne_empty_of_mem hmemk
    · exact eventually_atTop.mpr ⟨N, fun m hm hEq => hbreak ⟨m, hm, hEq⟩⟩

end Breakpoint

end NA.CoBuchi

/-! ### Boundary and computable execution witnesses -/

private def evFalseCoBuchi : NA.CoBuchi Bool Bool where
  Tr q a q' := if q = false then q' = false ∨ (a = false ∧ q' = true) else a = false ∧ q' = true
  start := {q | q = false}
  safe := {q | q = true}

private instance : DecidablePred (· ∈ evFalseCoBuchi.start) := fun q =>
  inferInstanceAs (Decidable (q = false))
private instance : DecidablePred (· ∈ evFalseCoBuchi.safe) := fun q =>
  inferInstanceAs (Decidable (q = true))
private instance (q a q' : Bool) : Decidable (evFalseCoBuchi.Tr q a q') :=
  inferInstanceAs (Decidable (if q = false then q' = false ∨ (a = false ∧ q' = true)
    else a = false ∧ q' = true))

private example : (evFalseCoBuchi.toDACoBuchi.mtr evFalseCoBuchi.toDACoBuchi.start [true, false]).2
    = {true} := by decide

private example : (evFalseCoBuchi.toDACoBuchi.mtr evFalseCoBuchi.toDACoBuchi.start [false, true]).2
    = ∅ := by decide

end Cslib.Automata
