/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Password
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Foundations.Data.Polynomial.Countable

/-!
# Reduction to finite extensions of password oracles

The target is one oracle with equal relativized UP and NP for which no finite existential
level exhausts the polynomial hierarchy. The reduction below uses finite disagreements.
Its tests ask one free bit after universally starting alternating quantifiers of geometrically
increasing block lengths.

## Main results

* `Cslib.Complexity.PasswordOracle.target_mem`: the separating test lies in `PHWithOracle`.
* `Cslib.Complexity.PasswordOracle.exists_of_finite_extensions` reduces the simultaneous
  separation to finding one disagreement above each fixed prefix, for each clocked machine.
-/

public section
namespace Cslib.Complexity.PasswordOracle

open Turing.MultiTapeTM Polynomial

/-- Block `i` of the separating test has length `4^i * n` on inputs of length `n`. -/
@[expose] noncomputable def widths (k : ℕ) : List (Polynomial ℕ) :=
  (List.range (k + 1)).map fun i => C (4 ^ i) * X

/-- One free query on the concatenated quantified blocks, starting universally. -/
@[expose] def target (A : Set (List Bool)) (k : ℕ) : Set (List Bool) :=
  {x | Alternation false ((widths k).map fun p => p.eval x.length) fun w => false :: w ∈ A}

/-- The separating test lies in the relativized polynomial hierarchy: it is decided by a
verifier with a length-zero existential block before the universally starting blocks. -/
theorem target_mem (A : Set (List Bool)) (k : ℕ) :
    target A k ∈ PHWithOracle A encBits := by
  classical
  let V := fun z : List Bool × List Bool => decide (false :: z.2 ∈ A)
  have h : IsAlternatingVerifier encBits false (widths k) V (target A k) :=
    fun _ => alternation_congr fun _ => decide_eq_true_iff.symm
  exact Set.mem_iUnion.mpr ⟨_, 0 :: widths k, V, rfl,
    (computableInPolyTimeWithOracle_mem A).preprocess
      (.bitsCons (.const false) (.snd encBits encBits)), h.zero_cons⟩

/-- The output of a clocked deterministic verifier preceded by existential-first blocks. -/
@[expose] def candidate (A : Set (List Bool)) (M : ClockedOracleMachine)
    (ps : List (Polynomial ℕ)) (x : List Bool) : Prop :=
  Alternation true (ps.map fun p => p.eval x.length) fun w =>
    OracleComp.interpret (m := Id) (languageOracle A)
      (M.accept (encProd encBits encBits (x, w))) = true

private theorem local_disagreement (M : ClockedOracleMachine) (ps : List (Polynomial ℕ))
    (x : List Bool) (b : ℕ → Block)
    (h : ¬(x ∈ target (oracle b) ps.length ↔ candidate (oracle b) M ps x)) :
    ∃ r : ℕ, ∀ c : ℕ → Block, (∀ i ≤ r, c i = b i) →
      ¬(x ∈ target (oracle c) ps.length ↔ candidate (oracle c) M ps x) := by
  let m := ((widths ps.length).map fun p => p.eval x.length).sum + 1
  let t := M.clock (2 * x.length + 1 + (ps.map fun p => p.eval x.length).sum)
  refine ⟨max m t, fun c hc eq => h ?_⟩
  have ht : x ∈ target (oracle c) ps.length ↔ x ∈ target (oracle b) ps.length :=
    alternation_congr_of_length fun w hw =>
      mem_congr hc _ (by rw [List.length_cons, hw]; exact le_max_left m t)
  refine ht.symm.trans (eq.trans (alternation_congr_of_length fun w hw => ?_))
  let z := encProd encBits encBits (x, w)
  have hq : M.clock z.length = t := by simp [z, hw, t]
  rw [(interpret_languageOracle_congr (M.accept z) (A := oracle b) (B := oracle c)
    (fun q hmem => mem_congr hc q.2
      ((M.length_le_of_mem_queriesWith_run z _ q (by simpa using hmem)).trans
        (hq.le.trans (le_max_right m t))))).1]

/-- A single finite disagreement per clocked verifier, preserving any prescribed initial
blocks, suffices. Existence of those finite disagreements is a hypothesis. -/
theorem exists_of_finite_extensions
    (extend : ∀ (M : ClockedOracleMachine) (ps : List (Polynomial ℕ)), ps ≠ [] →
      ∀ (b : ℕ → Block) (m : ℕ), ∃ (c : ℕ → Block) (x : List Bool), (∀ i ≤ m, c i = b i) ∧
        ¬(x ∈ target (oracle c) ps.length ↔ candidate (oracle c) M ps x)) :
    ∃ A : Set (List Bool), UPWithOracle A encBits = NPWithOracle A encBits ∧
      ∀ k, SigmaPWithOracle A k encBits ⊂ PHWithOracle A encBits := by
  let empty : ℕ → Block := fun _ => ⟨∅, fun _ _ _ => false⟩
  let met (i : ClockedOracleMachine × List (Polynomial ℕ)) (b : ℕ → Block) :=
    i.2 ≠ [] → ∃ x, ¬(x ∈ target (oracle b) i.2.length ↔ candidate (oracle b) i.1 i.2 x)
  have hall : ∃ b, ∀ i, met i b := by
    refine exists_forall_of_blocks empty met ?_
    rintro ⟨M, ps⟩ b m _
    by_cases hps : ps = []
    · refine ⟨m, fun i => if i ≤ m then b i else empty i, ?_, ?_, fun _ _ h => (h hps).elim⟩
      · exact fun _ hi => ite_eq_right (not_le_of_gt hi)
      · exact fun _ hi => ite_eq_left hi
    obtain ⟨c, x, hc, h⟩ := extend M ps hps b m
    obtain ⟨r, hr⟩ := local_disagreement M ps x c h
    refine ⟨max r m, fun i => if i ≤ max r m then c i else empty i,
      fun i hi => ite_eq_right (by omega), fun i hi => (ite_eq_left (by omega)).trans (hc i hi),
      fun d hd _ => ⟨x, hr d fun i hi => ?_⟩⟩
    exact (hd i (by omega)).trans (ite_eq_left (by omega))
  obtain ⟨b, hb⟩ := hall
  refine ⟨oracle b, up_eq_np b, fun k => ⟨?_, fun h => ?_⟩⟩
  · exact Set.subset_iUnion (fun j => SigmaPWithOracle (oracle b) j encBits) k
  obtain ⟨ps, V, rfl, hV, hL⟩ := h (target_mem (oracle b) (k + 1))
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  obtain ⟨x, hx⟩ := hb (M, ps ++ [0]) (by simp)
  have hmatch : (Alternation true ((ps ++ [0]).map fun p => Polynomial.eval x.length p)
      fun w => V (x, w) = true) ↔ candidate (oracle b) M (ps ++ [0]) x := by
    unfold candidate
    apply alternation_congr
    intro w
    rw [hM (x, w)]
  exact hx (by
    simp only [List.length_append, List.length_singleton]
    exact (hL.append_zero x).trans hmatch)

end Cslib.Complexity.PasswordOracle
