/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# Relativizations of `NP` versus `coNP`

Baker, Gill and Solovay [BakerGillSolovay1975] show (Theorems 1 and 4) that the `NP =? coNP`
question cannot be settled by relativizing techniques: there is an oracle relative to which `NP` and
`coNP` coincide, and another relative to which they differ.

Relative to any `PSPACE`-complete oracle `A` (such as `encQBF '' TQBF`), `NP^A = PSPACE`
(`Cslib.Complexity.NPWithOracle_eq_PSPACE`), and since `PSPACE` is closed under complement,
`coNP^A = PSPACE` as well (`Cslib.Complexity.coNPWithOracle_eq_PSPACE`), yielding the collapse
`NP^TQBF = coNP^TQBF` (`Cslib.Complexity.NPWithOracle_image_TQBF_eq_coNPWithOracle`).

For the separation (`Cslib.Complexity.exists_NPWithOracle_ne_coNPWithOracle`), we construct an
oracle `B` in stages so that `unaryLengthLanguage B ∉ coNPWithOracle B encBits` while
`unaryLengthLanguage B ∈ NPWithOracle B encBits` holds for every `B`. The verifiers are the clocked
machines `Cslib.Complexity.ClockedOracleMachine` with a certificate polynomial `p`, and the
stages are those of `Cslib.Complexity.exists_forall_of_blocks`. At a stage, a candidate verifier
`V` for `(unaryLengthLanguage B)ᶜ` is tested at a length `n` where its clock is below `2 ^ n`,
against the current oracle `S` (which has no words of length `n`):
* if some certificate `w` of length `p(n)` makes `V^S(1ⁿ, w) = true`, we freeze the `< 2 ^ n`
  words queried along `(1ⁿ, w)` and insert an unqueried word of length `n` into `B`, placing `1ⁿ`
  into `unaryLengthLanguage B` while keeping `V^B(1ⁿ, w) = true`;
* if every certificate `w` of length `p(n)` gives `V^S(1ⁿ, w) = false`, we freeze all queries made
  across all `2 ^ p(n)` certificates and add no word of length `n`, leaving `1ⁿ` outside
  `unaryLengthLanguage B` while keeping `V^B(1ⁿ, w) = false` for every `w`.

## Main definitions

* `Cslib.Complexity.coNPWithOracle`: complements of languages in `NPWithOracle`.

## Main results

* `Cslib.Complexity.coNP_subset_coNPWithOracle`,
  `Cslib.Complexity.coNPWithOracle_eq_coNP`,
  `Cslib.Complexity.coNPWithOracle_empty`: unrelativized inclusion, `P`-oracle lowness, and empty
  oracle recovery.
* `Cslib.Complexity.coNPWithOracle_eq_PSPACE`,
  `Cslib.Complexity.NPWithOracle_eq_coNPWithOracle`,
  `Cslib.Complexity.NPWithOracle_image_TQBF_eq_coNPWithOracle`,
  `Cslib.Complexity.exists_NPWithOracle_eq_coNPWithOracle`: collapse of `NP` and `coNP` relative to
  `PSPACE`-complete oracles and `TQBF`.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_coNPWithOracle`: some oracle's unary length
  language is not in `coNP` relative to that oracle.
* `Cslib.Complexity.exists_NPWithOracle_ne_coNPWithOracle`: relative to some oracle, `NP ≠ coNP`.
* `Cslib.Complexity.baker_gill_solovay_coNP`: the two-sided relativization barrier for `NP =? coNP`
  ([Baker, Gill and Solovay, Theorems 1 and 4][BakerGillSolovay1975]).

## References

* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### `coNP` relative to an oracle -/

/-- The class `coNP` relative to an oracle language `A`, with respect to the instance encoding
`enc`: a problem belongs to `coNPWithOracle A enc` when its complement belongs to
`NPWithOracle A enc`. -/
@[expose]
def coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle A enc}

theorem mem_coNPWithOracle {L : Set α} :
    L ∈ coNPWithOracle A enc ↔ Lᶜ ∈ NPWithOracle A enc :=
  Iff.rfl

@[simp]
theorem compl_mem_coNPWithOracle {L : Set α} :
    Lᶜ ∈ coNPWithOracle A enc ↔ L ∈ NPWithOracle A enc := by
  simp [coNPWithOracle]

/-- `P` relative to `A` lies inside `coNP` relative to `A`. -/
theorem PWithOracle_subset_coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ coNPWithOracle A enc := fun _ hL =>
  PWithOracle_subset_NPWithOracle A enc (compl_mem_PWithOracle hL)

/-- Unrelativized `coNP` lies inside `coNP` relative to any oracle. -/
theorem coNP_subset_coNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    coNP enc ⊆ coNPWithOracle A enc := fun _ hL =>
  NP_subset_NPWithOracle A enc hL

/-- An oracle in `P` adds nothing to `coNP`. -/
theorem coNPWithOracle_eq_coNP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    coNPWithOracle A enc = coNP enc := by
  simp only [coNPWithOracle, NPWithOracle_eq_NP hA, coNP]

/-- `coNP` relative to the empty oracle is `coNP`. -/
@[simp]
theorem coNPWithOracle_empty (enc : α ↪ List Bool) :
    coNPWithOracle ∅ enc = coNP enc :=
  coNPWithOracle_eq_coNP empty_mem_P enc

/-- `coNP` relative to an oracle in `PSPACE` lies within `PSPACE`. -/
theorem coNPWithOracle_subset_PSPACE (hA : A ∈ PSPACE encBits) :
    coNPWithOracle A enc ⊆ PSPACE enc := fun _ hL => by
  simpa only [compl_compl] using compl_mem_PSPACE (NPWithOracle_subset_PSPACE hA hL)

/-! ### Collapse relative to `TQBF` -/

/-- **Relative to a `PSPACE`-complete oracle, `coNP = PSPACE`.** -/
theorem coNPWithOracle_eq_PSPACE (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    coNPWithOracle A enc = PSPACE enc := by
  ext L
  simp only [coNPWithOracle, Set.mem_ofPred_eq, NPWithOracle_eq_PSPACE hA enc]
  exact ⟨fun h => by simpa only [compl_compl] using compl_mem_PSPACE h, compl_mem_PSPACE⟩

/-- **Relative to a `PSPACE`-complete oracle, `NP = coNP`.** -/
theorem NPWithOracle_eq_coNPWithOracle (hA : PSPACEComplete encBits A) (enc : α ↪ List Bool) :
    NPWithOracle A enc = coNPWithOracle A enc :=
  (NPWithOracle_eq_PSPACE hA enc).trans (coNPWithOracle_eq_PSPACE hA enc).symm

/-- **Baker–Gill–Solovay `coNP` collapse** [BakerGillSolovay1975]: relative to the encoded true
closed quantified Boolean formulas, `NP` and `coNP` coincide for every encoding of instances. -/
theorem NPWithOracle_image_TQBF_eq_coNPWithOracle (enc : α ↪ List Bool) :
    NPWithOracle (encQBF '' TQBF) enc = coNPWithOracle (encQBF '' TQBF) enc :=
  NPWithOracle_eq_coNPWithOracle image_TQBF_pspaceComplete enc

/-- Relative to some oracle language, `NP = coNP`. -/
theorem exists_NPWithOracle_eq_coNPWithOracle :
    ∃ A : Set (List Bool), NPWithOracle A encBits = coNPWithOracle A encBits :=
  ⟨_, NPWithOracle_image_TQBF_eq_coNPWithOracle encBits⟩

/-! ### Stage diagonalization separating `NP` from `coNP` -/

/-- **One stage** against a candidate verifier with a certificate polynomial. The oracle keeps from
block `n` the words of length `n`. Blocks that are empty above `m` can be changed above `m`, and
decided up to a new length `m'`, so that at some `n` accepting a certificate for `1ⁿ` is not
equivalent to the oracle having no word of length `n`. -/
private theorem exists_coNP_stage (i : ClockedOracleMachine × Polynomial ℕ)
    (b : ℕ → Set (List Bool)) (m : ℕ) (hb : ∀ n, m < n → b n = ∅) :
    ∃ (m' : ℕ) (b' : ℕ → Set (List Bool)), (∀ n, m' < n → b' n = ∅) ∧ (∀ n ≤ m, b' n = b n) ∧
      ∀ c : ℕ → Set (List Bool), (∀ k ≤ m', c k = b' k) → ∃ n,
        ¬((∃ w : List Bool, w.length = i.2.eval n ∧
            OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length})
              (i.1.accept (encProd encBits encBits (List.replicate n true, w))) = true) ↔
          ¬∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => i.1.clock (2 * n + 1 + i.2.eval n)) (by fun_prop))
  set n := max N (m + 1) with hn
  set T := i.1.clock (2 * n + 1 + i.2.eval n) with hT
  have hclock : T < 2 ^ n := hN n (le_max_left _ _)
  set S : Set (List Bool) := {v | v ∈ b v.length}
  set run := fun w : List Bool => i.1.accept (encProd encBits encBits (List.replicate n true, w))
  have hlength {w : List Bool} (hw : w.length = i.2.eval n) :
      (encProd encBits encBits (List.replicate n true, w)).length = 2 * n + 1 + i.2.eval n := by
    simp [hw]
  have hrequest {w : List Bool} (hw : w.length = i.2.eval n) :
      ∀ q ∈ OracleComp.queriesWith (languageOracle S) (run w), q.2.length ≤ max n T :=
    fun q hq => by
      have h := i.1.length_le_of_mem_queriesWith_run _ _ q
        (by simpa only [run, ClockedOracleMachine.queriesWith_accept] using hq)
      rw [hlength hw] at h
      exact h.trans (le_max_right _ _)
  by_cases hex : ∃ w : List Bool, w.length = i.2.eval n ∧
      OracleComp.interpret (m := Id) (languageOracle S) (run w) = true
  · -- some certificate accepts: keep its requests and add an unrequested word of length `n`
    obtain ⟨w, hw, hacc⟩ := hex
    set Q := (OracleComp.queriesWith (languageOracle S) (run w)).map Prod.snd with hQ
    obtain ⟨v, hvn, hvQ⟩ := BitString.exists_length_eq_notMem Q n <| by
      have h := i.1.length_queriesWith_run_le
        (encProd encBits encBits (List.replicate n true, w)) (languageOracle S)
      rw [hlength hw] at h
      rw [hQ, List.length_map, ClockedOracleMachine.queriesWith_accept]
      exact h.trans_lt hclock
    refine ⟨max n T, Function.update b n {v}, fun k hk => ?_,
      fun k hk => Function.update_of_ne (by omega) _ _, fun c hc => ⟨n, fun hiff => ?_⟩⟩
    · rw [Function.update_of_ne (by omega), hb k (by omega)]
    have hsame : ∀ q ∈ OracleComp.queriesWith (languageOracle S) (run w),
        q.2 ∈ {v : List Bool | v ∈ c v.length} ↔ q.2 ∈ S := fun q hq => by
      change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
      rw [hc _ (hrequest hw q hq)]
      rcases eq_or_ne q.2.length n with hl | hl
      · have hne : q.2 ≠ v := fun h => hvQ (h ▸ List.mem_map_of_mem hq)
        rw [hl, Function.update_self, hb n (by omega)]
        simp [hne]
      · rw [Function.update_of_ne hl]
    have hv : v ∈ c v.length := by
      rw [hvn, hc n (le_max_left _ _), Function.update_self]
      rfl
    exact hiff.mp ⟨w, hw, (interpret_languageOracle_congr (run w) hsame).1.trans hacc⟩
      ⟨v, hv, hvn⟩
  · -- every certificate rejects: keep all their requests and add nothing
    refine ⟨max n T, b, fun k hk => hb k (by omega), fun _ _ => rfl,
      fun c hc => ⟨n, fun hiff => ?_⟩⟩
    have hno : ¬∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n := by
      rintro ⟨v, hv, hvn⟩
      change v ∈ c v.length at hv
      rw [hvn, hc n (le_max_left _ _), hb n (by omega)] at hv
      exact hv
    obtain ⟨w, hw, hacc⟩ := hiff.mpr hno
    have hsame : ∀ q ∈ OracleComp.queriesWith (languageOracle S) (run w),
        q.2 ∈ {v : List Bool | v ∈ c v.length} ↔ q.2 ∈ S := fun q hq => by
      change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
      rw [hc _ (hrequest hw q hq)]
    exact hex ⟨w, hw, (interpret_languageOracle_congr (run w) hsame).1.symm.trans hacc⟩

/-- **Baker–Gill–Solovay `coNP` lower bound**
([Baker, Gill and Solovay, Theorem 4][BakerGillSolovay1975]):
for some oracle language `B`, `unaryLengthLanguage B` does not belong to `coNP` relative to `B`. -/
theorem exists_unaryLengthLanguage_notMem_coNPWithOracle :
    ∃ B : Set (List Bool), unaryLengthLanguage B ∉ coNPWithOracle B encBits := by
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (Block := fun _ => Set (List Bool)) (fun _ => ∅) _
    exists_coNP_stage
  refine ⟨{v | v ∈ b v.length}, fun h => ?_⟩
  obtain ⟨p, V, hVc, hV⟩ := mem_NPWithOracle.1 h
  obtain ⟨candidate, hcandidate⟩ := ClockedOracleMachine.exists_interpret_accept_eq hVc
  obtain ⟨n, hn⟩ := hb (candidate, p)
  apply hn
  have hspec := hV (List.replicate n true)
  simp only [Set.mem_compl_iff, replicate_mem_unaryLengthLanguage, encBits_apply,
    List.length_replicate] at hspec
  refine Iff.trans (exists_congr fun w => and_congr_right fun _ => ?_) hspec.symm
  rw [hcandidate (List.replicate n true, w)]

/-- **Baker–Gill–Solovay, Theorem 4** [BakerGillSolovay1975]: relative to some oracle language `B`,
`NP` and `coNP` differ. -/
theorem exists_NPWithOracle_ne_coNPWithOracle :
    ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_coNPWithOracle
  exact ⟨B, fun h => hB (h ▸ unaryLengthLanguage_mem_NPWithOracle B)⟩

/-- **Baker–Gill–Solovay `coNP` relativization barrier** ([Baker, Gill and Solovay, Theorems 1 and
4][BakerGillSolovay1975]): there is an oracle relative to which `NP = coNP` and another relative to
which `NP ≠ coNP`. -/
theorem baker_gill_solovay_coNP :
    (∃ A : Set (List Bool), NPWithOracle A encBits = coNPWithOracle A encBits) ∧
      ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits :=
  ⟨exists_NPWithOracle_eq_coNPWithOracle, exists_NPWithOracle_ne_coNPWithOracle⟩

end Cslib.Complexity
