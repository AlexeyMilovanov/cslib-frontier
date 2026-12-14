/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DuplicateFlags
public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Schedule
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Foundations.Data.BitString.Basic
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import CslibFrontier.Computability.Circuit.Boolean.BatchOr
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.NoZeroSMulDivisors.Basic

/-!
# A near-linear nonuniform scheduler circuit

For `2 ^ D` requests, a fixed De Morgan circuit maps the bits of arbitrary target points of
`K ^ ℓ`, which may repeat, to listed punctured lines through them with nonzero directions and
pairwise disjoint lines, in the original request order (`IsScheduler`). Universal menus of
direction tuples are a hypothesis: for every `0 < k ≤ 2 ^ D` pending requests some menu of `r`
entries with `k * r ≤ 2 ^ D * (2 + 3 ℓ b) + 2 k` serves every state with `2 ^ D` occupied lines.

The construction proceeds in five parts:

1. **Sorting and prefix-OR synthesis helpers**: permutation reindexing
   (`List.Perm.exists_equiv_ofFn`), sorted flag thresholds (`eq_true_iff_lt_card_of_sorted`,
   `sort_flag_eq_true_iff`), and shared prefix disjunctions (`Synthesis.prefixOr`).
2. **Scheduler states** (`Scheduler.Good`, `Scheduler.initialSubstitution`,
   `Scheduler.finalOutput`): fixed-position record arrays holding request labels, targets, and
   accepted lines, together with initialization (`Scheduler.good_initial`) and final label sorting
   (`Scheduler.finalOutput_eq_lineBits`).
3. **One halving phase** (`Scheduler.next`, `Scheduler.clean_iff`, `Scheduler.good_next`): tests a
   universal menu, selects the first entry with at least half of pending requests clean, sorts
   pending records with clean ones first, and accepts `⌈2 ^ p / 2⌉` more requests.
4. **Phase circuit synthesis and gate budgets** (`Scheduler.exists_next_circuit`,
   `Scheduler.phaseCost_le`, `Scheduler.size_bitonicSortCircuit_le`): realizes one phase in eight
   synthesized stages within `16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4` gates.
5. **Iterated halving scheduler** (`exists_isScheduler`): composes initialization, `D + 1` halving
   phases, and final label sorting within `schedulerBound D ℓ b s` gates.

The size counts every gate, including constants, and is at most
`524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5` (`schedulerBound`). The circuit is obtained
existentially from synthesis bounds; its size does not certify the running time of any
constructor.

## Main definitions

* `Cslib.Circuits.Boolean.prefixOr`: the disjunction of the first `j + 1` of `r` functions.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.width`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.Good`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.initialSubstitution`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.finalOutput`: record layout, state invariant,
  initial state, and final output.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.clean`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.next`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.phaseCost`: one halving phase and its gate
  budget.
* `Cslib.Circuits.Boolean.MassProduction.schedulerBound`: the overall gate bound.

## Main results

* `Cslib.Circuits.Synthesis.prefixOr`: all prefix disjunctions of `r` available functions.
* `List.Perm.exists_equiv_ofFn`, `Cslib.Circuits.Boolean.sort_flag_eq_true_iff`: array
  reindexing and sorted flag positions.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.good_initial`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.clean_iff`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.good_next`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.finalOutput_eq_lineBits`: invariant
  initialization, phase preservation, and final schedule recovery.
* `Cslib.Circuits.Boolean.MassProduction.Scheduler.exists_next_circuit`,
  `Cslib.Circuits.Boolean.MassProduction.Scheduler.phaseCost_le`: phase circuit synthesis and
  gate bound.
* `Cslib.Circuits.Boolean.MassProduction.exists_isScheduler`: a scheduler circuit within
  `schedulerBound` gates.

## References

* Adapted from MassProduction/Nonuniform/{FlagSelection,OrderedPermutation,BufferModel,
  BufferEndpoints,RecordArray,MenuClean,MenuSelection,PointConflicts,BufferedPhase,
  BufferStepCorrectness,BufferedPhaseCost,BufferOccupancy,CandidateSelection,ConstantTranslations,
  MaskedOr,BufferIteration,BufferIterationCost,SchedulerCircuit}.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction],
  using the sorting network of
  [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968].
-/

@[expose] public section

/-! ### Synthesis and sorting tools -/

section Helpers

open Finset

/-- Permuted finite arrays differ by a permutation of their positions. -/
theorem List.Perm.exists_equiv_ofFn {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  have hf : (List.ofFn f).length = n := List.length_ofFn
  have hg : (List.ofFn g).length = n := List.length_ofFn
  refine ⟨⟨fun i => Fin.cast hg (h.idxBij (Fin.cast hf.symm i)),
    fun j => Fin.cast hf (h.symm.idxBij (Fin.cast hg.symm j)),
    fun _ => by simp [List.Perm.idxBij_symm_idxBij],
    fun _ => by simp [List.Perm.idxBij_idxBij_symm]⟩, fun i => ?_⟩
  have hi := h.getElem_idxBij_eq_getElem (Fin.cast hf.symm i)
  simp only [List.getElem_ofFn, Fin.val_cast, Fin.eta] at hi
  exact hi.symm.trans (congrArg g (Fin.ext (by simp)))

namespace Cslib.Circuits

variable {n : ℕ}

namespace Boolean

/-- Every flag is false after a false flag; flags are sorted with true flags first. -/
theorem eq_true_iff_lt_card_of_sorted {k : ℕ} (g : Fin k → Bool)
    (sorted : ∀ i j, i ≤ j → g i = false → g j = false) (j : Fin k) :
    g j = true ↔ j.val < #{i | g i = true} := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have := card_le_card (show Iic j ⊆ ({i | g i = true} : Finset (Fin k)) by grind)
    rw [Fin.card_Iic] at this
    lia
  · by_contra hn
    have := card_le_card (show ({i | g i = true} : Finset (Fin k)) ⊆ Iio j by grind)
    rw [Fin.card_Iio] at this
    lia

/-- On one coordinate, lexicographic order is the order of the bit. -/
theorem apply_zero_le_of_toLex_le {x y : Fin 1 → Bool} (h : toLex x ≤ toLex y) : x 0 ≤ y 0 :=
  Pi.apply_le_of_toLex h fun j hj => absurd hj (Fin.not_lt_zero j)

/-- Sorting records by a one-bit key with true keys first puts a true key at position `j` exactly
when `j` is less than the number of true keys. -/
theorem sort_flag_eq_true_iff {α : Type*} (φ : α → Fin 1 → Bool) (p : ℕ)
    (input : Fin (BitonicSort.arity p) → α) (j : Fin (BitonicSort.arity p)) :
    φ (BitonicSort.sort (fun r => toLex (φ r)) p false input j) 0 = true ↔
      j.val < #{i | φ (input i) 0 = true} := by
  rw [← (BitonicSort.sort_perm (fun r => toLex (φ r)) p false input).card_filter_ofFn_eq
    (fun r => φ r 0 = true)]
  refine eq_true_iff_lt_card_of_sorted
    (fun j => φ (BitonicSort.sort (fun r => toLex (φ r)) p false input j) 0)
    (fun j j' hjj' hj => ?_) j
  have h := apply_zero_le_of_toLex_le
    (BitonicSort.antitone_sort (fun r => toLex (φ r)) p input hjj')
  exact Bool.eq_false_iff.mpr fun h' => absurd (hj ▸ h' ▸ h) (by decide)

/-- The disjunction of the first `j + 1` of `r` functions. -/
def prefixOr {r : ℕ} (F : Fin r → BooleanFunction n) (j : ℕ) : BooleanFunction n :=
  fun x => decide (∃ e : Fin r, e.val ≤ j ∧ F e x = true)

private theorem prefixOr_zero {r : ℕ} (F : Fin r → BooleanFunction n) (h : 0 < r) :
    prefixOr F 0 = F ⟨0, h⟩ := by
  funext x
  rw [Bool.eq_iff_iff, prefixOr, decide_eq_true_iff]
  constructor
  · rintro ⟨e, he, hx⟩
    rwa [show e = ⟨0, h⟩ from Fin.ext (by lia)] at hx
  · exact fun hx => ⟨⟨0, h⟩, le_rfl, hx⟩

private theorem prefixOr_succ {r : ℕ} (F : Fin r → BooleanFunction n) (j : ℕ) (h : j + 1 < r) :
    prefixOr F (j + 1) = fun x => prefixOr F j x || F ⟨j + 1, h⟩ x := by
  funext x
  rw [Bool.eq_iff_iff, Bool.or_eq_true, prefixOr, prefixOr, decide_eq_true_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Nat.lt_or_ge e.val (j + 1) with hlt | hge
    · exact Or.inl ⟨e, by lia, hx⟩
    · exact Or.inr (by rwa [show e = ⟨j + 1, h⟩ from Fin.ext (by lia)] at hx)
  · rintro (⟨e, he, hx⟩ | hx)
    · exact ⟨e, by lia, hx⟩
    · exact ⟨⟨j + 1, h⟩, le_rfl, hx⟩

end Boolean

open Boolean in
/-- All prefix disjunctions of `r` available functions, sharing each prefix with the next: one OR
gate per function after the first. -/
theorem Synthesis.prefixOr {r : ℕ} {s : Set (BooleanFunction n)} (F : Fin r → BooleanFunction n)
    (hF : ∀ e, F e ∈ s) :
    Synthesis interpretation s (Set.range fun e : Fin r => Boolean.prefixOr F e.val) r := by
  suffices h : ∀ J ≤ r, Synthesis interpretation s
      {f | ∃ e : Fin r, e.val < J ∧ f = Boolean.prefixOr F e.val} J from
    (h r le_rfl).mono Set.Subset.rfl (fun _ ⟨e, he⟩ => ⟨e, e.isLt, he.symm⟩) le_rfl
  intro J
  induction J with
  | zero =>
    exact fun _ => Synthesis.of_subset fun _ ⟨e, he, _⟩ => absurd he (Nat.not_lt_zero _)
  | succ J ih =>
    intro hJ
    have hstep : Synthesis interpretation (s ∪ {f | ∃ e : Fin r, e.val < J ∧
        f = Boolean.prefixOr F e.val}) {Boolean.prefixOr F J} 1 := by
      rcases J with _ | J
      · rw [prefixOr_zero F (by lia)]
        exact (Synthesis.of_mem (Or.inl (hF _))).mono Set.Subset.rfl Set.Subset.rfl (by lia)
      · rw [prefixOr_succ F J hJ]
        exact (Synthesis.of_mem (Or.inr ⟨⟨J, by lia⟩, by simp, rfl⟩)).or
          (Synthesis.of_mem (Or.inl (hF _)))
    refine ((ih (by lia)).comp hstep).mono Set.Subset.rfl (fun _ ⟨e, he, hf⟩ => ?_) le_rfl
    rcases Nat.lt_or_ge e.val J with hlt | hge
    · exact Or.inl ⟨e, hlt, hf⟩
    · exact Or.inr (hf.trans (by rw [show e.val = J by lia]))

end Cslib.Circuits

end Helpers

namespace Cslib.Circuits.Boolean.MassProduction.Scheduler

/-! ### Scheduler states -/

section State

open Finset BitString LineCode

variable {K : Type*} [Field K] {ℓ b s D : ℕ}

/-! ### Points -/

variable [Fintype K] [DecidableEq K]

/-- The punctured line lists the points `u + scalar c • v`. -/
theorem mem_puncturedLine_iff (scalar : Fin s ≃ {c : K // c ≠ 0}) {u v w : Fin ℓ → K} :
    w ∈ puncturedLine u v ↔ ∃ c, u + (scalar c : K) • v = w := by
  simp only [puncturedLine, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨scalar.symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨scalar c, (scalar c).property, rfl⟩

omit [Fintype K] [DecidableEq K] in
/-- A line with a nonzero direction lists distinct points. -/
theorem add_smul_injective (scalar : Fin s ≃ {c : K // c ≠ 0}) {u v : Fin ℓ → K} (hv : v ≠ 0) :
    Function.Injective fun c => u + (scalar c : K) • v := by
  intro c c' h
  have h' : ((scalar c : K) - scalar c') • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  rcases smul_eq_zero.mp h' with h'' | h''
  · exact scalar.injective (Subtype.ext (sub_eq_zero.mp h''))
  · exact absurd h'' hv

/-! ### Records -/

/-- A record: `D` label bits, a target point of `L` bits, and `s` listed points. -/
abbrev width (D L s : ℕ) : ℕ := D + (L + s * L)

/-- The position of a label bit in a record. -/
def labelBit {L : ℕ} (j : Fin D) : Fin (width D L s) := Fin.castAdd _ j

/-- The position of a target bit in a record. -/
def targetBit {L : ℕ} (β : Fin L) : Fin (width D L s) := Fin.natAdd D (Fin.castAdd (s * L) β)

/-- The position of a bit of a listed point in a record. -/
def lineBit {L : ℕ} (c : Fin s) (β : Fin L) : Fin (width D L s) :=
  Fin.natAdd D (Fin.natAdd L (finProdFinEquiv (c, β)))

variable {t L : ℕ}

/-- The label bits of record `m`. -/
def label (x : BitString (t * width D L s)) (m : Fin t) : BitString D :=
  fun j => x (finProdFinEquiv (m, labelBit j))

/-- The target bits of record `m`. -/
def target (x : BitString (t * width D L s)) (m : Fin t) : BitString L :=
  fun β => x (finProdFinEquiv (m, targetBit β))

/-- The bits of listed point `c` of record `m`. -/
def line (x : BitString (t * width D L s)) (m : Fin t) (c : Fin s) : BitString L :=
  fun β => x (finProdFinEquiv (m, lineBit c β))

variable (D) in
/-- The label of an original request: its binary numbering. -/
def encode (i : Fin (2 ^ D)) : BitString D := (BitString.equivFin D).symm i

/-- Distinct requests have distinct labels. -/
theorem encode_injective : Function.Injective (encode D) := (BitString.equivFin D).symm.injective

/-- The state invariant after `a` acceptances: the records are a permutation `π` of the labelled
requests, every accepted record lists the punctured line through its target with a nonzero
direction, and accepted lines are pairwise disjoint. -/
def Good (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (targets : Fin (2 ^ D) → Fin ℓ → K) (a : ℕ) (x : BitString (2 ^ D * width D (ℓ * b) s)) :
    Prop :=
  ∃ (π : Equiv.Perm (Fin (2 ^ D))) (dirs : Fin (2 ^ D) → Fin ℓ → K),
    (∀ m, label x m = encode D (π m)) ∧
    (∀ m, target x m = pointBits bits (targets (π m))) ∧
    (∀ m, m.val < a → dirs m ≠ 0 ∧
      ∀ c, line x m c = pointBits bits (targets (π m) + (scalar c : K) • dirs m)) ∧
    ∀ m m', m.val < a → m'.val < a → m ≠ m' →
      Disjoint (puncturedLine (targets (π m)) (dirs m)) (puncturedLine (targets (π m')) (dirs m'))

/-! ### The initial state -/

/-- The initial records: each request in its original position, labelled by its position, with
its target bits and an empty line. -/
def initialSubstitution (D L s : ℕ) : Fin (2 ^ D * width D L s) → Fin (2 ^ D * L) ⊕ Bool := fun q =>
  let mf := finProdFinEquiv.symm q
  Fin.addCases (fun j => .inr (encode D mf.1 j))
    (Fin.addCases (fun β => .inl (finProdFinEquiv (mf.1, β))) (fun _ => .inr false)) mf.2

/-- The initial state is good with no accepted requests. -/
theorem good_initial (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (targets : Fin (2 ^ D) → Fin ℓ → K) :
    Good bits scalar targets 0
      (substitute (initialSubstitution D (ℓ * b) s) (targetBits bits targets)) := by
  refine ⟨Equiv.refl _, 0, fun m => ?_, fun m => ?_, fun m hm => absurd hm (Nat.not_lt_zero _),
    fun m _ hm => absurd hm (Nat.not_lt_zero _)⟩
  · funext j
    simp [label, labelBit, initialSubstitution, substitute]
  · funext β
    simp [target, targetBit, initialSubstitution, substitute, targetBits]

/-! ### Restoring the original order -/

open Classical in
/-- The sorted position of a label: the number of smaller labels. -/
noncomputable def rank (i : Fin (2 ^ D)) : Fin (2 ^ D) :=
  ⟨#{i' | toLex (encode D i') < toLex (encode D i)}, by
    calc #{i' | toLex (encode D i') < toLex (encode D i)}
        < #(univ : Finset (Fin (2 ^ D))) :=
          card_lt_card ⟨subset_univ _, fun h => by
            have h' := h (mem_univ i)
            simp only [mem_filter, mem_univ, true_and] at h'
            exact lt_irrefl _ h'⟩
      _ = 2 ^ D := by simp⟩

/-- Records sorted by label. -/
noncomputable def sortedByLabel (x : BitString (2 ^ D * width D L s)) :
    Fin (BitonicSort.arity D) → BitString (width D L s) :=
  BitonicSort.sort (fun record => toLex (record ∘ labelBit)) D true
    fun j f => x (finProdFinEquiv (Fin.cast (BitonicSort.arity_eq_two_pow D) j, f))

/-- Every request's listed line, read from its label's sorted position. -/
noncomputable def finalOutput (x : BitString (2 ^ D * width D L s)) :
    BitString (2 ^ D * (s * L)) := fun q =>
  let ip := finProdFinEquiv.symm q
  let cb := finProdFinEquiv.symm ip.2
  sortedByLabel x (Fin.cast (BitonicSort.arity_eq_two_pow D).symm (rank ip.1)) (lineBit cb.1 cb.2)

/-- Sorting by distinct labels places the record of request `i` at its rank. -/
theorem sortedByLabel_rank {x : BitString (2 ^ D * width D L s)} (π : Equiv.Perm (Fin (2 ^ D)))
    (hlabel : ∀ m, label x m = encode D (π m)) (i : Fin (2 ^ D)) :
    sortedByLabel x (Fin.cast (BitonicSort.arity_eq_two_pow D).symm (rank i)) =
      fun f => x (finProdFinEquiv (π.symm i, f)) := by
  have h2 := BitonicSort.arity_eq_two_pow D
  let input : Fin (BitonicSort.arity D) → BitString (width D L s) :=
    fun j f => x (finProdFinEquiv (Fin.cast h2 j, f))
  let key : BitString (width D L s) → Lex (Fin D → Bool) := fun record => toLex (record ∘ labelBit)
  have hkey (j : Fin (BitonicSort.arity D)) :
      key (input j) = toLex (encode D (π (Fin.cast h2 j))) :=
    congrArg toLex (hlabel (Fin.cast h2 j))
  let source := Fin.cast h2.symm (π.symm i)
  have hsource : π (Fin.cast h2 source) = i := by simp [source]
  refine List.Perm.apply_ofFn_eq_of_rank (BitonicSort.sort_perm key D true input).symm key
    (BitonicSort.monotone_sort key D input) source _ (fun j hj => ?_) ?_
  · rw [hkey, hkey, hsource] at hj
    have h' : π (Fin.cast h2 j) = i := encode_injective (toLex_inj.mp hj)
    apply Fin.cast_injective h2
    rw [show Fin.cast h2 source = π.symm i by simp [source], ← h', Equiv.symm_apply_apply]
  · simp only [Fin.val_cast, rank, hkey, hsource]
    exact card_equiv ((finCongr h2).trans π) fun j => by
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, finCongr_apply]
      exact Iff.rfl

/-- When every record is accepted, the final output lists, for every request in its original
position, a punctured line through its target; the lines have nonzero directions and are
pairwise disjoint. -/
theorem finalOutput_eq_lineBits (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    {targets : Fin (2 ^ D) → Fin ℓ → K} {x : BitString (2 ^ D * width D (ℓ * b) s)}
    (hx : Good bits scalar targets (2 ^ D) x) :
    ∃ directions : Fin (2 ^ D) → Fin ℓ → K, (∀ i, directions i ≠ 0) ∧
      (∀ i j, i ≠ j → Disjoint (puncturedLine (targets i) (directions i))
        (puncturedLine (targets j) (directions j))) ∧
      finalOutput x = lineBits bits (fun c => (scalar c : K)) targets directions := by
  obtain ⟨π, dirs, hlabel, -, hline, hdisj⟩ := hx
  refine ⟨fun i => dirs (π.symm i), fun i => (hline _ (π.symm i).isLt).1, fun i j hij => ?_, ?_⟩
  · have h := hdisj (π.symm i) (π.symm j) (π.symm i).isLt (π.symm j).isLt
      (fun h => hij (π.symm.injective h))
    simpa only [Equiv.apply_symm_apply] using h
  · funext q
    obtain ⟨⟨i, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective q'
    have h := congrFun ((hline (π.symm i) (π.symm i).isLt).2 c) β
    simp only [line, Equiv.apply_symm_apply] at h
    simp only [finalOutput, lineBits, blocksEquiv_symm_apply, Equiv.symm_apply_apply,
      sortedByLabel_rank π hlabel]
    exact h

end State

/-! ### One scheduler phase -/

section Phase

open Finset BitString LineCode BitonicSort

variable {K : Type*} [Field K] {ℓ b s D p a r : ℕ}

section Definitions

variable (hk : a + arity p = 2 ^ D)

/-- The position of pending request `i`. -/
def pending (i : Fin (arity p)) : Fin (2 ^ D) := Fin.cast hk (Fin.natAdd a i)

/-- The position of accepted request `m`. -/
def accepted (m : Fin a) : Fin (2 ^ D) := Fin.cast hk (Fin.castAdd (arity p) m)

variable (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))

/-- The bits of candidate point `c` of request `i` for menu entry `e`: the target bits plus the
fixed bits of `scalar c • menu e i`. -/
def candidate (e : Fin r) (i : Fin (arity p)) (c : Fin s) : BitString (ℓ * b) :=
  target x (pending hk i) + pointBits bits ((scalar c : K) • menu e i)

/-- A candidate lies on an accepted line. -/
def occupied (e : Fin r) (i : Fin (arity p)) (c : Fin s) : Bool :=
  decide (∃ m : Fin a, ∃ c' : Fin s,
    line x (accepted hk m) c' = candidate hk bits scalar menu x e i c)

/-- Another candidate of the same menu entry is the same point. -/
def duplicate (e : Fin r) (i : Fin (arity p)) (c : Fin s) : Bool :=
  decide (∃ i' c', (i', c') ≠ (i, c) ∧
    candidate hk bits scalar menu x e i' c' = candidate hk bits scalar menu x e i c)

/-- No candidate of request `i` for entry `e` is occupied or a duplicate. -/
def clean (e : Fin r) (i : Fin (arity p)) : Bool :=
  decide (∀ c, occupied hk bits scalar menu x e i c = false ∧
    duplicate hk bits scalar menu x e i c = false)

/-- At least half of the pending requests are clean for entry `e`. -/
def success (e : Fin r) : Bool :=
  decide (arity p ≤ 2 * #{i | clean hk bits scalar menu x e i = true})

/-- Entry `e` is the first successful entry. -/
def chosen (e : Fin r) : Bool :=
  decide (success hk bits scalar menu x e = true ∧
    ∀ e' < e, success hk bits scalar menu x e' = false)

/-- Request `i` is clean for the chosen entry. -/
def flag (i : Fin (arity p)) : Bool :=
  decide (∃ e, chosen hk bits scalar menu x e = true ∧ clean hk bits scalar menu x e i = true)

/-- Bit `β` of candidate point `c` of request `i` for the chosen entry. -/
def newLine (i : Fin (arity p)) (c : Fin s) (β : Fin (ℓ * b)) : Bool :=
  decide (∃ e, chosen hk bits scalar menu x e = true ∧
    candidate hk bits scalar menu x e i c β = true)

/-- A pending record with its clean flag in front and its candidate line for the chosen entry. -/
def enriched (i : Fin (arity p)) : BitString (1 + width D (ℓ * b) s) :=
  Fin.append (fun _ => flag hk bits scalar menu x i)
    (Fin.append (label x (pending hk i)) (Fin.append (target x (pending hk i))
      fun q => newLine hk bits scalar menu x i (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2))

/-- The flag key of an enriched record. -/
def flagKey : Fin 1 → Fin (1 + width D (ℓ * b) s) := Fin.castAdd _

/-- The enriched pending records, sorted with clean records first. -/
noncomputable def sortedPending : Fin (arity p) → BitString (1 + width D (ℓ * b) s) :=
  sort (fun record => toLex (record ∘ flagKey)) p false (enriched hk bits scalar menu x)

/-- The state after the phase: accepted records stay, and the sorted enriched pending records
follow without their flags. -/
noncomputable def next : BitString (2 ^ D * width D (ℓ * b) s) := fun q =>
  Fin.addCases (motive := fun _ => Bool)
    (fun m => x (finProdFinEquiv (accepted hk m, (finProdFinEquiv.symm q).2)))
    (fun j => sortedPending hk bits scalar menu x j (Fin.natAdd 1 (finProdFinEquiv.symm q).2))
    (Fin.cast hk.symm (finProdFinEquiv.symm q).1)

end Definitions

variable {hk : a + arity p = 2 ^ D}

/-- Pending request `i` sits `i` positions after the accepted block. -/
private theorem val_pending (i : Fin (arity p)) : (pending hk i).val = a + i.val := rfl

/-- Accepted request `m` sits at position `m`. -/
theorem val_accepted (m : Fin a) : (accepted (p := p) hk m).val = m.val := rfl

/-- Every position is accepted or pending. -/
theorem accepted_or_pending (m : Fin (2 ^ D)) :
    (∃ m', m = accepted hk m') ∨ ∃ i, m = pending hk i := by
  rcases Nat.lt_or_ge m.val a with h | h
  · exact Or.inl ⟨⟨m.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨m.val - a, by have := m.isLt; lia⟩,
      Fin.ext (by rw [val_pending]; dsimp only; lia)⟩

/-- A phase keeps the accepted records. -/
theorem next_accepted (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))
    (m : Fin a) (f : Fin (width D (ℓ * b) s)) :
    next hk bits scalar menu x (finProdFinEquiv (accepted hk m, f)) =
      x (finProdFinEquiv (accepted hk m, f)) := by
  have hcast : Fin.cast hk.symm (accepted hk m) = Fin.castAdd (arity p) m := Fin.ext rfl
  simp only [next, Equiv.symm_apply_apply, hcast, Fin.addCases_left]

/-- After a phase, the pending block holds the sorted enriched records without their flags. -/
theorem next_pending (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (x : BitString (2 ^ D * width D (ℓ * b) s))
    (j : Fin (arity p)) (f : Fin (width D (ℓ * b) s)) :
    next hk bits scalar menu x (finProdFinEquiv (pending hk j, f)) =
      sortedPending hk bits scalar menu x j (Fin.natAdd 1 f) := by
  have hcast : Fin.cast hk.symm (pending hk j) = Fin.natAdd a j := Fin.ext rfl
  simp only [next, Equiv.symm_apply_apply, hcast, Fin.addCases_right]

section Correctness

variable [Fintype K] [DecidableEq K]
variable (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K) {x : BitString (2 ^ D * width D (ℓ * b) s)}
  {T : Fin (2 ^ D) → Fin ℓ → K} {dirs : Fin (2 ^ D) → Fin ℓ → K}

/-- The accepted lines of a state, padded by unused slots. -/
def acceptedLines (a : ℕ) (T dirs : Fin (2 ^ D) → Fin ℓ → K) :
    Fin (2 ^ D) → Option ((Fin ℓ → K) × (Fin ℓ → K)) :=
  fun m => if m.val < a then some (T m, dirs m) else none

/-- The occupied points are the points of the accepted lines. -/
theorem mem_occupiedPoints_acceptedLines {w : Fin ℓ → K} :
    w ∈ occupiedPoints (acceptedLines a T dirs) ↔
      ∃ m : Fin (2 ^ D), m.val < a ∧ w ∈ puncturedLine (T m) (dirs m) := by
  simp only [occupiedPoints, mem_biUnion, mem_univ, true_and, acceptedLines]
  refine ⟨?_, fun ⟨m, h, hm⟩ => ⟨m, by simpa only [h, ↓reduceIte, Option.elim_some] using hm⟩⟩
  rintro ⟨m, hm⟩
  split_ifs at hm with h
  exacts [⟨m, h, hm⟩, absurd hm (Finset.notMem_empty w)]

variable (htarget : ∀ m, target x m = pointBits bits (T m))
include htarget

omit [Fintype K] [DecidableEq K] in
/-- A candidate lists the bits of its point. -/
private theorem candidate_eq (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    candidate hk bits scalar menu x e i c =
      pointBits bits (T (pending hk i) + (scalar c : K) • menu e i) := by
  rw [candidate, htarget, pointBits_add]

variable (hline : ∀ m, m.val < a → dirs m ≠ 0 ∧
  ∀ c, line x m c = pointBits bits (T m + (scalar c : K) • dirs m))
include hline

/-- A candidate is occupied exactly when its point lies on an accepted line. -/
theorem occupied_iff (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    occupied hk bits scalar menu x e i c = true ↔
      T (pending hk i) + (scalar c : K) • menu e i ∈ occupiedPoints (acceptedLines a T dirs) := by
  rw [occupied, decide_eq_true_iff, mem_occupiedPoints_acceptedLines]
  refine ⟨fun ⟨m, c', h⟩ => ?_, fun ⟨m, hm, hw⟩ => ?_⟩
  · rw [(hline _ m.isLt).2, candidate_eq bits scalar menu htarget] at h
    exact ⟨accepted hk m, m.isLt, (mem_puncturedLine_iff scalar).mpr
      ⟨c', pointBits_injective bits h⟩⟩
  · obtain ⟨c', hc'⟩ := (mem_puncturedLine_iff scalar).mp hw
    have hm_eq : accepted hk ⟨m.val, hm⟩ = m := Fin.ext rfl
    exact ⟨⟨m.val, hm⟩, c', by
      rw [hm_eq, (hline m hm).2, candidate_eq bits scalar menu htarget, hc']⟩

omit hline [Fintype K] [DecidableEq K] in
/-- A candidate is a duplicate exactly when another candidate of its entry is the same point. -/
theorem duplicate_iff (e : Fin r) (i : Fin (arity p)) (c : Fin s) :
    duplicate hk bits scalar menu x e i c = true ↔
      ∃ i' c', (i', c') ≠ (i, c) ∧ T (pending hk i') + (scalar c' : K) • menu e i' =
        T (pending hk i) + (scalar c : K) • menu e i := by
  simp only [duplicate, decide_eq_true_iff, candidate_eq bits scalar menu htarget,
    (pointBits_injective bits).eq_iff]

/-- The clean flags are exactly the clean requests of `LineCode.IsClean`, for nonzero menu
directions. -/
theorem clean_iff (hmenu : ∀ e i, menu e i ≠ 0) (e : Fin r) (i : Fin (arity p)) :
    clean hk bits scalar menu x e i = true ↔
      IsClean (occupiedPoints (acceptedLines a T dirs)) (fun i => T (pending hk i)) (menu e) i := by
  rw [clean, decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨disjoint_left.mpr fun w hw hocc => ?_,
      fun j hji => disjoint_left.mpr fun w hw hw' => ?_⟩
    · obtain ⟨c, rfl⟩ := (mem_puncturedLine_iff scalar).mp hw
      exact (occupied_iff bits scalar menu htarget hline e i c).not.mp
        (Bool.eq_false_iff.mp (h c).1) hocc
    · obtain ⟨c, rfl⟩ := (mem_puncturedLine_iff scalar).mp hw
      obtain ⟨c', hc'⟩ := (mem_puncturedLine_iff scalar).mp hw'
      exact (duplicate_iff bits scalar menu htarget e i c).not.mp
        (Bool.eq_false_iff.mp (h c).2) ⟨j, c', fun h => hji (Prod.mk.inj h).1, hc'⟩
  · intro h c
    refine ⟨Bool.eq_false_iff.mpr ((occupied_iff bits scalar menu htarget hline e i c).not.mpr
      (disjoint_left.mp h.1 ((mem_puncturedLine_iff scalar).mpr ⟨c, rfl⟩))), ?_⟩
    rw [← Bool.not_eq_true, duplicate_iff bits scalar menu htarget]
    rintro ⟨i', c', hne, heq⟩
    rcases eq_or_ne i' i with rfl | hi
    · exact hne (by rw [add_smul_injective scalar (hmenu e i') heq])
    · exact disjoint_left.mp (h.2 i' hi) ((mem_puncturedLine_iff scalar).mpr ⟨c, rfl⟩)
        ((mem_puncturedLine_iff scalar).mpr ⟨c', heq⟩)

end Correctness

/-- A phase with a universal menu keeps the state good and accepts `⌈2 ^ p / 2⌉` more
requests. -/
theorem good_next [Fintype K] [DecidableEq K] (bits : K ≃+ BitString b)
    (scalar : Fin s ≃ {c : K // c ≠ 0})
    (menu : Fin r → Fin (arity p) → Fin ℓ → K) (hmenu : IsUniversalMenu (2 ^ D) menu)
    {targets : Fin (2 ^ D) → Fin ℓ → K} {x : BitString (2 ^ D * width D (ℓ * b) s)}
    (hx : Good bits scalar targets a x) :
    Good bits scalar targets (a + (arity p + 1) / 2) (next hk bits scalar menu x) := by
  obtain ⟨π, dirs, hlabel, htarget, hline, hdisj⟩ := hx
  set T := fun m => targets (π m) with hT
  set P := fun i => T (pending hk i) with hP
  have hclean := clean_iff (hk := hk) bits scalar menu (x := x) (T := T) (dirs := dirs)
    htarget hline hmenu.1
  -- Some entry succeeds, so there is a first successful entry.
  obtain ⟨e₀, C, hC, hCclean⟩ := hmenu.2 (acceptedLines a T dirs) P
  have hsucc₀ : success hk bits scalar menu x e₀ = true := decide_eq_true <| hC.trans <|
    Nat.mul_le_mul_left 2 <| card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (hclean e₀ i).mpr (hCclean i hi)⟩
  obtain ⟨e, he, hmin⟩ := exists_min_image ({e | success hk bits scalar menu x e = true} :
    Finset (Fin r)) id ⟨e₀, by simpa using hsucc₀⟩
  simp only [mem_filter, mem_univ, true_and, id] at he hmin
  have hchosen (e' : Fin r) : chosen hk bits scalar menu x e' = true ↔ e' = e := by
    rw [chosen, decide_eq_true_iff]
    refine ⟨fun ⟨hs, hfirst⟩ =>
      (hmin e' hs).antisymm' (not_lt.mp fun h => by simp [hfirst e h] at he), fun h =>
        h ▸ ⟨he, fun e'' h'' => Bool.eq_false_iff.mpr fun hn => (hmin e'' hn).not_gt h''⟩⟩
  have hflag (i : Fin (arity p)) :
      flag hk bits scalar menu x i = clean hk bits scalar menu x e i := by
    rw [Bool.eq_iff_iff, flag, decide_eq_true_iff]
    exact ⟨fun ⟨e', h₁, h₂⟩ => (hchosen e').mp h₁ ▸ h₂, fun h => ⟨e, (hchosen e).mpr rfl, h⟩⟩
  have hnew (i : Fin (arity p)) (c : Fin s) (β : Fin (ℓ * b)) :
      newLine hk bits scalar menu x i c β = candidate hk bits scalar menu x e i c β := by
    rw [Bool.eq_iff_iff, newLine, decide_eq_true_iff]
    exact ⟨fun ⟨e', h₁, h₂⟩ => (hchosen e').mp h₁ ▸ h₂, fun h => ⟨e, (hchosen e).mpr rfl, h⟩⟩
  -- Sorting permutes the pending records and puts the clean ones first.
  obtain ⟨σ, hσ⟩ := (sort_perm (fun record => toLex (record ∘ flagKey)) p false
    (enriched hk bits scalar menu x)).exists_equiv_ofFn
  have hsorted (j : Fin (arity p)) :
      sortedPending hk bits scalar menu x j = enriched hk bits scalar menu x (σ j) := hσ j
  have hflagbit (j : Fin (arity p)) : sortedPending hk bits scalar menu x j (Fin.castAdd _ 0) =
      clean hk bits scalar menu x e (σ j) := by
    rw [hsorted, enriched, Fin.append_left, hflag]
  have hfront (j : Fin (arity p)) (hj : j.val < (arity p + 1) / 2) :
      IsClean (occupiedPoints (acceptedLines a T dirs)) P (menu e) (σ j) := by
    refine (hclean e (σ j)).mp (hflagbit j ▸ (sort_flag_eq_true_iff
      (fun record => record ∘ flagKey) p (enriched hk bits scalar menu x) j).mpr ?_)
    simp only [Function.comp_apply, flagKey, enriched, Fin.append_left, hflag]
    have := of_decide_eq_true he
    lia
  -- The new state.
  let E : Fin a ⊕ Fin (arity p) ≃ Fin (2 ^ D) := finSumFinEquiv.trans (finCongr hk)
  have hEl (m : Fin a) : E (Sum.inl m) = accepted hk m := Fin.ext rfl
  have hEr (i : Fin (arity p)) : E (Sum.inr i) = pending hk i := Fin.ext rfl
  let τ : Equiv.Perm (Fin (2 ^ D)) :=
    E.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans E)
  have hτa (m : Fin a) : τ (accepted hk m) = accepted hk m := by simp [τ, ← hEl]
  have hτp (i : Fin (arity p)) : τ (pending hk i) = pending hk (σ i) := by simp [τ, ← hEr]
  let dirs' : Fin (2 ^ D) → Fin ℓ → K :=
    fun m => Sum.elim (fun m' => dirs (accepted hk m')) (fun j => menu e (σ j)) (E.symm m)
  have hda (m : Fin a) : dirs' (accepted hk m) = dirs (accepted hk m) := by
    simp only [dirs', ← hEl, Equiv.symm_apply_apply, Sum.elim_inl]
  have hdp (i : Fin (arity p)) : dirs' (pending hk i) = menu e (σ i) := by
    simp only [dirs', ← hEr, Equiv.symm_apply_apply, Sum.elim_inr]
  -- Accepted positions after the phase.
  have hnew_acc (m : Fin (2 ^ D)) (hm : m.val < a + (arity p + 1) / 2) :
      (∃ m', m = accepted hk m') ∨
        ∃ j, m = pending hk j ∧ j.val < (arity p + 1) / 2 := by
    rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨m', rfl⟩
    · exact Or.inr ⟨j, rfl, by rw [val_pending] at hm; lia⟩
  have hsub (m : Fin a) : puncturedLine (T (accepted hk m)) (dirs (accepted hk m)) ⊆
      occupiedPoints (acceptedLines a T dirs) := fun w hw =>
    mem_occupiedPoints_acceptedLines.mpr ⟨accepted hk m, m.isLt, hw⟩
  refine ⟨τ.trans π, dirs', fun m => ?_, fun m => ?_, fun m hm => ?_, fun m m' hm hm' hne => ?_⟩
  · funext jj
    rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩
    · simp [label, next_accepted, hτa, ← hlabel]
    · simp [label, next_pending, hτp, hsorted, enriched, labelBit,
        Fin.append_right, Fin.append_left, ← hlabel]
  · funext β
    rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩
    · simp [target, next_accepted, hτa, ← htarget]
    · simp [target, next_pending, hτp, hsorted, enriched, targetBit,
        Fin.append_right, Fin.append_left, ← htarget]
  · rcases hnew_acc m hm with ⟨m', rfl⟩ | ⟨j, rfl, hj⟩
    · rw [hda]
      refine ⟨(hline _ m'.isLt).1, fun c => funext fun β => ?_⟩
      simpa only [line, next_accepted, Equiv.trans_apply, hτa] using
        congrFun ((hline _ m'.isLt).2 c) β
    · rw [hdp]
      refine ⟨hmenu.1 e (σ j), fun c => funext fun β => ?_⟩
      simp only [line, next_pending, Equiv.trans_apply, hτp, hsorted, enriched, lineBit]
      rw [Fin.append_right, Fin.append_right, Fin.append_right, Equiv.symm_apply_apply, hnew,
        candidate_eq bits scalar menu htarget]
  · rcases hnew_acc m hm with ⟨m₁, rfl⟩ | ⟨j, rfl, hj⟩ <;>
      rcases hnew_acc m' hm' with ⟨m₂, rfl⟩ | ⟨j', rfl, hj'⟩ <;>
      simp only [Equiv.trans_apply, hτa, hτp, hda, hdp]
    · exact hdisj _ _ m₁.isLt m₂.isLt hne
    · exact ((hfront j' hj').1.mono_right (hsub m₁)).symm
    · exact (hfront j hj).1.mono_right (hsub m₂)
    · exact (hfront j hj).2 (σ j') fun h => hne (by rw [σ.injective h])

end Phase

/-! ### A circuit for one scheduler phase -/

section PhaseCircuit

open Finset BitString BitonicSort

variable {K : Type*} [Field K] {ℓ b s D p a r : ℕ}
  (hk : a + arity p = 2 ^ D) (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
  (menu : Fin r → Fin (arity p) → Fin ℓ → K)
  {src : Set (BooleanFunction (2 ^ D * width D (ℓ * b) s))}

/-- Stage 1: each candidate bit is an input bit or its negation. -/
private theorem synthesis_candidate (hin : inputs _ ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
        fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2)
      (r * arity p * s * (ℓ * b)) := by
  refine (Synthesis.family _ (fun _ => 1) fun q => ?_).mono Set.Subset.rfl Set.Subset.rfl
    (le_of_eq ?_)
  · obtain ⟨e, i, c, β⟩ := q
    let w := finProdFinEquiv (pending hk i, targetBit (D := D) (s := s) β)
    have hw : (fun x : BitString (2 ^ D * width D (ℓ * b) s) => x w) ∈ src := hin ⟨w, rfl⟩
    cases hb : pointBits bits ((scalar c : K) • menu e i) β
    · have : (fun x => candidate hk bits scalar menu x e i c β) = fun x => x w := by
        funext x
        simp only [candidate, Pi.add_apply, hb, Bool.add_eq_xor, Bool.xor_false]
        rfl
      simpa only [this] using (Synthesis.of_mem hw).mono Set.Subset.rfl Set.Subset.rfl
        (Nat.zero_le 1)
    · have : (fun x => candidate hk bits scalar menu x e i c β) = fun x => !x w := by
        funext x
        simp only [candidate, Pi.add_apply, hb, Bool.add_eq_xor, Bool.xor_true]
        rfl
      simpa only [this] using (Synthesis.of_mem hw).not
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one,
      Nat.mul_assoc]

/-- Stage 2: occupancy by one shared OR lookup among the accepted line points. -/
private theorem synthesis_occupied (hin : inputs _ ⊆ src)
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
        fun x => occupied hk bits scalar menu x q.1 q.2.1 q.2.2)
      (48 * (r * arity p * s + a * s + 1) * (Nat.clog 2 (r * arity p * s + a * s) + 1) ^ 2 *
        (ℓ * b + 1 + 1)) := by
  classical
  let ι := (Fin a × Fin s × Fin (ℓ * b)) ⊕ (Fin r × Fin (arity p) × Fin s × Fin (ℓ * b))
  let eι := Fintype.equivFin ι
  let eS := Fintype.equivFin (Fin a × Fin s)
  let eQ := Fintype.equivFin (Fin r × Fin (arity p) × Fin s)
  let g : Fin (Fintype.card ι) → BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w =>
    Sum.elim (fun q x => x (finProdFinEquiv (accepted hk q.1, lineBit q.2.1 q.2.2)))
      (fun q x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) (eι.symm w)
  have hg : ∀ w, g w ∈ src := by
    intro w
    rcases h : eι.symm w with q | q
    · simp only [g, h, Sum.elim_inl]
      exact hin ⟨_, rfl⟩
    · simp only [g, h, Sum.elim_inr]
      exact hcand ⟨q, rfl⟩
  let sourceKeys : Fin (Fintype.card (Fin a × Fin s)) → Fin (ℓ * b) →
      Fin (Fintype.card ι) ⊕ Bool :=
    fun q β => .inl (eι (.inl ((eS.symm q).1, (eS.symm q).2, β)))
  let sourceValues : Fin (Fintype.card (Fin a × Fin s)) → Fin 1 →
      Fin (Fintype.card ι) ⊕ Bool := fun _ _ => .inr true
  let queryKeys : Fin (Fintype.card (Fin r × Fin (arity p) × Fin s)) → Fin (ℓ * b) →
      Fin (Fintype.card ι) ⊕ Bool :=
    fun q β => .inl (eι (.inr ((eQ.symm q).1, (eQ.symm q).2.1, (eQ.symm q).2.2, β)))
  refine (Synthesis.circuit (batchOrCircuit sourceKeys sourceValues queryKeys) g hg).mono
    Set.Subset.rfl ?_ ?_
  · rintro _ ⟨⟨e, i, c⟩, rfl⟩
    refine ⟨finProdFinEquiv (eQ (e, i, c), 0), funext fun x => Bool.eq_iff_iff.mpr ?_⟩
    beta_reduce
    have hsk (q : Fin (Fintype.card (Fin a × Fin s))) :
        substitute (sourceKeys q) (fun w => g w x) =
          line x (accepted hk (eS.symm q).1) (eS.symm q).2 := by
      funext β
      simp only [substitute, sourceKeys, g, Sum.elim_inl, Equiv.symm_apply_apply, line]
    have hqk : substitute (queryKeys (eQ (e, i, c))) (fun w => g w x) =
        candidate hk bits scalar menu x e i c := by
      funext β
      simp only [substitute, queryKeys, g, Sum.elim_inr, Sum.elim_inl, Equiv.symm_apply_apply]
    have hsv (q : Fin (Fintype.card (Fin a × Fin s))) :
        substitute (sourceValues q) (fun w => g w x) 0 = true := rfl
    rw [eval_batchOrCircuit_iff, occupied, decide_eq_true_iff]
    simp only [hsk, hqk, hsv, and_true]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨(eS.symm q).1, (eS.symm q).2, hq⟩
    · rintro ⟨m, c', hm⟩
      exact ⟨eS (m, c'), by simpa only [Equiv.symm_apply_apply] using hm⟩
  · refine (size_batchOrCircuit_le sourceKeys sourceValues queryKeys).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

/-- Stage 3: for each menu entry, duplicate flags among its candidates. Padding records carry a
true tag bit, so they never repeat a candidate. -/
private theorem synthesis_duplicate
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
        fun x => duplicate hk bits scalar menu x q.1 q.2.1 q.2.2)
      (r * ((duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1))
        (Nat.clog 2 (arity p * s))).size + 2)) := by
  classical
  let d := Nat.clog 2 (arity p * s)
  let pad := arity d - arity p * s
  have hpad : arity p * s + pad = arity d := by
    have : arity p * s ≤ arity d := by
      rw [arity_eq_two_pow d]
      exact Nat.le_pow_clog Nat.one_lt_two _
    lia
  let ι := Fin (arity p) × Fin s × Fin (ℓ * b)
  let eι := Fintype.equivFin ι
  let slot : Fin (arity p) × Fin s → Fin (arity d) :=
    fun ic => Fin.cast hpad (Fin.castAdd pad (finProdFinEquiv ic))
  let ρ : Fin (arity d * (ℓ * b + 1)) → Fin (Fintype.card ι) ⊕ Bool := fun q =>
    Fin.addCases (motive := fun _ => Fin (Fintype.card ι) ⊕ Bool)
      (fun j => Fin.cases (.inr false) (fun β => .inl (eι ((finProdFinEquiv.symm j).1,
        (finProdFinEquiv.symm j).2, β))) (finProdFinEquiv.symm q).2)
      (fun _ => Fin.cases (.inr true) (fun _ => .inr false) (finProdFinEquiv.symm q).2)
      (Fin.cast hpad.symm (finProdFinEquiv.symm q).1)
  let circuit := (duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1)) d).comp
    (substituteCircuit ρ)
  have hentry (e : Fin r) : Synthesis interpretation src
      (Set.range fun q : Fin (arity p) × Fin s =>
        fun x => duplicate hk bits scalar menu x e q.1 q.2)
      ((duplicateFlagsCircuit (id : Fin (ℓ * b + 1) → Fin (ℓ * b + 1)) d).size + 2) := by
    let g : Fin (Fintype.card ι) → BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w x =>
      candidate hk bits scalar menu x e (eι.symm w).1 (eι.symm w).2.1 (eι.symm w).2.2
    refine (Synthesis.circuit circuit g fun w => hcand ⟨(e, eι.symm w), rfl⟩).mono
      Set.Subset.rfl ?_ (by simp only [circuit, Circuit.size_comp, size_substituteCircuit]; lia)
    rintro _ ⟨⟨i, c⟩, rfl⟩
    refine ⟨slot (i, c), funext fun x => Bool.eq_iff_iff.mpr ?_⟩
    let y : BitString (Fintype.card ι) := fun w => g w x
    -- The records seen by the duplicate circuit.
    let row := BitString.block (substitute ρ y)
    have hreal (i' : Fin (arity p)) (c' : Fin s) :
        row (slot (i', c')) = Fin.cons false (candidate hk bits scalar menu x e i' c') := by
      funext f
      simp only [row, BitString.block, substitute, ρ, slot, Equiv.symm_apply_apply,
        Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
      refine Fin.cases ?_ (fun β => ?_) f
      · simp only [Fin.cases_zero, Fin.cons_zero, Sum.elim_inr, id]
      · simp only [Fin.cases_succ, Fin.cons_succ, Sum.elim_inl, y, g, Equiv.symm_apply_apply]
    have hpadRow (j : Fin pad) : row (Fin.cast hpad (Fin.natAdd _ j)) 0 = true := by
      simp only [row, BitString.block, substitute, ρ, Equiv.symm_apply_apply,
        Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, Fin.cases_zero, Sum.elim_inr, id]
    simp only [circuit, Circuit.eval_comp, eval_substituteCircuit]
    rw [eval_duplicateFlagsCircuit_iff, duplicate, decide_eq_true_iff]
    simp only [Function.comp_id]
    change (∃ j, j ≠ slot (i, c) ∧ row j = row (slot (i, c))) ↔ _
    constructor
    · rintro ⟨j, hne, heq⟩
      obtain ⟨j, rfl⟩ := (finCongr hpad).surjective j
      induction j using Fin.addCases with
      | left j =>
        obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective j
        change slot (i', c') ≠ slot (i, c) at hne
        change row (slot (i', c')) = row (slot (i, c)) at heq
        rw [hreal, hreal] at heq
        exact ⟨i', c', fun h => hne (congrArg slot h), funext fun β => congrFun heq β.succ⟩
      | right j =>
        have := congrFun heq 0
        rw [show (finCongr hpad) (Fin.natAdd _ j) = Fin.cast hpad (Fin.natAdd _ j) from rfl,
          hpadRow, hreal] at this
        exact absurd this (by simp)
    · rintro ⟨i', c', hne, heq⟩
      refine ⟨slot (i', c'), fun h => hne ?_, by rw [hreal, hreal, heq]⟩
      exact finProdFinEquiv.injective (Fin.castAdd_injective _ _ (Fin.cast_injective hpad h))
  refine (Synthesis.iUnion _ _ hentry).mono Set.Subset.rfl ?_ (le_of_eq ?_)
  · rintro _ ⟨⟨e, i, c⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨e, ⟨(i, c), rfl⟩⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rfl

/-- Stage 4: a request is clean when no candidate is occupied or a duplicate. -/
private theorem synthesis_clean
    (hocc : (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
      fun x => occupied hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src)
    (hdup : (Set.range fun q : Fin r × Fin (arity p) × Fin s =>
      fun x => duplicate hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin r × Fin (arity p) => fun x => clean hk bits scalar menu x q.1 q.2)
      (r * arity p * (2 * s + 2)) := by
  refine (Synthesis.family _ (fun _ => 2 * s + 2) fun q => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (le_of_eq ?_)
  · obtain ⟨e, i⟩ := q
    have h := (Synthesis.exists_mem (s := src) univ
      (fun c x => occupied hk bits scalar menu x e i c || duplicate hk bits scalar menu x e i c)
      (fun _ => 1) fun c _ => (Synthesis.of_mem (hocc ⟨(e, i, c), rfl⟩)).or
        (Synthesis.of_mem (hdup ⟨(e, i, c), rfl⟩))).not
    refine (Synthesis.congr_iff h fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl (le_of_eq ?_)
    · rw [clean, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
      simp only [mem_univ, true_and, Bool.or_eq_true, not_exists, not_or, Bool.not_eq_true]
    · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      lia
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

/-- Stage 5: an entry succeeds when its sorted clean flags are true at position
`⌈2 ^ p / 2⌉ - 1`. -/
private theorem synthesis_success
    (hclean : (Set.range fun q : Fin r × Fin (arity p) =>
      fun x => clean hk bits scalar menu x q.1 q.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun e : Fin r => fun x => success hk bits scalar menu x e)
      (r * (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size) := by
  have hpos : 0 < arity p := by grind [arity_eq_two_pow]
  let j₀ : Fin (arity p) := ⟨(arity p + 1) / 2 - 1, by lia⟩
  have hentry (e : Fin r) : Synthesis interpretation src
      (Set.range fun _ : Unit => fun x => success hk bits scalar menu x e)
      (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size := by
    let g : Fin (arity p * 1) → BooleanFunction (2 ^ D * width D (ℓ * b) s) :=
      fun q x => clean hk bits scalar menu x e (finProdFinEquiv.symm q).1
    refine (Synthesis.circuit (bitonicSortCircuit id p false) g
      fun q => hclean ⟨(e, _), rfl⟩).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨-, rfl⟩
    refine ⟨finProdFinEquiv (j₀, 0), funext fun x => ?_⟩
    have h := congrFun (congrFun
      (eval_bitonicSortCircuit (id : Fin 1 → Fin 1) p false (fun q => g q x)) j₀) 0
    have hin : BitString.block (fun q => g q x) =
        fun i _ => clean hk bits scalar menu x e i := by
      funext i f
      simp only [BitString.block, g, Equiv.symm_apply_apply]
    rw [hin] at h
    have hflag := sort_flag_eq_true_iff (fun r : BitString 1 => r ∘ id) p
      (fun i _ => clean hk bits scalar menu x e i) j₀
    change (bitonicSortCircuit id p false).eval interpretation (fun q => g q x)
      (finProdFinEquiv (j₀, 0)) = success hk bits scalar menu x e
    rw [show (bitonicSortCircuit id p false).eval interpretation (fun q => g q x)
      (finProdFinEquiv (j₀, 0)) = _ from h, Bool.eq_iff_iff, success, decide_eq_true_iff]
    refine hflag.trans ?_
    simp only [Function.comp_id, j₀]
    lia
  refine (Synthesis.iUnion _ _ hentry).mono Set.Subset.rfl ?_ (le_of_eq ?_)
  · rintro _ ⟨e, rfl⟩
    exact Set.mem_iUnion.mpr ⟨e, ⟨(), rfl⟩⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Stage 6: the first successful entry, from shared prefix disjunctions. -/
private theorem synthesis_chosen
    (hsucc : (Set.range fun e : Fin r => fun x => success hk bits scalar menu x e) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) (3 * r) := by
  let F : Fin r → BooleanFunction (2 ^ D * width D (ℓ * b) s) :=
    fun e x => success hk bits scalar menu x e
  have hpre := Synthesis.prefixOr F fun e => hsucc ⟨e, rfl⟩
  refine (hpre.trans (Synthesis.family _ (fun _ => 2) fun e => ?_)).mono Set.Subset.rfl
    Set.Subset.rfl (le_of_eq ?_)
  · have hF : F e ∈ src ∪ Set.range fun e : Fin r => Boolean.prefixOr F e.val :=
      Or.inl (hsucc ⟨e, rfl⟩)
    rcases he : e.val with _ | j
    · have : (fun x => chosen hk bits scalar menu x e) = F e := by
        funext x
        rw [Bool.eq_iff_iff, chosen, decide_eq_true_iff]
        refine ⟨And.left, fun h => ⟨h, fun e' he' => ?_⟩⟩
        have := Fin.lt_def.mp he'
        lia
      rw [this]
      exact (Synthesis.of_mem hF).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 2)
    · have hj : j < r := by have := e.isLt; lia
      have hP : Boolean.prefixOr F j ∈
          src ∪ Set.range fun e : Fin r => Boolean.prefixOr F e.val :=
        Or.inr ⟨⟨j, hj⟩, rfl⟩
      have : (fun x => chosen hk bits scalar menu x e) =
          fun x => F e x && !Boolean.prefixOr F j x := by
        funext x
        rw [Bool.eq_iff_iff, chosen, decide_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true',
          Boolean.prefixOr, decide_eq_false_iff_not]
        simp only [not_exists, not_and, Bool.not_eq_true, F]
        refine and_congr Iff.rfl ⟨fun h e' he' => h e' (Fin.lt_def.mpr (by lia)),
          fun h e' he' => h e' (by have := Fin.lt_def.mp he'; lia)⟩
      rw [this]
      exact (Synthesis.of_mem hF).and (Synthesis.of_mem hP).not
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    lia

/-- Stage 7: the clean flag of each request for the chosen entry. -/
private theorem synthesis_flag
    (hchosen : (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) ⊆ src)
    (hclean : (Set.range fun q : Fin r × Fin (arity p) =>
      fun x => clean hk bits scalar menu x q.1 q.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun i : Fin (arity p) => fun x => flag hk bits scalar menu x i)
      (arity p * (2 * r + 1)) := by
  refine (Synthesis.family _ (fun _ => 2 * r + 1) fun i => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (le_of_eq ?_)
  · have h := Synthesis.exists_mem (s := src) univ
      (fun e x => chosen hk bits scalar menu x e && clean hk bits scalar menu x e i)
      (fun _ => 1) fun e _ => (Synthesis.of_mem (hchosen ⟨e, rfl⟩)).and
        (Synthesis.of_mem (hclean ⟨(e, i), rfl⟩))
    refine (Synthesis.congr_iff h fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl (le_of_eq ?_)
    · simp only [flag, decide_eq_true_iff, mem_univ, true_and, Bool.and_eq_true]
    · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      lia
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Stage 7: the candidate line of each request for the chosen entry. -/
private theorem synthesis_newLine
    (hchosen : (Set.range fun e : Fin r => fun x => chosen hk bits scalar menu x e) ⊆ src)
    (hcand : (Set.range fun q : Fin r × Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => candidate hk bits scalar menu x q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin (arity p) × Fin s × Fin (ℓ * b) =>
        fun x => newLine hk bits scalar menu x q.1 q.2.1 q.2.2)
      (arity p * s * (ℓ * b) * (2 * r + 1)) := by
  refine (Synthesis.family _ (fun _ => 2 * r + 1) fun q => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (le_of_eq ?_)
  · obtain ⟨i, c, β⟩ := q
    have h := Synthesis.exists_mem (s := src) univ
      (fun e x => chosen hk bits scalar menu x e && candidate hk bits scalar menu x e i c β)
      (fun _ => 1) fun e _ => (Synthesis.of_mem (hchosen ⟨e, rfl⟩)).and
        (Synthesis.of_mem (hcand ⟨(e, i, c, β), rfl⟩))
    refine (Synthesis.congr_iff h fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl (le_of_eq ?_)
    · simp only [newLine, decide_eq_true_iff, mem_univ, true_and, Bool.and_eq_true]
    · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      lia
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
      Nat.mul_assoc]

/-- Stage 8: the enriched pending records, sorted with clean records first. -/
private theorem synthesis_sortedPending (hin : inputs _ ⊆ src)
    (hflag : (Set.range fun i : Fin (arity p) => fun x => flag hk bits scalar menu x i) ⊆ src)
    (hnew : (Set.range fun q : Fin (arity p) × Fin s × Fin (ℓ * b) =>
      fun x => newLine hk bits scalar menu x q.1 q.2.1 q.2.2) ⊆ src) :
    Synthesis interpretation src
      (Set.range fun q : Fin (arity p) × Fin (1 + width D (ℓ * b) s) =>
        fun x => sortedPending hk bits scalar menu x q.1 q.2)
      (bitonicSortCircuit (flagKey (D := D) (ℓ := ℓ) (b := b) (s := s)) p false).size := by
  let g : Fin (arity p * (1 + width D (ℓ * b) s)) →
      BooleanFunction (2 ^ D * width D (ℓ * b) s) := fun w x =>
    enriched hk bits scalar menu x (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  have hg (w) : g w ∈ src := by
    obtain ⟨⟨i, f⟩, rfl⟩ := finProdFinEquiv.surjective w
    simp only [g, Equiv.symm_apply_apply]
    induction f using Fin.addCases with
    | left f =>
      simp only [enriched, Fin.append_left]
      exact hflag ⟨i, rfl⟩
    | right f =>
      induction f using Fin.addCases with
      | left j =>
        simp only [enriched, Fin.append_right, Fin.append_left, label]
        exact hin ⟨_, rfl⟩
      | right f =>
        induction f using Fin.addCases with
        | left β =>
          simp only [enriched, Fin.append_right, Fin.append_left, target]
          exact hin ⟨_, rfl⟩
        | right q =>
          simp only [enriched, Fin.append_right]
          exact hnew ⟨(i, (finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2), rfl⟩
  refine (Synthesis.circuit (bitonicSortCircuit flagKey p false) g hg).mono Set.Subset.rfl ?_
    le_rfl
  rintro _ ⟨⟨j, f⟩, rfl⟩
  refine ⟨finProdFinEquiv (j, f), funext fun x => ?_⟩
  have h := congrFun (congrFun
    (eval_bitonicSortCircuit flagKey p false (fun w => g w x)) j) f
  have hin : BitString.block (fun w => g w x) = enriched hk bits scalar menu x := by
    funext i f
    simp only [BitString.block, g, Equiv.symm_apply_apply]
  rw [hin] at h
  exact h

/-- The phase output is available once the sorted pending records are. -/
theorem next_mem (hin : inputs _ ⊆ src)
    (hsort : (Set.range fun q : Fin (arity p) × Fin (1 + width D (ℓ * b) s) =>
      fun x => sortedPending hk bits scalar menu x q.1 q.2) ⊆ src)
    (q : Fin (2 ^ D * width D (ℓ * b) s)) : (fun x => next hk bits scalar menu x q) ∈ src := by
  obtain ⟨⟨m, f⟩, rfl⟩ := finProdFinEquiv.surjective q
  rcases accepted_or_pending (hk := hk) m with ⟨m', rfl⟩ | ⟨j, rfl⟩
  · simp only [next_accepted]
    exact hin ⟨_, rfl⟩
  · simp only [next_pending]
    exact hsort ⟨(j, Fin.natAdd 1 f), rfl⟩

/-- The gate budget of one phase with `2 ^ p` pending and `a` accepted records and a menu of `r`
entries: the sum of the eight stage budgets. It counts every gate, including constants. -/
def phaseCost (D L s p a r : ℕ) : ℕ :=
  r * arity p * s * L +
  48 * (r * arity p * s + a * s + 1) * (Nat.clog 2 (r * arity p * s + a * s) + 1) ^ 2 *
    (L + 1 + 1) +
  r * ((duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1))
    (Nat.clog 2 (arity p * s))).size + 2) +
  r * arity p * (2 * s + 2) +
  r * (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size +
  3 * r +
  arity p * (2 * r + 1) +
  arity p * s * L * (2 * r + 1) +
  (bitonicSortCircuit (Fin.castAdd (width D L s) : Fin 1 → Fin (1 + width D L s)) p false).size

/-- **One scheduler phase.** Some circuit computes `next` exactly, on every input, within
`phaseCost` gates; the size counts every gate, including constants. -/
theorem exists_next_circuit :
    ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
      c.Computes interpretation (next hk bits scalar menu) ∧
        c.size ≤ phaseCost D (ℓ * b) s p a r := by
  have h1 := synthesis_candidate hk bits scalar menu
    (src := inputs (2 ^ D * width D (ℓ * b) s)) Set.Subset.rfl
  have h2 := h1.comp (synthesis_occupied hk bits scalar menu Set.subset_union_left
    Set.subset_union_right)
  have h3 := h2.comp (synthesis_duplicate hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h4 := h3.comp (synthesis_clean hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto)
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h5 := h4.comp (synthesis_success hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h6 := h5.comp (synthesis_chosen hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h7 := h6.comp (synthesis_flag hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto)
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h8 := h7.comp (synthesis_newLine hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto)
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h9 := h8.comp (synthesis_sortedPending hk bits scalar menu
    (by intro _ h; simp only [Set.mem_union]; tauto)
    (by intro _ h; simp only [Set.mem_union]; tauto)
    (by intro _ h; simp only [Set.mem_union]; tauto))
  have h10 := h9.trans (Synthesis.of_subset (t := Set.range fun q x =>
    next hk bits scalar menu x q) (by
      rintro _ ⟨q, rfl⟩
      exact next_mem hk bits scalar menu (fun _ h => Or.inl h)
        (by intro _ h; simp only [Set.mem_union]; tauto) q))
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs h10
  exact ⟨c, hc, hsize.trans (le_of_eq (by rw [Nat.add_zero]; rfl))⟩

end PhaseCircuit

/-! ### Gate budgets of the scheduler -/

section Cost

open BitonicSort

/-- A sort of `2 ^ p` records of width `R` by `k` key bits uses at most
`(p + 1) ^ 2 * 2 ^ p * (2 * k + 2 * R + 1)` gates. -/
theorem size_bitonicSortCircuit_le {k R : ℕ} (key : Fin k → Fin R) (p : ℕ) (ascending : Bool) :
    (bitonicSortCircuit key p ascending).size ≤ (p + 1) ^ 2 * 2 ^ p * (2 * k + 2 * R + 1) := by
  have h := four_mul_size_bitonicSortCircuit key p ascending
  have hite : (if R = 0 then 0 else 6 * k + 6 * R + 2) ≤ 3 * (2 * k + 2 * R + 1) := by
    split_ifs <;> lia
  have := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ p) (Nat.mul_le_mul_right (p + 1) p.le_succ))
    hite
  ring_nf at h this ⊢
  lia

section Bounds

variable {n W S r k s L : ℕ}

private theorem pow_le_four (hW : 1 ≤ W) {i : ℕ} (hi : i ≤ 4) : W ^ i ≤ W ^ 4 :=
  Nat.pow_le_pow_right hW hi

private theorem stage1_le (hrk : r * k ≤ 4 * n * W) (hsS : s ≤ S) (hLW : L ≤ W) (hW : 1 ≤ W) :
    r * k * s * L ≤ 4 * n * S * W ^ 4 :=
  calc r * k * s * L ≤ (4 * n * W) * S * W := Nat.mul_le_mul (Nat.mul_le_mul hrk hsS) hLW
    _ = 4 * n * S * W ^ 2 := by ring
    _ ≤ 4 * n * S * W ^ 4 := Nat.mul_le_mul_left _ (pow_le_four hW (by decide))

private theorem stage2_le {X Y : ℕ} (hX : X ≤ 6 * n * S * W) (hY : Y ≤ 7 * W) (hLW : L + 2 ≤ W) :
    48 * X * Y ^ 2 * (L + 1 + 1) ≤ 14112 * n * S * W ^ 4 :=
  calc 48 * X * Y ^ 2 * (L + 1 + 1) ≤ 48 * (6 * n * S * W) * (7 * W) ^ 2 * W := by gcongr
    _ = 14112 * n * S * W ^ 4 := by ring

private theorem stage4_le (hrk : r * k ≤ 4 * n * W) (hS : S = s + 1) (hW : 1 ≤ W) :
    r * k * (2 * s + 2) ≤ 8 * n * S * W ^ 4 :=
  calc r * k * (2 * s + 2) = 2 * (r * k) * S := by rw [hS]; ring
    _ ≤ 2 * (4 * n * W) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrk)
    _ = 8 * n * S * W ^ 1 := by ring
    _ ≤ 8 * n * S * W ^ 4 := Nat.mul_le_mul_left _ (pow_le_four hW (by decide))

private theorem stage5_le {p z : ℕ} (hz : z ≤ (p + 1) ^ 2 * k * 5) (hrk : r * k ≤ 4 * n * W)
    (hp : p + 1 ≤ W) (hS : 1 ≤ S) (hW : 1 ≤ W) : r * z ≤ 20 * n * S * W ^ 4 :=
  calc r * z ≤ r * ((p + 1) ^ 2 * k * 5) := Nat.mul_le_mul_left r hz
    _ = 5 * (p + 1) ^ 2 * (r * k) := by ring
    _ ≤ 5 * W ^ 2 * (4 * n * W) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)) hrk
    _ = 20 * n * 1 * W ^ 3 := by ring
    _ ≤ 20 * n * S * W ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (pow_le_four hW (by decide))

private theorem stage6_le (hr : r ≤ 4 * n * W) (hS : 1 ≤ S) (hW : 1 ≤ W) :
    3 * r ≤ 12 * n * S * W ^ 4 :=
  calc 3 * r ≤ 3 * (4 * n * W) := Nat.mul_le_mul_left _ hr
    _ = 12 * n * 1 * W ^ 1 := by ring
    _ ≤ 12 * n * S * W ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (pow_le_four hW (by decide))

private theorem stage7_le (hrk : r * k ≤ 4 * n * W) (hkn : k ≤ n) (hS : 1 ≤ S) (hW : 1 ≤ W) :
    k * (2 * r + 1) ≤ 9 * n * S * W ^ 4 := by
  have h : n ≤ n * W := Nat.le_mul_of_pos_right _ hW
  calc k * (2 * r + 1) ≤ 9 * n * W := by
        have : k * (2 * r + 1) = 2 * (r * k) + k := by ring
        lia
    _ = 9 * n * 1 * W ^ 1 := by ring
    _ ≤ 9 * n * S * W ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (pow_le_four hW (by decide))

private theorem stage8_le (hrk : r * k ≤ 4 * n * W) (hkn : k ≤ n) (hsS : s ≤ S) (hLW : L ≤ W)
    (hW : 1 ≤ W) : k * s * L * (2 * r + 1) ≤ 9 * n * S * W ^ 4 := by
  have h : n ≤ n * W := Nat.le_mul_of_pos_right _ hW
  have h9 : k * (2 * r + 1) ≤ 9 * n * W := by
    have : k * (2 * r + 1) = 2 * (r * k) + k := by ring
    lia
  calc k * s * L * (2 * r + 1) = k * (2 * r + 1) * s * L := by ring
    _ ≤ 9 * n * W * S * W := Nat.mul_le_mul (Nat.mul_le_mul h9 hsS) hLW
    _ = 9 * n * S * W ^ 2 := by ring
    _ ≤ 9 * n * S * W ^ 4 := Nat.mul_le_mul_left _ (pow_le_four hW (by decide))

private theorem stage9_le {p z D : ℕ}
    (hz : z ≤ (p + 1) ^ 2 * k * (2 * 1 + 2 * (1 + (D + (L + s * L))) + 1))
    (hkn : k ≤ n) (hp : p + 1 ≤ W) (hDL : D + L ≤ W) (hLW : L ≤ W) (hS : S = s + 1)
    (hW : 1 ≤ W) : z ≤ 7 * n * S * W ^ 4 := by
  have hR : 2 * 1 + 2 * (1 + (D + (L + s * L))) + 1 ≤ 7 * (S * W) := by
    have : s * L ≤ s * W := Nat.mul_le_mul_left _ hLW
    have : S * W = s * W + W := by rw [hS]; ring
    lia
  calc z ≤ (p + 1) ^ 2 * k * (2 * 1 + 2 * (1 + (D + (L + s * L))) + 1) := hz
    _ ≤ W ^ 2 * n * (7 * (S * W)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) hkn) hR
    _ = 7 * n * S * W ^ 3 := by ring
    _ ≤ 7 * n * S * W ^ 4 := Nat.mul_le_mul_left _ (pow_le_four hW (by decide))

end Bounds

private theorem stage3_le {D L b s p r : ℕ} (hk : arity p ≤ 2 ^ D)
    (hrk : r * arity p ≤ 4 * 2 ^ D * (D + L + b + 2)) (hs : s < 2 ^ b) :
    r * ((duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1))
      (Nat.clog 2 (arity p * s))).size + 2) ≤ 264 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4 := by
  set W := D + L + b + 2 with hW
  set d := Nat.clog 2 (arity p * s) with hd
  have hW1 : 1 ≤ W := by lia
  have hk1 : 1 ≤ arity p := by rw [arity_eq_two_pow]; exact Nat.one_le_two_pow
  have hA : arity d ≤ 2 * (arity p * s) + 1 := by
    rw [arity_eq_two_pow]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [d]
    · have := Nat.pow_clog_le_mul Nat.one_lt_two (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hk1) hs0)
      lia
  have hA1 : 1 ≤ arity d := by rw [arity_eq_two_pow]; exact Nat.one_le_two_pow
  have hd1 : d + 1 ≤ W := by
    have := Nat.clog_le_of_le_pow ((pow_add 2 D b).symm ▸ Nat.mul_le_mul hk hs.le)
    lia
  have hsts' : sortTraceSize d ≤ W ^ 2 * arity d := by
    have h4 := arity_eq_two_pow d ▸ four_mul_sortTraceSize d
    have : d * (d + 1) * arity d ≤ W ^ 2 * arity d :=
      Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul (by lia) hd1)
    lia
  have hW3 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have e1 : sortTraceSize d * (6 * (L + 1) + 6 * (L + 1) + 8) ≤ 12 * W ^ 3 * arity d :=
    calc sortTraceSize d * (6 * (L + 1) + 6 * (L + 1) + 8) ≤ (W ^ 2 * arity d) * (12 * W) :=
          Nat.mul_le_mul hsts' (by lia)
      _ = 12 * W ^ 3 * arity d := by ring
  have e2 : (arity d - 1) * (6 * (L + 1) + 1) ≤ 6 * W ^ 3 * arity d :=
    calc (arity d - 1) * (6 * (L + 1) + 1) ≤ arity d * (6 * W ^ 3) := by gcongr <;> omega
      _ = 6 * W ^ 3 * arity d := by ring
  have e3 : 4 * arity d ≤ 4 * W ^ 3 * arity d :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 4 (Nat.pow_pos hW1))
  have hsize : (duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1)) d).size + 2 ≤
      22 * W ^ 3 * arity d := by
    rw [size_duplicateFlagsCircuit]
    lia
  have hrA : r * arity d ≤ 12 * 2 ^ D * W * (s + 1) := by
    have h1 := Nat.mul_le_mul_left r hA
    have h3 := Nat.mul_le_mul_right s hrk
    have hr := le_trans (Nat.le_mul_of_pos_right r hk1) hrk
    ring_nf at h1 h3 hr ⊢; omega
  calc r * ((duplicateFlagsCircuit (id : Fin (L + 1) → Fin (L + 1)) d).size + 2)
      ≤ r * (22 * W ^ 3 * arity d) := Nat.mul_le_mul_left r hsize
    _ = 22 * W ^ 3 * (r * arity d) := by ring
    _ ≤ 22 * W ^ 3 * (12 * 2 ^ D * W * (s + 1)) := Nat.mul_le_mul_left _ hrA
    _ = 264 * 2 ^ D * (s + 1) * W ^ 4 := by ring

/-- **The phase budget.** Under the menu-size bound and `s < 2 ^ b`, one phase costs at most
`16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4` gates, counting every gate. -/
theorem phaseCost_le {D L b s p a r : ℕ} (hk : a + arity p = 2 ^ D)
    (hr : arity p * r ≤ 2 ^ D * (2 + 3 * L) + 2 * arity p) (hs : s < 2 ^ b) :
    phaseCost D L s p a r ≤ 16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4 := by
  have hkn : arity p ≤ 2 ^ D := by lia
  have hpD : p ≤ D := Nat.le_of_not_lt fun h => by
    have := (arity_eq_two_pow p).symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two h
    lia
  have hk1 : 1 ≤ arity p := by rw [arity_eq_two_pow]; exact Nat.one_le_two_pow
  have hW1 : 1 ≤ D + L + b + 2 := by lia
  have hrk : r * arity p ≤ 4 * 2 ^ D * (D + L + b + 2) := by
    ring_nf at hr ⊢; omega
  have hr' : r ≤ 4 * 2 ^ D * (D + L + b + 2) := le_trans (Nat.le_mul_of_pos_right r hk1) hrk
  have hS1 : 1 ≤ s + 1 := by lia
  -- Stage 2 operands.
  have hrks := Nat.mul_le_mul_right s hrk
  have has : a * s ≤ 2 ^ D * s := Nat.mul_le_mul_right s (by omega)
  ring_nf at hrks has
  have hX : r * arity p * s + a * s + 1 ≤ 6 * 2 ^ D * (s + 1) * (D + L + b + 2) := by
    have hP1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    ring_nf; omega
  have hY : Nat.clog 2 (r * arity p * s + a * s) + 1 ≤ 7 * (D + L + b + 2) := by
    have hle : r * arity p * s + a * s ≤ 2 ^ (D + b + 4 * (D + L + b + 2)) :=
      calc r * arity p * s + a * s ≤ 2 ^ D * s * (4 * (D + L + b + 2) + 1) := by
            ring_nf; omega
        _ ≤ 2 ^ D * 2 ^ b * 2 ^ (4 * (D + L + b + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hs.le) Nat.lt_two_pow_self
        _ = 2 ^ (D + b + 4 * (D + L + b + 2)) := by rw [pow_add, pow_add]
    have := Nat.clog_le_of_le_pow hle
    lia
  have t1 := stage1_le hrk (by lia : s ≤ s + 1) (by lia : L ≤ D + L + b + 2) hW1
  have t2 := stage2_le hX hY (by lia : L + 2 ≤ D + L + b + 2)
  have t3 := stage3_le (L := L) hkn hrk hs
  have t4 := stage4_le (s := s) hrk rfl hW1
  have t5 := stage5_le (z := (bitonicSortCircuit (id : Fin 1 → Fin 1) p false).size)
    (by simpa [← arity_eq_two_pow] using size_bitonicSortCircuit_le (id : Fin 1 → Fin 1) p false)
    hrk (by lia : p + 1 ≤ D + L + b + 2) hS1 hW1
  have t6 := stage6_le hr' hS1 hW1
  have t7 := stage7_le hrk hkn hS1 hW1
  have t8 := stage8_le (L := L) (s := s) hrk hkn (by lia : s ≤ s + 1)
    (by lia : L ≤ D + L + b + 2) hW1
  have t9 := stage9_le (by
      simpa only [← arity_eq_two_pow] using size_bitonicSortCircuit_le
        (Fin.castAdd (width D L s) : Fin 1 → Fin (1 + width D L s)) p false)
    hkn (by lia : p + 1 ≤ D + L + b + 2)
    (by lia : D + L ≤ D + L + b + 2)
    (by lia : L ≤ D + L + b + 2) rfl hW1
  unfold phaseCost
  lia

end Cost

end Cslib.Circuits.Boolean.MassProduction.Scheduler

/-! ### Iterated halving scheduler -/

namespace Cslib.Circuits.Boolean.MassProduction

open BitString LineCode BitonicSort Scheduler

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s D : ℕ}

namespace Scheduler

/-- Some circuit computes `finalOutput` exactly, by sorting the records by label and reading every
request's line from the rank of its label, within the displayed number of gates. -/
private theorem exists_finalOutput_circuit (D L s : ℕ) :
    ∃ c : Circuit signature (2 ^ D * width D L s) (2 ^ D * (s * L)),
      c.Computes interpretation finalOutput ∧
        c.size ≤ (D + 1) ^ 2 * 2 ^ D * (2 * D + 2 * width D L s + 1) := by
  have h2 := arity_eq_two_pow D
  let g : Fin (arity D * width D L s) → BooleanFunction (2 ^ D * width D L s) := fun w x =>
    x (finProdFinEquiv (Fin.cast h2 (finProdFinEquiv.symm w).1, (finProdFinEquiv.symm w).2))
  have hsyn := Synthesis.circuit (I := interpretation) (s := inputs (2 ^ D * width D L s))
    (bitonicSortCircuit labelBit D true) g fun w => ⟨_, rfl⟩
  have hsub : (Set.range fun q x => finalOutput (D := D) (L := L) (s := s) x q) ⊆
      Set.range fun j x => (bitonicSortCircuit labelBit D true).eval interpretation
        (fun i => g i x) j := by
    rintro _ ⟨q, rfl⟩
    let ip := finProdFinEquiv.symm q
    let cb := finProdFinEquiv.symm ip.2
    refine ⟨finProdFinEquiv (Fin.cast h2.symm (rank ip.1), lineBit cb.1 cb.2),
      funext fun x => ?_⟩
    have hin : BitString.block (fun i => g i x) =
        fun j f => x (finProdFinEquiv (Fin.cast h2 j, f)) :=
      funext₂ fun _ _ => by simp only [BitString.block, g, Equiv.symm_apply_apply]
    have h := congrFun (congrFun (eval_bitonicSortCircuit labelBit D true (fun i => g i x))
      (Fin.cast h2.symm (rank ip.1))) (lineBit cb.1 cb.2)
    rwa [hin] at h
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs
    (hsyn.mono Set.Subset.rfl hsub le_rfl)
  refine ⟨c, hc, hsize.trans ?_⟩
  exact size_bitonicSortCircuit_le (labelBit (D := D) (L := L) (s := s)) D true

/-- The phases with `2 ^ p, 2 ^ (p - 1), …, 1` pending requests accept every remaining request:
some circuit maps every good state with `2 ^ D - 2 ^ p` accepted records to a good state with all
records accepted, within `p + 1` phase budgets. -/
private theorem exists_phases_circuit (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (hmenu : ∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu)
    (hs : s < 2 ^ b) (p : ℕ) (hp : p ≤ D) :
    ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
      (∀ targets x, Good bits scalar targets (2 ^ D - arity p) x →
        Good bits scalar targets (2 ^ D) (c.eval interpretation x)) ∧
      c.size ≤ (p + 1) * (16384 * 2 ^ D * (s + 1) * (D + ℓ * b + b + 2) ^ 4) := by
  have hkD (q : ℕ) (hq : q ≤ D) : arity q ≤ 2 ^ D := by
    rw [arity_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) hq
  have hk1 (q : ℕ) : 0 < arity q := by rw [arity_eq_two_pow]; exact Nat.two_pow_pos q
  -- One phase with `2 ^ q` pending requests.
  have phase (q : ℕ) (hq : q ≤ D) :
      ∃ c : Circuit signature (2 ^ D * width D (ℓ * b) s) (2 ^ D * width D (ℓ * b) s),
        (∀ targets x, Good bits scalar targets (2 ^ D - arity q) x →
          Good bits scalar targets (2 ^ D - arity q + (arity q + 1) / 2)
            (c.eval interpretation x)) ∧
        c.size ≤ 16384 * 2 ^ D * (s + 1) * (D + ℓ * b + b + 2) ^ 4 := by
    obtain ⟨r, hr, menu, hU⟩ := hmenu (arity q) (hk1 q) (hkD q hq)
    have hk : 2 ^ D - arity q + arity q = 2 ^ D := Nat.sub_add_cancel (hkD q hq)
    obtain ⟨c, hc, hsize⟩ := exists_next_circuit hk bits scalar menu
    refine ⟨c, fun targets x hx => ?_, hsize.trans (phaseCost_le hk hr hs)⟩
    rw [hc x]
    exact good_next bits scalar menu hU hx
  induction p with
  | zero =>
    obtain ⟨c, hc, hsize⟩ := phase 0 (Nat.zero_le D)
    refine ⟨c, fun targets x hx => ?_, by lia⟩
    have := hkD 0 (Nat.zero_le D)
    rw [arity_eq_two_pow, pow_zero] at this
    convert hc targets x hx using 2
    rw [arity_eq_two_pow, pow_zero]
    omega
  | succ p ih =>
    obtain ⟨c', hc', hsize'⟩ := ih (by lia)
    obtain ⟨c, hc, hsize⟩ := phase (p + 1) hp
    refine ⟨c'.comp c, fun targets x hx => ?_, ?_⟩
    · rw [Circuit.eval_comp]
      apply hc' targets
      have h1 := hkD (p + 1) hp
      have h2 : arity (p + 1) = arity p + arity p := rfl
      convert hc targets x hx using 2
      lia
    · rw [Circuit.size_comp]
      lia

end Scheduler

/-- The gate bound of the scheduler: `524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5`. -/
def schedulerBound (D ℓ b s : ℕ) : ℕ := 524288 * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ 5

private theorem total_le {D L b s P F : ℕ} (hb : b ≤ L)
    (hP : P ≤ (D + 1) * (16384 * 2 ^ D * (s + 1) * (D + L + b + 2) ^ 4))
    (hF : F ≤ (D + 1) ^ 2 * 2 ^ D * (2 * D + 2 * Scheduler.width D L s + 1)) :
    2 + P + F ≤ 524288 * 2 ^ D * (s + 1) * (D + L + 2) ^ 5 := by
  set V := D + L + 2 with hV
  set n := 2 ^ D with hn
  have hV1 : 1 ≤ V := by lia
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hW : D + L + b + 2 ≤ 2 * V := by lia
  have hD : D + 1 ≤ V := by lia
  have hP' : P ≤ 262144 * n * (s + 1) * V ^ 5 :=
    calc P ≤ (D + 1) * (16384 * n * (s + 1) * (D + L + b + 2) ^ 4) := hP
      _ ≤ V * (16384 * n * (s + 1) * (2 * V) ^ 4) := by gcongr
      _ = 262144 * n * (s + 1) * V ^ 5 := by ring
  have hwidth : 2 * D + 2 * Scheduler.width D L s + 1 ≤ 6 * ((s + 1) * V) := by
    have : s * L ≤ s * V := Nat.mul_le_mul_left _ (by lia)
    have : (s + 1) * V = s * V + V := by ring
    simp only [Scheduler.width]
    lia
  have hF' : F ≤ 6 * n * (s + 1) * V ^ 5 :=
    calc F ≤ (D + 1) ^ 2 * n * (2 * D + 2 * Scheduler.width D L s + 1) := hF
      _ ≤ V ^ 2 * n * (6 * ((s + 1) * V)) := by gcongr
      _ = 6 * n * (s + 1) * V ^ 3 := by ring
      _ ≤ 6 * n * (s + 1) * V ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hV1 (by decide))
  have h2 : 2 ≤ 2 * (n * (s + 1) * V ^ 5) :=
    Nat.le_mul_of_pos_right 2 (Nat.mul_pos (Nat.mul_pos hn1 (Nat.succ_pos s)) (Nat.pow_pos hV1))
  have e1 : 524288 * n * (s + 1) * V ^ 5 = 262144 * n * (s + 1) * V ^ 5 +
      6 * n * (s + 1) * V ^ 5 + 2 * (n * (s + 1) * V ^ 5) + 262136 * (n * (s + 1) * V ^ 5) := by
    ring
  lia

/-- **A near-linear scheduler circuit.** Given universal menus for every number `0 < k ≤ 2 ^ D`
of pending requests, of `r` entries with `k * r ≤ 2 ^ D * (2 + 3 ℓ b) + 2 k`, some De Morgan
circuit schedules `2 ^ D` requests: for all targets, repeated or not, it outputs in the
original order listed punctured lines through them with nonzero directions and pairwise disjoint
lines. Its size, counting every gate including constants, is at most `schedulerBound D ℓ b s`. -/
theorem exists_isScheduler (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (hmenu : ∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu) :
    ∃ c : Circuit signature (2 ^ D * (ℓ * b)) (2 ^ D * (s * (ℓ * b))),
      IsScheduler bits scalar c ∧ c.size ≤ schedulerBound D ℓ b s := by
  -- The scalars are the nonzero field elements, and the field has `2 ^ b` elements.
  have hs : s < 2 ^ b := by
    have h1 : s = Fintype.card {c : K // c ≠ 0} := by simpa using Fintype.card_congr scalar
    have h2 : Fintype.card K = 2 ^ b := by rw [Fintype.card_congr bits.toEquiv]; simp
    rw [h1, ← h2]
    exact Fintype.card_subtype_lt (x := (0 : K)) (by simp)
  -- A universal menu has nonzero directions, so the points have a coordinate.
  have hℓ : 0 < ℓ := by
    obtain ⟨r, -, menu, hU⟩ := hmenu 1 one_pos Nat.one_le_two_pow
    obtain ⟨e, -⟩ := hU.2 (fun _ => none) (fun _ => 0)
    by_contra h
    obtain rfl : ℓ = 0 := by lia
    exact hU.1 e 0 (funext fun i => i.elim0)
  obtain ⟨cP, hP, hPsize⟩ := exists_phases_circuit bits scalar hmenu hs D le_rfl
  obtain ⟨cF, hF, hFsize⟩ := exists_finalOutput_circuit D (ℓ * b) s
  let cI := substituteCircuit (initialSubstitution D (ℓ * b) s)
  refine ⟨cF.comp (cP.comp cI), fun targets => ?_, ?_⟩
  · have h0 : Good bits scalar targets (2 ^ D - arity D)
        (cI.eval interpretation (targetBits bits targets)) := by
      rw [eval_substituteCircuit, arity_eq_two_pow, Nat.sub_self]
      exact good_initial bits scalar targets
    obtain ⟨dirs, hne, hdisj, heq⟩ := finalOutput_eq_lineBits bits scalar (hP targets _ h0)
    refine ⟨dirs, hne, hdisj, ?_⟩
    rw [Circuit.eval_comp, Circuit.eval_comp, hF]
    exact heq
  · rw [Circuit.size_comp, Circuit.size_comp, size_substituteCircuit, schedulerBound]
    exact total_le (Nat.le_mul_of_pos_left b hℓ) hPsize hFsize

end Cslib.Circuits.Boolean.MassProduction
