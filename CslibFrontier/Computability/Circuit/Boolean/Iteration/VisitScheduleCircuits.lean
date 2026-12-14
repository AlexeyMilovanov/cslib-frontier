/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.NavigationWord
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.Optimization
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.ForestNavigation
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Depth
import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
import CslibFrontier.Computability.Circuit.Boolean.Iteration.LabelCircuit
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Permutation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Synthesis
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Compressed-forest navigation, first hitting times, and complete visit-schedule circuits

For any finite map `f : BitString n → BitString n` and pair input `z : BitString (n + n)` split
into `inputLeft z` and `inputRight z`, this module constructs square-root-size native De Morgan
circuits deciding reachability, first hitting times, minimal return periods, and complete visit
schedules:

* **Pair feature extraction and navigation synthesis:** extracts `(n + 3)`-bit transient depths
  (`synthesis_depthWord`) and cycle-label fields (`synthesis_label_parts`), and combines them with
  either an external transient-reachability circuit (`synthesis_navigation_given_flag`) or binary
  powering (`synthesis_navigation`) to synthesize `navigationBits`.
* **Compressed-forest records and transient reachability:** encodes subtree interval labels
  (`forestLabelWord`) and compressed-edge anchor records (`forestAnchorWord`), builds shared fixed
  dictionary lookups (`synthesis_fixed_dictionary`), packages the checkpoint-forest tables
  (`ForestCircuitTables`, `exists_forest_circuit_tables`), and synthesizes the query subcircuits
  (`synthesis_prefix_hit`, `synthesis_selected_mark`, `synthesis_selected_anchor`,
  `synthesis_interval_containment`) into the transient reachability circuit
  (`synthesis_transient_forest_reachability`, `forest_transient_circuit`).
* **Reachability, first hitting times, and complete visit schedules:** combines transient forest
  reachability with cycle labels and minimal return periods (`minimal_period_circuit`) to compute
  general reachability (`forest_reachability_circuit`, `forest_reachability_optimized`), paired
  reachability and first hitting time (`navigation_circuit`, `reachability_hitting_time`), and
  complete visit-schedule records characterizing all visit times and bounded visit counts
  (`visit_schedule_circuit`, `visit_schedule_optimized`).

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.inputLeft`,
  `Cslib.Circuits.Boolean.Iteration.inputRight`: pair-input projections.
* `Cslib.Circuits.Boolean.Iteration.forestLabelWord`,
  `Cslib.Circuits.Boolean.Iteration.forestLowWord`,
  `Cslib.Circuits.Boolean.Iteration.forestHighWord`,
  `Cslib.Circuits.Boolean.Iteration.forestAnchorWord`,
  `Cslib.Circuits.Boolean.Iteration.forestAnchorState`,
  `Cslib.Circuits.Boolean.Iteration.forestAnchorLabels`,
  `Cslib.Circuits.Boolean.Iteration.forestAnchorDepth`: forest interval and anchor record codecs.
* `Cslib.Circuits.Boolean.Iteration.dictionaryCost`,
  `Cslib.Circuits.Boolean.Iteration.ForestCircuitTables`,
  `Cslib.Circuits.Boolean.Iteration.transientForestCost`,
  `Cslib.Circuits.Boolean.Iteration.navigationBudget`: compressed-forest tables and gate budgets.
* `Cslib.Circuits.Boolean.Iteration.visitScheduleWidth`,
  `Cslib.Circuits.Boolean.Iteration.visitScheduleFirst`,
  `Cslib.Circuits.Boolean.Iteration.visitSchedulePeriod`,
  `Cslib.Circuits.Boolean.Iteration.visitScheduleContains`,
  `Cslib.Circuits.Boolean.Iteration.visitScheduleCount`: visit-schedule records and semantics.

## Main results

* `Cslib.Circuits.Boolean.Iteration.synthesis_depthWord`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_label_parts`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_navigation_given_flag`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_navigation`: feature extraction and navigation word
  synthesis.
* `Cslib.Circuits.Boolean.Iteration.forest_label_interval`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_fixed_dictionary`,
  `Cslib.Circuits.Boolean.Iteration.exists_forest_circuit_tables`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_prefix_hit`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_selected_mark`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_selected_anchor`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_interval_containment`,
  `Cslib.Circuits.Boolean.Iteration.synthesis_transient_forest_reachability`: compressed-forest
  query synthesis.
* `Cslib.Circuits.Boolean.Iteration.forest_dictionary_cost_le`,
  `Cslib.Circuits.Boolean.Iteration.transientForestCost_le`,
  `Cslib.Circuits.Boolean.Iteration.forest_transient_circuit`,
  `Cslib.Circuits.Boolean.Iteration.navigationOverhead_le`,
  `Cslib.Circuits.Boolean.Iteration.forest_reachability_circuit`,
  `Cslib.Circuits.Boolean.Iteration.forest_reachability_optimized`: general reachability circuits.
* `Cslib.Circuits.Boolean.Iteration.navigation_circuit`,
  `Cslib.Circuits.Boolean.Iteration.navigationBudget_le`,
  `Cslib.Circuits.Boolean.Iteration.reachability_hitting_time`,
  `Cslib.Circuits.Boolean.Iteration.minimal_period_circuit`,
  `Cslib.Circuits.Boolean.Iteration.visitScheduleCount_spec`,
  `Cslib.Circuits.Boolean.Iteration.visit_schedule_circuit`,
  `Cslib.Circuits.Boolean.Iteration.visit_schedule_optimized`: first-hitting-time, minimal-period,
  and complete visit-schedule circuits.

## References

* Adapted from lean/Proofs/{NavigationFeatures,NavigationSynthesis,ForestCircuitRecords,
  ForestRecordQueries,ForestQuerySynthesis,ForestCircuits,NavigationCircuits,
  VisitScheduleCircuits}.lean in [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

/-! ### Depth and cycle-label feature extraction -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

attribute [local instance] lexOrder

variable {n : ℕ}

/-- The first `n`-bit state in a pair input: `BitString.fstBits` at `a = b = n`. -/
abbrev inputLeft (z : BitString (n + n)) : BitString n :=
  BitString.fstBits z

/-- The second `n`-bit state in a pair input: `BitString.sndBits` at `a = b = n`. -/
abbrev inputRight (z : BitString (n + n)) : BitString n :=
  BitString.sndBits z

/-- Evaluate a depth circuit on an available state and widen its output to `n + 3` bits. -/
theorem synthesis_depthWord (f : BitString n → BitString n)
    (depth : Circuit signature n (n + 2))
    (hd : ∀ x, BitString.equivBitVec (depth.eval interpretation x) =
      BitVec.ofNat (n + 2) (transientDepth f x))
    (s : Set (BooleanFunction (n + n))) (x : BitString (n + n) → BitString n)
    (hx : wires x ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun z => depthWord f (x z)) depth.size := by
  have hc := Synthesis.circuit (I := interpretation) (s := s) depth
    (fun i z => x z i) (fun bit => hx ⟨bit, rfl⟩)
  let raw := fun z => BitString.equivBitVec (depth.eval interpretation (x z))
  have hraw : wordWires raw ⊆ s ∪ Set.range (fun j z => depth.eval interpretation (x z) j) := by
    rintro _ ⟨bit, rfl⟩
    simpa only [raw, BitString.getLsbD_equivBitVec, Set.mem_union] using Or.inr ⟨bit, rfl⟩
  have hresize := wordWires_setWidth_subset (v := n + 3) hraw (Or.inl hz)
  have he : (fun z => (raw z).setWidth (n + 3)) = fun z => depthWord f (x z) := funext fun z => by
    apply BitVec.eq_of_toNat_eq
    have hlt := transientDepth_lt_two_pow f (x z)
    have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    have hpow3 : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
    rw [BitVec.toNat_setWidth, toNat_depthWord,
      show (raw z).toNat = transientDepth f (x z) by grind, Nat.mod_eq_of_lt (by omega)]
  exact hc.trans (Synthesis.of_subset (he ▸ hresize))

/-- Evaluate a cycle-label circuit on an available state and unpack its three fields. -/
theorem synthesis_label_parts (f : BitString n → BitString n)
    (label : Circuit signature n (labelWidth n))
    (hl : ∀ x, label.eval interpretation x = canonicalLabel f x)
    (s : Set (BooleanFunction (n + n))) (x : BitString (n + n) → BitString n)
    (hx : wires x ⊆ s) :
    Synthesis interpretation s
      (wires (fun z => canonicalCycle f (x z)) ∪
        wordWires (fun z => lengthWord f (x z)) ∪
        wordWires (fun z => phaseWord f (x z)))
      label.size := by
  have hc := Synthesis.circuit (I := interpretation) (s := s) label
    (fun i z => x z i) (fun bit => hx ⟨bit, rfl⟩)
  let src := s ∪ Set.range (fun j z => label.eval interpretation (x z) j)
  have hrep : wires (fun z => canonicalCycle f (x z)) ⊆ src := by
    rintro _ ⟨bit, rfl⟩
    refine Or.inr ⟨Fin.castAdd ((n + 3) + (n + 3)) bit, funext fun z => ?_⟩
    have h := congrFun (labelRepresentative_labelBits (canonicalCycle f (x z))
      (BitVec.ofNat (n + 3) (cycleLength f (x z))) (BitVec.ofNat (n + 3) (phase f (x z)))) bit
    simpa only [labelRepresentative, canonicalLabel, hl (x z)] using h
  have hlen : wordWires (fun z => lengthWord f (x z)) ⊆ src := by
    rintro _ ⟨bit, rfl⟩
    refine Or.inr ⟨Fin.natAdd n (Fin.castAdd (n + 3) bit), funext fun z => ?_⟩
    have h := congrArg (·.getLsbD bit.val) (labelLength_labelBits (canonicalCycle f (x z))
      (BitVec.ofNat (n + 3) (cycleLength f (x z))) (BitVec.ofNat (n + 3) (phase f (x z))))
    simpa only [labelLength, canonicalLabel, lengthWord, hl (x z),
      BitString.getLsbD_equivBitVec] using h
  have hphase : wordWires (fun z => phaseWord f (x z)) ⊆ src := by
    rintro _ ⟨bit, rfl⟩
    refine Or.inr ⟨Fin.natAdd n (Fin.natAdd (n + 3) bit), funext fun z => ?_⟩
    have h := congrArg (·.getLsbD bit.val) (labelPhase_labelBits (canonicalCycle f (x z))
      (BitVec.ofNat (n + 3) (cycleLength f (x z))) (BitVec.ofNat (n + 3) (phase f (x z))))
    simpa only [labelPhase, canonicalLabel, phaseWord, hl (x z),
      BitString.getLsbD_equivBitVec] using h
  exact hc.trans (Synthesis.of_subset (Set.union_subset (Set.union_subset hrep hlen) hphase))

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Circuit synthesis for reachability and first hitting times -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

attribute [local instance] lexOrder

variable {n : ℕ}

/-- Combine depth, cycle-label, and a supplied transient-reachability flag into the exact
reachability bit and first hitting time. -/
theorem synthesis_navigation_given_flag (f : BitString n → BitString n)
    (depth : Circuit signature n (n + 2))
    (hd : ∀ x, BitString.equivBitVec (depth.eval interpretation x) =
      BitVec.ofNat (n + 2) (transientDepth f x))
    (label : Circuit signature n (labelWidth n))
    (hl : ∀ x, label.eval interpretation x = canonicalLabel f x)
    (transientReach : Circuit signature (n + n) 1)
    (htr : ∀ z, 0 < transientDepth f (inputRight z) →
      (transientReach.eval interpretation z 0 = true ↔
        ∃ t, f^[t] (inputLeft z) = inputRight z)) :
    Synthesis interpretation (inputs (n + n))
      (Set.range fun i z => navigationBits f (inputLeft z) (inputRight z) i)
      (2 + 2 * depth.size + 2 * label.size + transientReach.size +
        50 * (n + 4) ^ 2 + (49 * n + 138)) := by
  -- The builder retains each stage's wires for the rest of the construction.
  let b := Synthesis.Builder.start interpretation (inputs (n + n))
  let b := b.add ((Synthesis.const false).union (Synthesis.const true))
  synthesis_step b using synthesis_depthWord f depth hd b.wires inputLeft
  synthesis_step b using synthesis_depthWord f depth hd b.wires inputRight
  synthesis_step b using synthesis_label_parts f label hl b.wires inputLeft
  synthesis_step b using synthesis_label_parts f label hl b.wires inputRight
  let diff := fun z => navigationGap f (inputLeft z) (inputRight z)
  synthesis_step b using Synthesis.word_sub
    (fun z => depthWord f (inputLeft z)) (fun z => depthWord f (inputRight z))
  synthesis_step b using Synthesis.word_eq_const (v := 0)
    (fun z => depthWord f (inputRight z))
  synthesis_step b using synthesis_bits_eq b.wires
    (fun z => canonicalCycle f (inputLeft z)) (fun z => canonicalCycle f (inputRight z))
  synthesis_step b using Synthesis.circuit transientReach (fun i z => z i)
  let sumx := fun z => phaseWord f (inputLeft z) + depthWord f (inputLeft z)
  synthesis_step b using Synthesis.word_add
    (fun z => phaseWord f (inputLeft z)) (fun z => depthWord f (inputLeft z))
  let cycDist := fun z => navigationDistance f (inputLeft z) (inputRight z)
  synthesis_step b using synthesis_subMod b.wires (fun z => phaseWord f (inputRight z)) sumx
    (fun z => lengthWord f (inputLeft z))
  let cycTime := fun z => depthWord f (inputLeft z) + cycDist z
  synthesis_step b using Synthesis.word_add (fun z => depthWord f (inputLeft z)) cycDist
  have hflagMux : Synthesis interpretation b.wires
      {fun z => if decide (depthWord f (inputRight z) = 0)
        then decide (canonicalCycle f (inputLeft z) = canonicalCycle f (inputRight z))
        else transientReach.eval interpretation z 0} 4 :=
    Synthesis.mux (by synthesis_available) (by synthesis_available) (by synthesis_available)
  have htimeMux := Synthesis.word_mux (s := b.wires) cycTime diff
    (fun z => decide (depthWord f (inputRight z) = 0))
    (by synthesis_available) (by synthesis_available) (by synthesis_available)
  have hflagEq : (fun z => if decide (depthWord f (inputRight z) = 0)
      then decide (canonicalCycle f (inputLeft z) = canonicalCycle f (inputRight z))
      else transientReach.eval interpretation z 0) =
      fun z => navigationFlag f (inputLeft z) (inputRight z) := by
    funext z
    rw [navigationFlag_eq_reaches]
    simp only [decide_eq_true_eq, depthWord_eq_zero_iff]
    by_cases hz : transientDepth f (inputRight z) = 0
    · simp only [hz, ite_true, reaches]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [hz, ite_false]
      exact Bool.eq_iff_iff.mpr (by rw [htr z (Nat.pos_of_ne_zero hz), ← reaches_iff])
  have htimeEq : (fun z => if decide (depthWord f (inputRight z) = 0) then cycTime z else diff z) =
      fun z => navigationTime f (inputLeft z) (inputRight z) :=
    funext fun z => by simp only [navigationTime, cycTime, cycDist, diff, decide_eq_true_eq]
  rw [hflagEq] at hflagMux
  rw [htimeEq] at htimeMux
  let b := b.add (hflagMux.union htimeMux)
  apply b.finish
  · rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simpa only [navigationBits, Fin.append_left, Fin.isValue, Fin.elim0, Fin.cons_zero] using
        (show (fun z => navigationFlag f (inputLeft z) (inputRight z)) ∈ b.wires from
          by synthesis_available)
    · have h := show (fun z => (navigationTime f (inputLeft z) (inputRight z)).getLsbD
          (⟨j.val, by omega⟩ : Fin (n + 3)).val) ∈ b.wires from by synthesis_available
      simpa only [navigationBits, Fin.append_right] using h
  · dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start]
    rw [show n + 3 + 1 = n + 4 from rfl]
    omega

/-- Combine depth, cycle-label, and binary-powering circuits into the navigation word. -/
theorem synthesis_navigation (f : BitString n → BitString n) (K : ℕ)
    (hpowers : ∀ j < n + 1, ∃ pow : Circuit signature n n,
      pow.Computes interpretation f^[2 ^ j] ∧ pow.size ≤ K)
    (depth : Circuit signature n (n + 2))
    (hd : ∀ x, BitString.equivBitVec (depth.eval interpretation x) =
      BitVec.ofNat (n + 2) (transientDepth f x))
    (label : Circuit signature n (labelWidth n))
    (hl : ∀ x, label.eval interpretation x = canonicalLabel f x) :
    Synthesis interpretation (inputs (n + n))
      (Set.range fun i z => navigationBits f (inputLeft z) (inputRight z) i)
      (4 + 4 * depth.size + 2 * label.size + (n + 1) * (K + 4 * n) +
        50 * (n + 4) ^ 2 + (73 * n + 198)) := by
  let b := Synthesis.Builder.start interpretation (inputs (n + n))
  let b := b.add ((Synthesis.const false).union (Synthesis.const true))
  synthesis_step b using synthesis_depthWord f depth hd b.wires inputLeft
  synthesis_step b using synthesis_depthWord f depth hd b.wires inputRight
  let diff := fun z => navigationGap f (inputLeft z) (inputRight z)
  synthesis_step b using Synthesis.word_sub
      (fun z => depthWord f (inputLeft z)) (fun z => depthWord f (inputRight z))
  synthesis_step b using Synthesis.word_ult
      (fun z => depthWord f (inputLeft z)) (fun z => depthWord f (inputRight z))
  have hleSynth : Synthesis interpretation b.wires
      {fun z => !(depthWord f (inputLeft z)).ult (depthWord f (inputRight z))} 1 :=
    (Synthesis.of_mem (by synthesis_available)).not
  let b := b.add hleSynth
  let diffBits : BitString (n + n) → BitString (n + 1) :=
    fun z i => (diff z).getLsbD i.val
  have hdiffBits : wires diffBits ⊆ wordWires diff := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  synthesis_step b using
    synthesis_binary_powering (m := n + 1) f K hpowers b.wires inputLeft diffBits
  synthesis_step b using synthesis_bits_eq b.wires
      (fun z => f^[(BitString.equivBitVec (diffBits z)).toNat] (inputLeft z)) inputRight
  let transientFlag := fun z => (!(depthWord f (inputLeft z)).ult (depthWord f (inputRight z))) &&
    decide (f^[(BitString.equivBitVec (diffBits z)).toNat] (inputLeft z) = inputRight z)
  have htrFlag : Synthesis interpretation b.wires {transientFlag} 1 :=
    (Synthesis.of_mem (by synthesis_available)).and (Synthesis.of_mem (by synthesis_available))
  let b := b.add htrFlag
  have htrAll := b.finish (t := {transientFlag}) (by synthesis_available) le_rfl
  obtain ⟨transientReach, htrEval, htrSize⟩ := htrAll.exists_circuit
  have htrSpec (z : BitString (n + n)) (hy : 0 < transientDepth f (inputRight z)) :
      transientReach.eval interpretation z 0 = true ↔
        ∃ t, f^[t] (inputLeft z) = inputRight z := by
    rw [htrEval z]
    change ((!(depthWord f (inputLeft z)).ult (depthWord f (inputRight z))) &&
      decide (f^[(BitString.equivBitVec (diffBits z)).toNat] (inputLeft z) =
        inputRight z)) = true ↔ _
    rw [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, not_lt,
      toNat_depthWord, toNat_depthWord, decide_eq_true_eq]
    have hnotper : inputRight z ∉ Function.periodicPts f :=
      fun h => ne_of_gt hy ((transientDepth_eq_zero_iff f (inputRight z)).mpr h)
    rw [exists_iterate_eq_iff_of_not_mem_periodicPts f (inputLeft z) (inputRight z) hnotper]
    have hdiffToNat (hle : transientDepth f (inputRight z) ≤ transientDepth f (inputLeft z)) :
        (BitString.equivBitVec (diffBits z)).toNat =
          transientDepth f (inputLeft z) - transientDepth f (inputRight z) := by
      have hw : BitString.equivBitVec (diffBits z) = (diff z).setWidth (n + 1) := by
        refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
        rw [BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
        simp [diffBits, hi]
      have hlt :
          transientDepth f (inputLeft z) - transientDepth f (inputRight z) < 2 ^ (n + 1) := by
        have := transientDepth_lt_two_pow f (inputLeft z)
        have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        lia
      rw [hw, BitVec.toNat_setWidth, toNat_navigationGap f _ _ hle, Nat.mod_eq_of_lt hlt]
    exact and_congr_right fun hle => by rw [hdiffToNat hle]
  have hmain := synthesis_navigation_given_flag f depth hd label hl transientReach htrSpec
  refine hmain.mono Set.Subset.rfl Set.Subset.rfl ?_
  dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start] at htrSize
  omega

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Bit-vector records and fixed dictionaries for compressed forests -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n : ℕ}

/-- Two `(n + 1)`-bit words holding the lower and upper subtree ranks of a state. -/
def forestLabelWord (low high : BitString n → Fin (Nat.card (BitString n)))
    (x : BitString n) : BitString (n + 1 + (n + 1)) :=
  Fin.append
    (fun i : Fin (n + 1) => (BitVec.ofNat (n + 1) (low x).val).getLsbD i.val)
    (fun i : Fin (n + 1) => (BitVec.ofNat (n + 1) (high x).val).getLsbD i.val)

/-- Unpack the lower subtree rank word from a forest label record. -/
def forestLowWord (r : BitString (n + 1 + (n + 1))) : BitVec (n + 1) :=
  BitString.equivBitVec fun i : Fin (n + 1) => r (Fin.castAdd (n + 1) i)

/-- Unpack the upper subtree rank word from a forest label record. -/
def forestHighWord (r : BitString (n + 1 + (n + 1))) : BitVec (n + 1) :=
  BitString.equivBitVec fun i : Fin (n + 1) => r (Fin.natAdd (n + 1) i)

/-- Unpacking the lower word from `forestLabelWord low high x` yields `low x` as an `(n + 1)`-bit
vector. -/
@[simp] theorem forestLowWord_bits (low high : BitString n → Fin (Nat.card (BitString n)))
    (x : BitString n) :
    forestLowWord (forestLabelWord low high x) = BitVec.ofNat (n + 1) (low x).val := by
  simp [forestLowWord, forestLabelWord, BitString.equivBitVec_getLsbD]

/-- Unpacking the upper word from `forestLabelWord low high x` yields `high x` as an `(n + 1)`-bit
vector. -/
@[simp] theorem forestHighWord_bits (low high : BitString n → Fin (Nat.card (BitString n)))
    (x : BitString n) :
    forestHighWord (forestLabelWord low high x) = BitVec.ofNat (n + 1) (high x).val := by
  simp only [forestHighWord, forestLabelWord, Fin.append_right, BitString.equivBitVec_getLsbD]

private theorem ofNat_card_toNat (v : Fin (Nat.card (BitString n))) :
    (BitVec.ofNat (n + 1) v.val).toNat = v.val := by
  have hlt : v.val < 2 ^ n := by simpa [Nat.card_eq_fintype_card] using v.isLt
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Word-level interval containment on unpacked `(n + 1)`-bit words matches rank containment. -/
theorem forest_label_interval (low high : BitString n → Fin (Nat.card (BitString n)))
    (a h : BitString n) :
    ((!(forestLowWord (forestLabelWord low high h)).ult
        (forestLowWord (forestLabelWord low high a))) &&
      (!(forestHighWord (forestLabelWord low high a)).ult
        (forestLowWord (forestLabelWord low high h)))) = true ↔
      (low a ≤ low h ∧ low h ≤ high a) := by
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', BitVec.ult, BitVec.ult,
    decide_eq_false_iff_not, decide_eq_false_iff_not, not_lt, not_lt,
    forestLowWord_bits, forestLowWord_bits, forestHighWord_bits,
    ofNat_card_toNat, ofNat_card_toNat, ofNat_card_toNat]
  rfl

/-- An anchor record packs a marked state, its two interval words, and its `(n + 3)`-bit depth. -/
noncomputable def forestAnchorWord (f : BitString n → BitString n)
    (low high : BitString n → Fin (Nat.card (BitString n))) (x : BitString n) :
    BitString (n + (n + 1 + (n + 1)) + (n + 3)) :=
  Fin.append (Fin.append x (forestLabelWord low high x))
    (fun i : Fin (n + 3) => (depthWord f x).getLsbD i.val)

/-- Unpack the marked state from an anchor record. -/
def forestAnchorState (r : BitString (n + (n + 1 + (n + 1)) + (n + 3))) : BitString n :=
  fun i => r (Fin.castAdd (n + 3) (Fin.castAdd (n + 1 + (n + 1)) i))

/-- Unpack the interval label pair from an anchor record. -/
def forestAnchorLabels (r : BitString (n + (n + 1 + (n + 1)) + (n + 3))) :
    BitString (n + 1 + (n + 1)) :=
  fun i => r (Fin.castAdd (n + 3) (Fin.natAdd n i))

/-- Unpack the `(n + 3)`-bit transient depth word from an anchor record. -/
def forestAnchorDepth (r : BitString (n + (n + 1 + (n + 1)) + (n + 3))) : BitVec (n + 3) :=
  BitString.equivBitVec fun i : Fin (n + 3) => r (Fin.natAdd (n + (n + 1 + (n + 1))) i)

/-- Unpacking the state field of `forestAnchorWord f low high x` recovers `x`. -/
@[simp] theorem forestAnchorState_bits (f : BitString n → BitString n)
    (low high : BitString n → Fin (Nat.card (BitString n))) (x : BitString n) :
    forestAnchorState (forestAnchorWord f low high x) = x := by
  funext i
  simp [forestAnchorState, forestAnchorWord]

/-- Unpacking the interval-label field of `forestAnchorWord f low high x` recovers
`forestLabelWord low high x`. -/
@[simp] theorem forestAnchorLabels_bits (f : BitString n → BitString n)
    (low high : BitString n → Fin (Nat.card (BitString n))) (x : BitString n) :
    forestAnchorLabels (forestAnchorWord f low high x) = forestLabelWord low high x := by
  funext i
  simp [forestAnchorLabels, forestAnchorWord]

/-- Unpacking the depth field of `forestAnchorWord f low high x` recovers `depthWord f x`. -/
@[simp] theorem forestAnchorDepth_bits (f : BitString n → BitString n)
    (low high : BitString n → Fin (Nat.card (BitString n))) (x : BitString n) :
    forestAnchorDepth (forestAnchorWord f low high x) = depthWord f x := by
  simp only [forestAnchorDepth, forestAnchorWord, Fin.append_right, BitString.equivBitVec_getLsbD]

/-- Gate bound for a shared fixed-dictionary lookup with `M` keys and `Q` queries of `v`-bit
records. -/
def dictionaryCost (n v M Q : ℕ) : ℕ :=
  256 * (M + Q + 1) * (Nat.clog 2 (M + Q + 1) + n + (1 + v) + 3) ^ 3

/-- Shared lookup for a fixed injective dictionary, returning hit flags and `v`-bit records. -/
theorem synthesis_fixed_dictionary {a v M Q : ℕ} (s : Set (BooleanFunction a))
    (keys : Fin M → BitString n) (hkeys : Function.Injective keys)
    (values : Fin M → BitString v)
    (queries : BitString a → Fin Q → BitString n)
    (hq : ∀ j : Fin Q, wires (fun z => queries z j) ⊆ s) :
    ∃ (flags : BitString a → Fin Q → Bool) (records : BitString a → Fin Q → BitString v),
      (∀ z j, (flags z j = true ↔ ∃ i, keys i = queries z j) ∧
        ∀ i, keys i = queries z j → records z j = values i) ∧
      Synthesis interpretation s
        (Set.range (fun j z => flags z j) ∪ ⋃ j, wires (fun z => records z j))
        (dictionaryCost n v M Q) := by
  let stored : Fin M → BitString (v + 1) := fun i => Fin.cons true (values i)
  let flags : BitString a → Fin Q → Bool := fun z j => lookupOr keys stored (queries z j) 0
  let records : BitString a → Fin Q → BitString v :=
    fun z j bit => lookupOr keys stored (queries z j) bit.succ
  have hd := synthesis_lookupOr s keys stored queries fun j bit => hq j ⟨bit, rfl⟩
  refine ⟨flags, records, fun z j => ⟨?_, fun i hi => ?_⟩, hd.mono Set.Subset.rfl ?_ ?_⟩
  · simp [flags, lookupOr, stored]
  · funext bit
    simpa [records, stored] using congrFun (lookupOr_of_eq stored hkeys hi) bit.succ
  · rintro _ (⟨j, rfl⟩ | h)
    · exact Set.mem_iUnion.mpr ⟨j, 0, rfl⟩
    · obtain ⟨j, bit, rfl⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨j, bit.succ, rfl⟩
  · unfold dictionaryCost
    have hclog : Nat.clog 2 (Q + M) ≤ Nat.clog 2 (M + Q + 1) :=
      Nat.clog_mono_right _ (by omega)
    set c := Nat.clog 2 (Q + M)
    set c' := Nat.clog 2 (M + Q + 1)
    calc 48 * (Q + M + 1) * (c + 1) ^ 2 * (n + (v + 1) + 1)
        ≤ 256 * (M + Q + 1) * (c' + n + (1 + v) + 3) ^ 2 * (c' + n + (1 + v) + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
      _ = 256 * (M + Q + 1) * (c' + n + (1 + v) + 3) ^ 3 := by ring

/-- Combined checkpoint-mark and compressed-edge tables for a functional graph on `BitString n`. -/
structure ForestCircuitTables (f : BitString n → BitString n) (L : ℕ) where
  /-- Underlying checkpoint set. -/
  H : Finset (BitString n)
  /-- Every `L`-step prefix either repeats or hits `H` within `2 * L` steps. -/
  cover : ∀ x, Repeats f x L ∨ ∃ t < 2 * L, f^[t] x ∈ H
  /-- Lower subtree rank label. -/
  low : BitString n → Fin (Nat.card (BitString n))
  /-- Upper subtree rank label. -/
  high : BitString n → Fin (Nat.card (BitString n))
  /-- Subtree interval containment characterizes ancestry before cycle entry. -/
  interval : ∀ x y, (low y ≤ low x ∧ low x ≤ high y) ↔
    ∃ t ≤ transientDepth f x, f^[t] x = y
  /-- Number of refined forest marks. -/
  markCount : ℕ
  /-- Enumeration of the refined forest marks. -/
  marks : Fin markCount → BitString n
  /-- Refined marks are pairwise distinct. -/
  marks_injective : Function.Injective marks
  /-- `marks` enumerates `forestMarks f H` exactly. -/
  marks_mem : ∀ x, x ∈ forestMarks f H ↔ ∃ i, marks i = x
  /-- At most `2 * (2 ^ n / L)` refined marks exist. -/
  markCount_le : markCount ≤ 2 * (2 ^ n / L)
  /-- Compressed-edge table for non-root marks. -/
  edgeTable : ForestEdgeTable f H L
  /-- At most `2 * (2 ^ n / L)` compressed edges exist. -/
  edgeCount_le : edgeTable.count ≤ 2 * (2 ^ n / L)

/-- Existence of `ForestCircuitTables f L` for any `0 < L`. -/
theorem exists_forest_circuit_tables (f : BitString n → BitString n) (L : ℕ) (hL : 0 < L) :
    Nonempty (ForestCircuitTables f L) := by
  classical
  obtain ⟨H, hHcard, hcover⟩ := exists_checkpoints_finite f hL
  have hHcard' : H.card ≤ 2 ^ n / L := by simpa using hHcard
  obtain ⟨low, high, hinterval⟩ := exists_forest_intervals f
  obtain ⟨edgeTable⟩ := exists_forest_edge_table f H L hL hcover
  let M := forestMarks f H
  let marks : Fin M.card → BitString n := fun j => (M.equivFin.symm j).val
  have hmarks_inj : Function.Injective marks :=
    fun _ _ hij => M.equivFin.symm.injective (Subtype.ext hij)
  have hmarks_mem (x : BitString n) : x ∈ forestMarks f H ↔ ∃ i, marks i = x :=
    ⟨fun hx => ⟨M.equivFin ⟨x, hx⟩, by simp [marks]⟩,
      fun ⟨i, hi⟩ => hi ▸ (M.equivFin.symm i).property⟩
  have hMcard : M.card ≤ 2 * (2 ^ n / L) :=
    (forestMarks_card f H).trans (Nat.mul_le_mul_left 2 hHcard')
  exact ⟨⟨H, hcover, low, high, hinterval, M.card, marks, hmarks_inj, hmarks_mem, hMcard,
    edgeTable, edgeTable.card_le.trans hMcard⟩⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Prefix-hit, mark-selection, anchor-selection, and interval queries -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n : ℕ}

/-- Test whether a target state appears anywhere along an available orbit prefix. -/
theorem synthesis_prefix_hit {a Q : ℕ} (s : Set (BooleanFunction a))
    (trace : BitString a → Fin Q → BitString n)
    (target : BitString a → BitString n)
    (htrace : ∀ j : Fin Q, wires (fun z => trace z j) ⊆ s)
    (htarget : wires target ⊆ s) :
    Synthesis interpretation s
      {fun z => decide (∃ j : Fin Q, trace z j = target z)}
      (Q * (6 * n + 2) + 1) := by
  obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := s) (c := 6 * n + 1) Finset.univ
    (fun j : Fin Q => fun z => decide (trace z j = target z)) (Finset.card_fin Q).le
    (fun j _ => synthesis_bits_eq s (fun z => trace z j) target (htrace j) htarget)
  exact Synthesis.congr_iff hsyn fun z => by simp [hg]

/-- Select one marked vertex from a prefix and report whether any mark was seen. -/
theorem synthesis_selected_mark {a Q : ℕ} (f : BitString n → BitString n)
    (L : ℕ) (tables : ForestCircuitTables f L)
    (s : Set (BooleanFunction a)) (hz : (fun _ => false) ∈ s)
    (trace : BitString a → Fin Q → BitString n)
    (flags : BitString a → Fin Q → Bool)
    (records : BitString a → Fin Q → BitString (n + 1 + (n + 1)))
    (hflags : ∀ j, (fun z => flags z j) ∈ s)
    (hrec : ∀ j, wires (fun z => records z j) ⊆ s)
    (hdict : ∀ z j, (flags z j = true ↔ ∃ i, tables.marks i = trace z j) ∧
      ∀ i, tables.marks i = trace z j →
        records z j = forestLabelWord tables.low tables.high (tables.marks i)) :
    ∃ (found : BooleanFunction a)
      (chosen : BitString a → BitString (n + 1 + (n + 1))),
      (∀ z, (found z = true → ∃ j : Fin Q, trace z j ∈ forestMarks f tables.H ∧
          chosen z = forestLabelWord tables.low tables.high (trace z j)) ∧
        ((∃ j : Fin Q, trace z j ∈ forestMarks f tables.H) → found z = true)) ∧
      Synthesis interpretation s ({found} ∪ wires chosen) (Q * (8 * n + 9) + 1) := by
  let chosen : BitString a → BitString (n + 1 + (n + 1)) :=
    fun z => chooseRecord (flags z) (records z) (fun _ => false) Q
  have hchoose := synthesis_chooseRecord s flags records (fun _ _ => false)
    hflags (fun j bit => hrec j ⟨bit, rfl⟩) (fun _ => hz)
  obtain ⟨found, hfound_iff, hfound⟩ := Synthesis.exists_exists_mem (s := s) Finset.univ
    (fun j : Fin Q => fun z => flags z j) (Finset.card_fin Q).le
    (fun j _ => Synthesis.of_mem (hflags j))
  refine ⟨found, chosen, fun z => ⟨?_, ?_⟩, (hfound.union hchoose).mono Set.Subset.rfl
    Set.Subset.rfl (by lia)⟩
  · intro hf
    obtain ⟨j₀, -, hj₀⟩ := (hfound_iff z).1 hf
    obtain ⟨j, _, hj, hch⟩ :=
      chooseRecord_spec (flags z) (records z) (fun _ => false) Q ⟨j₀, j₀.isLt, hj₀⟩
    obtain ⟨i, hi⟩ := (hdict z j).1.mp hj
    exact ⟨j, (tables.marks_mem _).mpr ⟨i, hi⟩,
      hch.trans (((hdict z j).2 i hi).trans (congrArg _ hi))⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := (tables.marks_mem _).mp hj
    exact (hfound_iff z).2 ⟨j, Finset.mem_univ _, (hdict z j).1.mpr ⟨i, hi⟩⟩

/-- Filter edge-key hits by depth, add direct target-mark hits, and select one anchor record. -/
theorem synthesis_selected_anchor {Q : ℕ} (f : BitString n → BitString n)
    (L : ℕ) (tables : ForestCircuitTables f L)
    (hQ : ∀ j : Fin Q, j.val ≤ 2 * L)
    (hQcomplete : ∀ k ≤ 2 * L, ∃ j : Fin Q, j.val = k)
    (s : Set (BooleanFunction (n + n)))
    (hy : wires (inputRight (n := n)) ⊆ s)
    (hdy : ∀ bit : Fin (n + 3), (fun z => (depthWord f (inputRight z)).getLsbD bit.val) ∈ s)
    (yMarkFlag : BooleanFunction (n + n))
    (yMarkRecord : BitString (n + n) → BitString (n + 1 + (n + 1)))
    (hyFlag : yMarkFlag ∈ s)
    (hyRec : wires yMarkRecord ⊆ s)
    (hyDict : ∀ z, (yMarkFlag z = true ↔ ∃ i, tables.marks i = inputRight z) ∧
      ∀ i, tables.marks i = inputRight z →
        yMarkRecord z = forestLabelWord tables.low tables.high (tables.marks i))
    (edgeFlags : BitString (n + n) → Fin Q → Bool)
    (edgeRecords : BitString (n + n) → Fin Q → BitString (n + (n + 1 + (n + 1)) + (n + 3)))
    (heFlags : ∀ j, (fun z => edgeFlags z j) ∈ s)
    (heRec : ∀ j, wires (fun z => edgeRecords z j) ⊆ s)
    (heDict : ∀ z j,
      (edgeFlags z j = true ↔
        ∃ i, tables.edgeTable.key i = f^[j.val] (inputRight z)) ∧
      ∀ i, tables.edgeTable.key i = f^[j.val] (inputRight z) →
        edgeRecords z j = forestAnchorWord f tables.low tables.high (tables.edgeTable.start i)) :
    ∃ (foundA : BooleanFunction (n + n))
      (anchorState : BitString (n + n) → BitString n)
      (anchorLabels : BitString (n + n) → BitString (n + 1 + (n + 1))),
      (∀ z, (foundA z = true →
          ForestAnchor f tables.H L (inputRight z) (anchorState z) ∧
            anchorLabels z = forestLabelWord tables.low tables.high (anchorState z)) ∧
        ((∃ b, ForestAnchor f tables.H L (inputRight z) b) → foundA z = true)) ∧
      Synthesis interpretation s
        ({foundA} ∪ wires anchorState ∪ wires anchorLabels)
        (Q * (21 * n + 28) + 2) := by
  let elig : BitString (n + n) → Fin Q → Bool := fun z j =>
    edgeFlags z j &&
      !(forestAnchorDepth (edgeRecords z j)).ult (depthWord f (inputRight z))
  have helig_row (j : Fin Q) :
      Synthesis interpretation s {fun z => elig z j} (5 * (n + 3) + 4) := by
    have hda (bit : Fin (n + 3)) :
        (fun z => (forestAnchorDepth (edgeRecords z j)).getLsbD bit.val) ∈ s := by
      simpa only [forestAnchorDepth, BitString.getLsbD_equivBitVec] using
        heRec j ⟨Fin.natAdd (n + (n + 1 + (n + 1))) bit, rfl⟩
    have hult := Synthesis.word_ult (s := s)
      (fun z => forestAnchorDepth (edgeRecords z j))
      (fun z => depthWord f (inputRight z)) hda hdy
    simpa only [elig, Nat.zero_add] using (Synthesis.of_mem (heFlags j)).and hult.not
  have helig := Synthesis.family (I := interpretation) (s := s)
    (fun j z => elig z j) (fun _ => 5 * (n + 3) + 4) helig_row
  let s1 := s ∪ Set.range (fun j z => elig z j)
  let baseRec : BitString (n + n) → BitString (n + (n + 1 + (n + 1))) :=
    fun z => Fin.append (inputRight z) (yMarkRecord z)
  let candRec : BitString (n + n) → Fin Q → BitString (n + (n + 1 + (n + 1))) :=
    fun z j i => edgeRecords z j (Fin.castAdd (n + 3) i)
  have hcand (j : Fin Q) (bit : Fin (n + (n + 1 + (n + 1)))) :
      (fun z => candRec z j bit) ∈ s1 :=
    Or.inl (heRec j ⟨Fin.castAdd (n + 3) bit, rfl⟩)
  have hbase (bit : Fin (n + (n + 1 + (n + 1)))) : (fun z => baseRec z bit) ∈ s1 :=
    Fin.addCases (fun i => Or.inl (by simpa only [baseRec, Fin.append_left] using hy ⟨i, rfl⟩))
      (fun i => Or.inl (by simpa only [baseRec, Fin.append_right] using hyRec ⟨i, rfl⟩)) bit
  let chosenPair : BitString (n + n) → BitString (n + (n + 1 + (n + 1))) :=
    fun z => chooseRecord (elig z) (candRec z) (baseRec z) Q
  have hchoose := synthesis_chooseRecord s1 elig candRec baseRec
    (fun j => Or.inr ⟨j, rfl⟩) hcand hbase
  obtain ⟨anyElig, hany_iff, hany⟩ := Synthesis.exists_exists_mem (s := s1) Finset.univ
    (fun j : Fin Q => fun z => elig z j) (Finset.card_fin Q).le
    (fun j _ => Synthesis.of_mem (Or.inr ⟨j, rfl⟩))
  let foundA : BooleanFunction (n + n) := fun z => yMarkFlag z || anyElig z
  have hfoundA : Synthesis interpretation s1 {foundA} (Q + 2) :=
    ((Synthesis.of_mem (Or.inl hyFlag)).or hany).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  let anchorState : BitString (n + n) → BitString n :=
    fun z i => chosenPair z (Fin.castAdd (n + 1 + (n + 1)) i)
  let anchorLabels : BitString (n + n) → BitString (n + 1 + (n + 1)) :=
    fun z i => chosenPair z (Fin.natAdd n i)
  have htotal := helig.trans (hfoundA.union hchoose)
  refine ⟨foundA, anchorState, anchorLabels, fun z => ⟨?_, ?_⟩,
    htotal.mono Set.Subset.rfl ?_ ?_⟩
  · intro hf
    rw [tables.edgeTable.anchor_iff]
    rcases Classical.em (∃ j : Fin Q, elig z j = true) with ⟨j₀, hj₀⟩ | hex
    · obtain ⟨j, _, hj, hch⟩ := chooseRecord_spec (elig z) (candRec z) (baseRec z) Q
        ⟨j₀, j₀.isLt, hj₀⟩
      have hje : edgeFlags z j = true ∧
          (!(forestAnchorDepth (edgeRecords z j)).ult (depthWord f (inputRight z))) = true := by
        simpa [elig] using hj
      obtain ⟨i, hi⟩ := (heDict z j).1.mp hje.1
      have hrec := (heDict z j).2 i hi
      have hstate : anchorState z = tables.edgeTable.start i := funext fun b => by
        simpa [anchorState, candRec, hrec, forestAnchorWord] using
          congrFun hch (Fin.castAdd (n + 1 + (n + 1)) b)
      have hlabels : anchorLabels z =
          forestLabelWord tables.low tables.high (tables.edgeTable.start i) := funext fun b => by
        simpa [anchorLabels, candRec, hrec, forestAnchorWord] using congrFun hch (Fin.natAdd n b)
      have hdepth : transientDepth f (inputRight z) ≤
          transientDepth f (tables.edgeTable.start i) := by
        simpa only [hrec, forestAnchorDepth_bits, Bool.not_eq_true', BitVec.ult,
          decide_eq_false_iff_not, not_lt, toNat_depthWord] using hje.2
      exact ⟨Or.inr ⟨i, j.val, hstate.symm, hQ j, hstate ▸ hdepth, hi.symm⟩,
        hlabels.trans (by rw [hstate])⟩
    · have hnone : ∀ j : Fin Q, elig z j = false :=
        fun j => Bool.eq_false_iff.mpr fun hj => hex ⟨j, hj⟩
      have hch := chooseRecord_of_forall_eq_false (elig z) (candRec z) (baseRec z) hnone Q
      have hanyF : anyElig z = false :=
        Bool.eq_false_iff.mpr fun h => hex (((hany_iff z).1 h).imp fun _ => And.right)
      obtain ⟨i, hi⟩ := (hyDict z).1.mp (by simpa [foundA, hanyF] using hf)
      have hstate : anchorState z = inputRight z := funext fun b => by
        simpa [anchorState, chosenPair, baseRec] using
          congrFun hch (Fin.castAdd (n + 1 + (n + 1)) b)
      have hlabels : anchorLabels z =
          forestLabelWord tables.low tables.high (inputRight z) := funext fun b => by
        simpa [anchorLabels, chosenPair, baseRec, (hyDict z).2 i hi, hi] using
          congrFun hch (Fin.natAdd n b)
      exact ⟨Or.inl ⟨(tables.marks_mem _).mpr ⟨i, hi⟩, hstate⟩, hlabels.trans (by rw [hstate])⟩
  · rintro ⟨b, hb⟩
    rw [tables.edgeTable.anchor_iff] at hb
    rcases hb with ⟨hymem, rfl⟩ | ⟨i, k, rfl, hk, hdepth, hkey⟩
    · obtain ⟨i, hi⟩ := (tables.marks_mem _).mp hymem
      simp [foundA, (hyDict z).1.mpr ⟨i, hi⟩]
    · obtain ⟨j, rfl⟩ := hQcomplete k hk
      have hdTrue :
          (!(forestAnchorDepth (edgeRecords z j)).ult (depthWord f (inputRight z))) = true := by
        simpa only [(heDict z j).2 i hkey.symm, forestAnchorDepth_bits, Bool.not_eq_true',
          BitVec.ult, decide_eq_false_iff_not, not_lt, toNat_depthWord] using hdepth
      have hjTrue : elig z j = true := by simp [elig, (heDict z j).1.mpr ⟨i, hkey.symm⟩, hdTrue]
      simp [foundA, (hany_iff z).2 ⟨j, Finset.mem_univ _, hjTrue⟩]
  · rintro _ ((rfl | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨Fin.castAdd _ b, rfl⟩, Or.inr ⟨Fin.natAdd n b, rfl⟩]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith

/-- Compare the two unpacked interval words of the selected mark and anchor records. -/
theorem synthesis_interval_containment {a : ℕ} (s : Set (BooleanFunction a))
    (markLabels anchorLabels : BitString a → BitString (n + 1 + (n + 1)))
    (hmark : wires markLabels ⊆ s) (hanchor : wires anchorLabels ⊆ s) :
    Synthesis interpretation s
      {fun z =>
        (!(forestLowWord (markLabels z)).ult (forestLowWord (anchorLabels z))) &&
        (!(forestHighWord (anchorLabels z)).ult (forestLowWord (markLabels z)))}
      (24 * n + 27) := by
  have hmLow (bit : Fin (n + 1)) :
      (fun z => (forestLowWord (markLabels z)).getLsbD bit.val) ∈ s := by
    simpa only [forestLowWord, BitString.getLsbD_equivBitVec] using
      hmark ⟨Fin.castAdd (n + 1) bit, rfl⟩
  have haLow (bit : Fin (n + 1)) :
      (fun z => (forestLowWord (anchorLabels z)).getLsbD bit.val) ∈ s := by
    simpa only [forestLowWord, BitString.getLsbD_equivBitVec] using
      hanchor ⟨Fin.castAdd (n + 1) bit, rfl⟩
  have haHigh (bit : Fin (n + 1)) :
      (fun z => (forestHighWord (anchorLabels z)).getLsbD bit.val) ∈ s := by
    simpa only [forestHighWord, BitString.getLsbD_equivBitVec] using
      hanchor ⟨Fin.natAdd (n + 1) bit, rfl⟩
  have h1 := (Synthesis.word_ult (s := s) (fun z => forestLowWord (markLabels z))
    (fun z => forestLowWord (anchorLabels z)) hmLow haLow).not
  have h2 := (Synthesis.word_ult (s := s) (fun z => forestHighWord (anchorLabels z))
    (fun z => forestLowWord (markLabels z)) haHigh hmLow).not
  exact (h1.and h2).mono Set.Subset.rfl Set.Subset.rfl (by omega)

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Synthesizing the transient compressed-forest reachability flag -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n : ℕ}

/-- Gate budget for the transient compressed-forest reachability query. -/
def transientForestCost (n s d M E L : ℕ) : ℕ :=
  2 + d + 6 * L * s +
    dictionaryCost n (n + 1 + (n + 1)) M (2 * L + 2) +
    dictionaryCost n (n + (n + 1 + (n + 1)) + (n + 3)) E (2 * L + 1) +
    (2 * L + 1) * (41 * n + 41) + (24 * n + 50)

/-- Synthesize the transient reachability flag from a depth circuit and forest tables. -/
theorem synthesis_transient_forest_reachability
    (c : Circuit signature n n) (L : ℕ) (hL : 0 < L)
    (depth : Circuit signature n (n + 2))
    (hd : ∀ x, BitString.equivBitVec (depth.eval interpretation x) =
      BitVec.ofNat (n + 2) (transientDepth (c.eval interpretation) x))
    (tables : ForestCircuitTables (c.eval interpretation) L) :
    ∃ out : Circuit signature (n + n) 1,
      (∀ z, 0 < transientDepth (c.eval interpretation) (inputRight z) →
        (out.eval interpretation z 0 = true ↔
          ∃ t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z)) ∧
      out.size ≤ transientForestCost n c.size depth.size
        tables.markCount tables.edgeTable.count L := by
  let f := c.eval interpretation
  let K := 2 * L
  let Q := K + 1
  let b := Synthesis.Builder.start interpretation (inputs (n + n))
  let b := b.add ((Synthesis.const false).union (Synthesis.const true))
  synthesis_step b using synthesis_depthWord f depth hd b.wires inputRight
  synthesis_step b using Synthesis.orbit (t := K) c inputLeft
  synthesis_step b using Synthesis.orbit (t := K) c inputRight
  have hxTrace (j : Fin Q) : wires (fun z => f^[j.val] (inputLeft z)) ⊆ b.wires := by
    have := Synthesis.subset_stages (fun j => wires fun z => f^[j] (inputLeft z))
      (Nat.le_of_lt_succ j.isLt)
    synthesis_available
  have hyTrace (j : Fin Q) : wires (fun z => f^[j.val] (inputRight z)) ⊆ b.wires := by
    have := Synthesis.subset_stages (fun j => wires fun z => f^[j] (inputRight z))
      (Nat.le_of_lt_succ j.isLt)
    synthesis_available
  let markQueries : BitString (n + n) → Fin (Q + 1) → BitString n :=
    fun z j => Fin.lastCases (inputRight z) (fun i : Fin Q => f^[i.val] (inputLeft z)) j
  have hmarkQ (j : Fin (Q + 1)) : wires (fun z => markQueries z j) ⊆ b.wires := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [markQueries, Fin.lastCases_last]
      synthesis_available
    · simpa only [markQueries, Fin.lastCases_castSucc] using hxTrace i
  obtain ⟨mFlags, mRecords, hmDict, hmSynth⟩ := synthesis_fixed_dictionary b.wires
    tables.marks tables.marks_injective
    (fun i => forestLabelWord tables.low tables.high (tables.marks i)) markQueries hmarkQ
  let b := b.add hmSynth
  obtain ⟨eFlags, eRecords, heDict, heSynth⟩ := synthesis_fixed_dictionary b.wires
    tables.edgeTable.key tables.edgeTable.key_injective
    (fun i => forestAnchorWord f tables.low tables.high (tables.edgeTable.start i))
    (fun z (j : Fin Q) => f^[j.val] (inputRight z)) (by synthesis_available)
  let b := b.add heSynth
  synthesis_step b using synthesis_prefix_hit b.wires
      (fun z (j : Fin Q) => f^[j.val] (inputLeft z)) inputRight
  obtain ⟨foundH, markLabels, hmarkSpec, hmarkSynth⟩ := synthesis_selected_mark f L tables
    b.wires (by synthesis_available)
    (fun z (j : Fin Q) => f^[j.val] (inputLeft z))
    (fun z (j : Fin Q) => mFlags z j.castSucc)
    (fun z (j : Fin Q) => mRecords z j.castSucc)
    (by synthesis_available) (by synthesis_available)
    (fun z j => by simpa [markQueries] using hmDict z j.castSucc)
  let b := b.add hmarkSynth
  obtain ⟨foundA, anchorState, anchorLabels, hanchorSpec, hanchorSynth⟩ :=
    synthesis_selected_anchor f L tables
      (fun j => Nat.le_of_lt_succ j.isLt)
      (fun k hk => ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩)
      b.wires (by synthesis_available) (by synthesis_available)
      (fun z => mFlags z (Fin.last Q)) (fun z => mRecords z (Fin.last Q))
      (by synthesis_available) (by synthesis_available)
      (fun z => by simpa [markQueries] using hmDict z (Fin.last Q))
      eFlags eRecords (by synthesis_available) (by synthesis_available) heDict
  let b := b.add hanchorSynth
  synthesis_step b using Synthesis.orbit (t := K) c anchorState
  synthesis_step b using synthesis_interval_containment b.wires markLabels anchorLabels
  let intervalBit : BooleanFunction (n + n) := fun z =>
    (!(forestLowWord (markLabels z)).ult (forestLowWord (anchorLabels z))) &&
    (!(forestHighWord (anchorLabels z)).ult (forestLowWord (markLabels z)))
  have haTrace (j : Fin Q) : wires (fun z => f^[j.val] (anchorState z)) ⊆ b.wires := by
    have := Synthesis.subset_stages (fun j => wires fun z => f^[j] (anchorState z))
      (Nat.le_of_lt_succ j.isLt)
    synthesis_available
  synthesis_step b using synthesis_prefix_hit b.wires
      (fun z (j : Fin Q) => f^[j.val] (anchorState z)) inputRight
  let verifyBit : BooleanFunction (n + n) :=
    fun z => decide (∃ j : Fin Q, f^[j.val] (anchorState z) = inputRight z)
  let shortBit : BooleanFunction (n + n) :=
    fun z => decide (∃ j : Fin Q, f^[j.val] (inputLeft z) = inputRight z)
  have hfinal : Synthesis interpretation b.wires
      {fun z => shortBit z || (foundH z && foundA z && verifyBit z && intervalBit z)} 4 :=
    (Synthesis.of_mem (by synthesis_available)).or
      (((Synthesis.of_mem (by synthesis_available)).and
        (Synthesis.of_mem (by synthesis_available))).and
          (Synthesis.of_mem (by synthesis_available)) |>.and
            (Synthesis.of_mem (by synthesis_available)))
  let b := b.add hfinal
  have hchain := b.finish
    (t := {fun z => shortBit z || (foundH z && foundA z && verifyBit z && intervalBit z)})
    (by synthesis_available) le_rfl
  obtain ⟨out, hout, hsize⟩ := hchain.exists_circuit
  refine ⟨out, fun z hyPos => ?_, hsize.trans ?_⟩
  · rw [hout z]
    change (shortBit z || (foundH z && foundA z && verifyBit z && intervalBit z)) = true ↔ _
    let hChosen : BitString n :=
      if h : foundH z = true then
        f^[(Classical.choose ((hmarkSpec z).1 h)).val] (inputLeft z)
      else inputLeft z
    have hjeq (hf : foundH z = true) :
        hChosen = f^[(Classical.choose ((hmarkSpec z).1 hf)).val] (inputLeft z) :=
      dite_eq_left hf
    have hHsound : foundH z = true →
        hChosen ∈ forestMarks f tables.H ∧
          ∃ d ≤ 2 * L, f^[d] (inputLeft z) = hChosen := fun hf =>
      ⟨hjeq hf ▸ (Classical.choose_spec ((hmarkSpec z).1 hf)).1, _,
        Nat.le_of_lt_succ (Classical.choose ((hmarkSpec z).1 hf)).isLt, (hjeq hf).symm⟩
    have hHcomplete : (∃ d ≤ 2 * L, f^[d] (inputLeft z) ∈ forestMarks f tables.H) →
        foundH z = true := fun ⟨d, hd, hmem⟩ =>
      (hmarkSpec z).2 ⟨⟨d, Nat.lt_succ_of_le hd⟩, hmem⟩
    have hnav := forest_navigation_spec f tables.H L hL tables.cover tables.low tables.high
      tables.interval (inputLeft z) (inputRight z) hChosen (anchorState z) hyPos
      (foundH z) (foundA z) hHsound hHcomplete (fun hf => ((hanchorSpec z).1 hf).1)
      (hanchorSpec z).2
    rw [hnav]
    have hintIff (hfH : foundH z = true) (hfA : foundA z = true) :
        intervalBit z = true ↔
          (tables.low (anchorState z) ≤ tables.low hChosen ∧
            tables.low hChosen ≤ tables.high (anchorState z)) := by
      dsimp only [intervalBit]
      rw [(Classical.choose_spec ((hmarkSpec z).1 hfH)).2, ← hjeq hfH,
        ((hanchorSpec z).1 hfA).2]
      exact forest_label_interval tables.low tables.high (anchorState z) hChosen
    simp only [shortBit, verifyBit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Fin.exists_iff, Q, K, Nat.lt_add_one_iff, exists_prop]
    exact or_congr_right ⟨fun ⟨⟨⟨hfH, hfA⟩, hv⟩, hi⟩ => ⟨hfH, hfA, hv, (hintIff hfH hfA).mp hi⟩,
      fun ⟨hfH, hfA, hv, hi⟩ => ⟨⟨⟨hfH, hfA⟩, hv⟩, (hintIff hfH hfA).mpr hi⟩⟩
  · dsimp +zetaDelta [Synthesis.Builder.add, Synthesis.Builder.start] at hsize ⊢
    rw [transientForestCost, Nat.add_assoc (2 * L) 1 1]
    nlinarith

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Square-root-size reachability circuits via compressed forests -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

attribute [local instance] lexOrder

variable {n : ℕ}

/-- Every shared dictionary lookup in the compressed-forest query fits within `powerBudget`. -/
theorem forest_dictionary_cost_le (n s v M Q L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (hv : v ≤ 4 * n + 5) (hM : M ≤ 2 * (2 ^ n / L)) (hQ : Q ≤ 2 * L + 2) :
    dictionaryCost n v M Q ≤ 1500000 * powerBudget n s (2 ^ n) L := by
  let N := 2 ^ n
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hMN : M ≤ 2 * N := hM.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have hd : Nat.clog 2 (M + Q + 1) ≤ n + 3 := Nat.clog_le_of_le_pow <| by
    have : 2 ^ (n + 3) = 8 * N := by rw [pow_add]; ring
    omega
  have hw : (Nat.clog 2 (M + Q + 1) + n + (1 + v) + 3) ^ 3 ≤ 1728 * (n + 1) ^ 3 :=
    calc (Nat.clog 2 (M + Q + 1) + n + (1 + v) + 3) ^ 3
        ≤ (12 * (n + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 1728 * (n + 1) ^ 3 := by ring
  have hr : M + Q + 1 ≤ 3 * (L + 2 ^ n / L + 1) := by lia
  have hb : (n + 1) ^ 3 * (L + 2 ^ n / L + 1) ≤ powerBudget n s (2 ^ n) L := Nat.le_add_left _ _
  unfold dictionaryCost
  calc 256 * (M + Q + 1) * (Nat.clog 2 (M + Q + 1) + n + (1 + v) + 3) ^ 3
      ≤ 256 * (3 * (L + 2 ^ n / L + 1)) * (1728 * (n + 1) ^ 3) := by gcongr
    _ = 1327104 * ((n + 1) ^ 3 * (L + 2 ^ n / L + 1)) := by ring
    _ ≤ 1500000 * powerBudget n s (2 ^ n) L := by nlinarith

/-- The transient compressed-forest query budget is bounded by `4000000 * powerBudget`. -/
theorem transientForestCost_le (n s d M E L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (hd : d ≤ 50000 * powerBudget n s (2 ^ n) L)
    (hM : M ≤ 2 * (2 ^ n / L)) (hE : E ≤ 2 * (2 ^ n / L)) :
    transientForestCost n s d M E L ≤ 4000000 * powerBudget n s (2 ^ n) L := by
  have hm := forest_dictionary_cost_le n s (n + 1 + (n + 1)) M (2 * L + 2) L
    hL hLN (by omega) hM le_rfl
  have he := forest_dictionary_cost_le n s (n + (n + 1 + (n + 1)) + (n + 3)) E (2 * L + 1) L
    hL hLN (by omega) hE (by omega)
  have hn1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have h1 : (2 * L + 1) * (41 * n + 41) ≤
      (3 * (L + 2 ^ n / L + 1)) * (41 * (n + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  have h2 : 24 * n + 50 + 2 ≤ 52 * ((n + 1) ^ 3 * (L + 2 ^ n / L + 1)) := by
    have : 1 ≤ L + 2 ^ n / L + 1 := by omega
    nlinarith
  have hb : (n + 1) ^ 3 * (L + 2 ^ n / L + 1) ≤ powerBudget n s (2 ^ n) L := Nat.le_add_left _ _
  have hs : L * s ≤ powerBudget n s (2 ^ n) L := Nat.le_add_right _ _
  unfold transientForestCost
  nlinarith

/-- **Transient reachability.** For transient targets, reachability has the same checkpoint tradeoff
as a single fixed iterate. -/
theorem forest_transient_circuit (c : Circuit signature n n) (L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + n) 1,
      (∀ z, 0 < transientDepth (c.eval interpretation) (inputRight z) →
        (out.eval interpretation z 0 = true ↔
          ∃ t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z)) ∧
      out.size ≤ 4000000 * powerBudget n c.size (2 ^ n) L := by
  obtain ⟨depth, hd, hds⟩ := checkpoint_depth_circuit c L hL hLN
  obtain ⟨tables⟩ := exists_forest_circuit_tables (c.eval interpretation) L hL
  obtain ⟨out, hout, hsize⟩ := synthesis_transient_forest_reachability c L hL depth hd tables
  exact ⟨out, hout, hsize.trans (transientForestCost_le n c.size depth.size
    tables.markCount tables.edgeTable.count L hL hLN hds tables.markCount_le tables.edgeCount_le)⟩

/-- The fixed overhead `2 + 50 (n + 4) ^ 2 + (49 n + 138)` of the navigation flag, beyond the
depth, label and transient circuits, is at most `1000 * powerBudget`. -/
theorem navigationOverhead_le (n s M L : ℕ) :
    2 + 50 * (n + 4) ^ 2 + (49 * n + 138) ≤ 1000 * powerBudget n s M L := by
  have hb := cube_le_powerBudget n s M L
  have h1 := Nat.pow_le_pow_left (show n + 4 ≤ 4 * (n + 1) by omega) 2
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  nlinarith

/-- **General reachability.** Combining compressed-forest ancestry for transient targets with
canonical cycle representatives for periodic targets decides reachability for all pairs `(x, y)`
within `4500000 * powerBudget n c.size (2 ^ n) L` gates. -/
theorem forest_reachability_circuit (c : Circuit signature n n) (L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + n) 1,
      (∀ z, out.eval interpretation z 0 = true ↔
        ∃ t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z) ∧
      out.size ≤ 4500000 * powerBudget n c.size (2 ^ n) L := by
  let f := c.eval interpretation
  obtain ⟨depth, hd, hds⟩ := checkpoint_depth_circuit c L hL hLN
  obtain ⟨label, hl, hls⟩ := cycle_label_circuit c L hL hLN
  obtain ⟨transient, htr, htrs⟩ := forest_transient_circuit c L hL hLN
  obtain ⟨out, hout, hsize⟩ :=
    ((synthesis_navigation_given_flag f depth hd label hl transient htr).mono
      (t' := {fun z => navigationBits f (inputLeft z) (inputRight z) 0})
      Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, rfl⟩) le_rfl).exists_circuit
  refine ⟨out, fun z => ?_,
    hsize.trans (by have := navigationOverhead_le n c.size (2 ^ n) L; omega)⟩
  rw [hout z]
  exact navigationBits_flag f (inputLeft z) (inputRight z)

/-- **Square-root reachability.** Optimizing the checkpoint parameter `L` gives a circuit of size at
most `9000000 * optimizedBudget n c.size (2 ^ n)` deciding reachability for all state pairs. -/
theorem forest_reachability_optimized (c : Circuit signature n n) :
    ∃ out : Circuit signature (n + n) 1,
      (∀ z, out.eval interpretation z 0 = true ↔
        ∃ t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z) ∧
      (out.size : ℝ) ≤ 9000000 * optimizedBudget n c.size (2 ^ n) := by
  obtain ⟨L, hL, hLN, hopt⟩ := exists_powerBudget_le_optimizedBudget n c.size (2 ^ n) le_rfl
  obtain ⟨out, hout, hs⟩ := forest_reachability_circuit c L hL hLN
  refine ⟨out, hout, ?_⟩
  cast_linarith [hs]

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Reachability and first-hitting-time circuits -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

attribute [local instance] lexOrder

variable {n : ℕ}

/-- Gate bound for the combined reachability and first-hitting-time circuit at spacing `L`. -/
def navigationBudget (n s L : ℕ) : ℕ :=
  2 + 4220000 * powerBudget n s (2 ^ n) L + 50 * (n + 4) ^ 2 + (49 * n + 138)

/-- **Reachability and first hitting time at spacing `L`.** Forest reachability plus depths, cycle
labels, and word arithmetic compute `navigationBits` within `navigationBudget n c.size L` gates. -/
theorem navigation_circuit (c : Circuit signature n n) (L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + n) (1 + (n + 1)),
      out.Computes interpretation (fun z =>
        navigationBits (c.eval interpretation) (inputLeft z) (inputRight z)) ∧
      out.size ≤ navigationBudget n c.size L := by
  obtain ⟨depth, hd, hds⟩ := checkpoint_depth_circuit c L hL hLN
  obtain ⟨label, hl, hls⟩ := cycle_label_circuit c L hL hLN
  obtain ⟨transient, htr, htrs⟩ := forest_transient_circuit c L hL hLN
  obtain ⟨out, hout, hsize⟩ :=
    (synthesis_navigation_given_flag _ depth hd label hl transient htr).exists_circuit_outputs
  refine ⟨out, hout, ?_⟩
  unfold navigationBudget
  omega

/-- Every component of `navigationBudget` fits within `4500000 * powerBudget`. -/
theorem navigationBudget_le (n s L : ℕ) :
    navigationBudget n s L ≤ 4500000 * powerBudget n s (2 ^ n) L := by
  have := navigationOverhead_le n s (2 ^ n) L
  unfold navigationBudget
  omega

/-- **Reachability and first hitting time**, with an explicit optimized gate bound. -/
theorem reachability_hitting_time (c : Circuit signature n n) :
    ∃ out : Circuit signature (n + n) (1 + (n + 1)),
      (∀ z, out.eval interpretation z 0 = true ↔
        ∃ t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z) ∧
      (∀ z, out.eval interpretation z 0 = true →
        let t := (BitString.equivBitVec fun i : Fin (n + 1) =>
          out.eval interpretation z (Fin.natAdd 1 i)).toNat
        (c.eval interpretation)^[t] (inputLeft z) = inputRight z ∧
          (∀ j < t, (c.eval interpretation)^[j] (inputLeft z) ≠ inputRight z) ∧
          t < 2 ^ n) ∧
      (out.size : ℝ) ≤ 9000000 * optimizedBudget n c.size (2 ^ n) := by
  obtain ⟨L, hL, hLN, ho⟩ := exists_powerBudget_le_optimizedBudget n c.size (2 ^ n) le_rfl
  obtain ⟨out, hout, hs⟩ := navigation_circuit c L hL hLN
  refine ⟨out, ?_, ?_, ?_⟩
  · intro z
    rw [hout z]
    exact navigationBits_flag _ _ _
  · intro z hz
    rw [hout z] at hz ⊢
    exact navigationBits_time _ _ _ ((navigationBits_flag _ _ _).mp hz)
  · cast_linarith [hs.trans (navigationBudget_le n c.size L)]

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Circuits returning complete visit schedules -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

attribute [local instance] lexOrder

variable {n : ℕ}

/-- **Minimal return period**, with zero denoting a transient state. -/
theorem minimal_period_circuit (c : Circuit signature n n) (L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature n (n + 1),
      (∀ x, (BitString.equivBitVec (out.eval interpretation x)).toNat =
        Function.minimalPeriod (c.eval interpretation) x) ∧
      out.size ≤ 110000 * powerBudget n c.size (2 ^ n) L := by
  let f := c.eval interpretation
  obtain ⟨labels, hl, hls⟩ := cycle_label_circuit c L hL hLN
  obtain ⟨cyclic, hc, hcs⟩ := periodicPts_circuit c L hL hLN
  let src : Set (BooleanFunction n) := inputs n ∪ {fun _ => false}
  have hlabels := Synthesis.circuit (I := interpretation) (s := src) labels (fun i x => x i)
    (fun bit => Or.inl ⟨bit, rfl⟩)
  have hcyclic := Synthesis.circuit (I := interpretation) (s := src) cyclic (fun i x => x i)
    (fun bit => Or.inl ⟨bit, rfl⟩)
  let s1 := src ∪ (wires (labels.eval interpretation) ∪
    wires (cyclic.eval interpretation))
  let ell : BitString n → BitVec (n + 3) := fun x => labelLength (labels.eval interpretation x)
  have he : wordWires ell ⊆ s1 := by
    rintro _ ⟨bit, rfl⟩
    simp only [ell, labelLength, BitString.getLsbD_equivBitVec]
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  have hw := wordWires_setWidth_subset (v := n + 1) (s := s1) he (Or.inl (Or.inr rfl))
  have hmux := Synthesis.word_mux (s := s1) (fun x => (ell x).setWidth (n + 1))
    (fun _ => (0 : BitVec (n + 1))) (fun x => cyclic.eval interpretation x 0)
    (Or.inr (Or.inr ⟨0, rfl⟩)) (fun i => hw ⟨i, rfl⟩)
    (fun i => by simpa using (show (fun _ : BitString n => false) ∈ s1 from Or.inl (Or.inr rfl)))
  obtain ⟨out, ho, hs⟩ := ((Synthesis.const (s := inputs n) false).trans
    ((hlabels.union hcyclic).trans hmux)).exists_circuit_outputs
  refine ⟨out, fun x => ?_, hs.trans ?_⟩
  · rw [ho x, BitString.equivBitVec_getLsbD]
    by_cases hy : x ∈ Function.periodicPts f
    · have htrue := (hc x).mpr hy
      simp only [htrue, ite_true]
      have hperiod := cycleLength_eq_minimalPeriod_of_mem_periodicPts f hy
      have hbound : cycleLength f x < 2 ^ (n + 1) :=
        (cycleLength_le_two_pow f x).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two n.lt_succ_self)
      have hbound3 : cycleLength f x < 2 ^ (n + 3) :=
        hbound.trans_le (Nat.pow_le_pow_right two_pos (by omega))
      dsimp only [ell]
      simp only [hl x, canonicalLabel, labelLength_labelBits, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      change cycleLength f x % 2 ^ (n + 3) % 2 ^ (n + 1) = Function.minimalPeriod f x
      rw [Nat.mod_eq_of_lt hbound3, Nat.mod_eq_of_lt hbound, hperiod]
    · have hfalse : cyclic.eval interpretation x 0 = false :=
        Bool.eq_false_iff.mpr (fun h => hy ((hc x).mp h))
      simp only [hfalse, Bool.false_eq_true, ite_false]
      exact (Function.minimalPeriod_eq_zero_of_notMem_periodicPts hy).symm
  · have hb : n + 1 ≤ powerBudget n c.size (2 ^ n) L :=
      (Nat.le_self_pow (by decide) _).trans (cube_le_powerBudget n c.size (2 ^ n) L)
    lia

/-- One reachability bit, an `(n + 1)`-bit first visit time, and an `(n + 1)`-bit return period. -/
abbrev visitScheduleWidth (n : ℕ) := (1 + (n + 1)) + (n + 1)

/-- The `(n + 1)`-bit first hitting time field of a visit-schedule record. -/
def visitScheduleFirst (v : BitString (visitScheduleWidth n)) : BitVec (n + 1) :=
  BitString.equivBitVec fun i => v (Fin.castAdd (n + 1) (Fin.natAdd 1 i))

/-- The `(n + 1)`-bit return period field of a visit-schedule record. -/
def visitSchedulePeriod (v : BitString (visitScheduleWidth n)) : BitVec (n + 1) :=
  BitString.equivBitVec fun i => v (Fin.natAdd (1 + (n + 1)) i)

/-- Whether time `t` belongs to the arithmetic progression encoded by `v`. -/
def visitScheduleContains (v : BitString (visitScheduleWidth n)) (t : ℕ) : Prop :=
  v (Fin.castAdd (n + 1) (0 : Fin (1 + (n + 1)))) = true ∧
    ∃ k, t = (visitScheduleFirst v).toNat + k * (visitSchedulePeriod v).toNat

/-- An arithmetic interpretation of a schedule; no additional-input gate bound is asserted. -/
def visitScheduleCount (v : BitString (visitScheduleWidth n)) (T : ℕ) : ℕ :=
  if v (Fin.castAdd (n + 1) (0 : Fin (1 + (n + 1)))) then
    arithmeticProgressionCount (visitScheduleFirst v).toNat (visitSchedulePeriod v).toNat T
  else 0

/-- `visitScheduleCount v T` counts the times `t ≤ T` satisfying `visitScheduleContains v t`. -/
theorem visitScheduleCount_spec (v : BitString (visitScheduleWidth n)) (T : ℕ) :
    Set.ncard {t : ℕ | t ≤ T ∧ visitScheduleContains v t} = visitScheduleCount v T := by
  unfold visitScheduleCount visitScheduleContains
  split_ifs with hflag
  · simp only [hflag, true_and]
    exact arithmeticProgressionCount_spec _ _ _
  · simp only [hflag, Bool.false_eq_true, false_and, and_false, Set.ofPred_false, Set.ncard_empty]

/-- **Visit-schedule circuit at spacing `L`.** The returned record describes every visit time, with
period zero encoding a singleton visit to a transient target. -/
theorem visit_schedule_circuit (c : Circuit signature n n) (L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + n) (visitScheduleWidth n),
      (∀ z t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z ↔
        visitScheduleContains (out.eval interpretation z) t) ∧
      out.size ≤ 5000000 * powerBudget n c.size (2 ^ n) L := by
  let f := c.eval interpretation
  obtain ⟨nav, hn, hns⟩ := navigation_circuit c L hL hLN
  obtain ⟨period, hp, hps⟩ := minimal_period_circuit c L hL hLN
  have hnav := Synthesis.circuit (I := interpretation) (s := inputs (n + n)) nav (fun i z => z i)
    (fun bit => ⟨bit, rfl⟩)
  have hperiod := Synthesis.circuit (I := interpretation) (s := inputs (n + n))
    period (fun i z => inputRight z i) (fun bit => ⟨Fin.natAdd n bit, rfl⟩)
  let output := fun z => Fin.append (nav.eval interpretation z)
    (period.eval interpretation (inputRight z))
  have hs := (hnav.union hperiod).mono Set.Subset.rfl
    (show wires output ⊆ wires (nav.eval interpretation) ∪
      wires (fun z => period.eval interpretation (inputRight z)) from by
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp only [output, Fin.append_left]⟩
      | right i => exact Or.inr ⟨i, by simp only [output, Fin.append_right]⟩) le_rfl
  obtain ⟨out, ho, hsize⟩ := hs.exists_circuit_outputs
  refine ⟨out, fun z t => ?_, hsize.trans ?_⟩
  · rw [ho z]
    simp only [visitScheduleContains, visitScheduleFirst, visitSchedulePeriod, output,
      Fin.append_left, Fin.append_right, hp, hn z]
    have hflag := navigationBits_flag f (inputLeft z) (inputRight z)
    constructor
    · intro ht
      have hr : ∃ t, f^[t] (inputLeft z) = inputRight z := ⟨t, ht⟩
      have hd := navigationBits_time f (inputLeft z) (inputRight z) hr
      exact ⟨hflag.mpr hr, (visit_schedule_of_first f _ _ _ hd.1 hd.2.1 t).mp ht⟩
    · rintro ⟨hr, ht⟩
      have hd := navigationBits_time f (inputLeft z) (inputRight z) (hflag.mp hr)
      exact (visit_schedule_of_first f _ _ _ hd.1 hd.2.1 t).mpr ht
  · have hnB := hns.trans (navigationBudget_le n c.size L)
    lia

/-- **Square-root visit-schedule circuit.** Optimizing `L` gives a circuit of size at most
`10000000 * optimizedBudget n c.size (2 ^ n)` whose output record characterizes all visit times and
determines the exact visit count up to any deadline `T`. -/
theorem visit_schedule_optimized (c : Circuit signature n n) :
    ∃ out : Circuit signature (n + n) (visitScheduleWidth n),
      (∀ z t, (c.eval interpretation)^[t] (inputLeft z) = inputRight z ↔
        visitScheduleContains (out.eval interpretation z) t) ∧
      (∀ z T, Set.ncard {t : ℕ | t ≤ T ∧
        (c.eval interpretation)^[t] (inputLeft z) = inputRight z} =
          visitScheduleCount (out.eval interpretation z) T) ∧
      (out.size : ℝ) ≤ 10000000 * optimizedBudget n c.size (2 ^ n) := by
  obtain ⟨L, hL, hLN, hopt⟩ := exists_powerBudget_le_optimizedBudget n c.size (2 ^ n) le_rfl
  obtain ⟨out, ho, hs⟩ := visit_schedule_circuit c L hL hLN
  refine ⟨out, ho, fun z T => ?_, ?_⟩
  · rw [← visitScheduleCount_spec]
    exact congrArg Set.ncard (Set.ext fun t => and_congr_right fun _ => ho z t)
  · cast_linarith

end Cslib.Circuits.Boolean.Iteration

end
