/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Buffer
public import CslibFrontier.Computability.PolyTime.CSP.Table
public import CslibFrontier.Computability.PolyTime.CSP.Occurrence
public import CslibFrontier.Logics.Propositional.CSP.Edge.Augmenting
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Finite buffers for the two-phase edge-CSP augmentation

The input contains the existing explicit-table CSP, two occurrence bit buffers, and an excluded
starting variable. Positions retain constraint and scope order. All scans traverse actual lists;
no loop is paid for by a binary variable name or a table's declared arity.

This module compiles the two phases of Lemma 31 of [KazdaKolmogorovRolinek2018], arXiv v6,
Section 6.1, printed p. 15. The improving comparison is supplied as input; this routine does not
find it or solve the CSP. Walk codes represent the existing `CSP.Walk`, without introducing
another trail predicate.

## Main definitions

* `Input`: the complete explicit-table input, with two finite occurrence label buffers.
* `WalkCode`, `code`, `decode`: the representation bridge to the existing incidence walks.
* `run`: the total finite implementation, rejecting incorrect buffer widths.

## Main results

* `computableInPolyTime_run`: uniform ordinary native polynomial time in the full framed input.
* `run_eq`: exact agreement with `EdgeInstance.augmentingWalk`, without semantic assumptions.
* `run_spec`: decoded augmentation and the combined exchange bound for a valid improvement.
-/

public section

namespace Cslib.Complexity.CSP.EdgeAugmenting

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM

/-- Complete augmentation input, with bits in constraint-then-scope occurrence order. -/
structure Input where
  /-- The original CSP, with explicit table relations and binary variable names. -/
  body : CSP Table ℕ
  /-- Original occurrence labels. -/
  labels : List Bool
  /-- Supplied improving comparison, in the same positional order. -/
  comparison : List Bool
  /-- Variable excluded only as the start, not as the terminal variable. -/
  excluded : ℕ

/-- The CSP, original bits and comparison bits are framed in field order; the final variable
name is binary. Tables include their binary arity and explicitly framed Boolean rows. -/
enc_structure encInput : Input where
  body : (encCSP encTable encNat), labels : (encList encBool),
  comparison : (encList encBool), excluded : encNat

/-- A representation of an existing walk by global occurrence indices. -/
structure WalkCode where
  /-- Starting variable, encoded in binary. -/
  start : ℕ
  /-- Global occurrence indices in each ordered exchange, retaining repeated constraints. -/
  steps : List (ℕ × ℕ)
  deriving Repr

-- Ordinary clients reduce equality of walk codes in checked executable examples.
@[expose] section
deriving instance DecidableEq for WalkCode
end

/-- A binary start, framed, followed by framed pairs of binary global occurrence indices. -/
enc_structure encWalkCode : WalkCode where
  start : encNat, steps : (encList (encProd encNat encNat))

-- Scoped `fun_prop` bundle for public binary-position structure encodings,
-- kept separate from the internal unary `encWalkCodeWork` rules.
namespace PolyTime

attribute [scoped fun_prop]
  encInput_body_polyTime encInput_labels_polyTime encInput_comparison_polyTime
  encInput_excluded_polyTime encInput_mk_polyTime
  encWalkCode_start_polyTime encWalkCode_steps_polyTime encWalkCode_mk_polyTime

end PolyTime

open scoped PolyTime

/-- Project the existing walk to global occurrence indices. -/
@[expose] def code {F : CSP Table ℕ} (w : Walk F) : WalkCode :=
  ⟨w.start, w.steps.map fun (o, p) => (occurrenceIndex o, occurrenceIndex p)⟩

/-- Hamming distance between two equal-width occurrence buffers. -/
@[expose] def distance (f g : List Bool) : ℕ :=
  (f.zip g).countP fun a => a.1 != a.2

/-- First feasible repair pair reducing a comparison-only defect. -/
@[expose] def repairPair (F : CSP Table ℕ) (f g : List Bool) :
    Option (OccurrenceRecord ℕ × OccurrenceRecord ℕ) :=
  ((CSP.occurrences F).product (CSP.occurrences F)).find? fun a =>
    decide (a.1.constraint = a.2.constraint) && decide (a.1 ≠ a.2) &&
      (readRecord F g a.1 != readRecord F f a.1) &&
      (readRecord F g a.2 != readRecord F f a.2) &&
      !inconsistent F f a.1.var && inconsistent F g a.1.var &&
      valid F (flip g [(CSP.occurrences F).idxOf a.1, (CSP.occurrences F).idxOf a.2])

/-- One repair-phase step: flip the first feasible repair pair and increment the count. -/
@[expose] def repairStep (input : Input) (state : List Bool × ℕ) : List Bool × ℕ :=
  (repairPair input.body input.labels state.1).elim state fun a =>
    (flip state.1 [(CSP.occurrences input.body).idxOf a.1,
      (CSP.occurrences input.body).idxOf a.2], state.2 + 1)

/-- First phase on finite buffers. The unary clock counts actual occurrence disagreements. -/
@[expose] def repair (input : Input) : List Bool × ℕ :=
  (repairStep input)^[distance input.labels input.comparison] (input.comparison, 0)

/-- First occurrence whose variable is a non-excluded defect of `labels` resolved in `g`. -/
@[expose] def findStart (input : Input) (g : List Bool) : Option (OccurrenceRecord ℕ) :=
  (CSP.occurrences input.body).find? fun o => decide (o.var ≠ input.excluded) &&
    inconsistent input.body input.labels o.var && !inconsistent input.body g o.var

/-- Occurrence buffer obtained by flipping all global positions visited by `w`. -/
@[expose] def flipped (input : Input) (w : WalkCode) : List Bool :=
  flip input.labels (w.steps.flatMap fun a => [a.1, a.2])

/-- Read an actual incidence record at a global position, defaulting to `⟨0, 0, 0⟩` when
that position is outside the finite original occurrence list. -/
@[expose] def recordAt (F : CSP Table ℕ) (i : ℕ) : OccurrenceRecord ℕ :=
  (CSP.occurrences F).getD i ⟨0, 0, 0⟩

/-- Read the last output port's original variable. An empty walk retains its original start;
an invalid last position uses the same zero-record default as `recordAt`. -/
@[expose] def finish (input : Input) (w : WalkCode) : ℕ :=
  w.steps.reverse.head?.elim w.start fun (_, output) =>
    (recordAt input.body output).var

/-- First feasible extension pair continuing `w` towards the repaired comparison `g`. -/
@[expose] def walkPair (input : Input) (g : List Bool) (w : WalkCode) :
    Option (OccurrenceRecord ℕ × OccurrenceRecord ℕ) :=
  let current := flipped input w
  ((CSP.occurrences input.body).product (CSP.occurrences input.body)).find? fun a =>
    decide (a.1.var = finish input w) && decide (a.1.constraint = a.2.constraint) &&
      decide (a.1 ≠ a.2) &&
      (readRecord input.body current a.1 != readRecord input.body g a.1) &&
      (readRecord input.body current a.2 != readRecord input.body g a.2) &&
      valid input.body (flip current [(CSP.occurrences input.body).idxOf a.1,
        (CSP.occurrences input.body).idxOf a.2])

/-- One walk-building step, freezing once an original defect is reached. -/
@[expose] def walkStep (input : Input) (g : List Bool)
    (state : WalkCode × Bool) : WalkCode × Bool :=
  if state.2 then state else
    (walkPair input g state.1).elim state fun a =>
      (⟨state.1.start, state.1.steps ++ [((CSP.occurrences input.body).idxOf a.1,
        (CSP.occurrences input.body).idxOf a.2)]⟩,
        inconsistent input.body input.labels a.2.var)

/-- Second phase on finite buffers. A stopped bit preserves the first reached original defect;
an exhausted or unsuccessful scan rejects. -/
@[expose] def buildWalk (input : Input) (g : List Bool) (start : ℕ) : Option WalkCode :=
  let final := (walkStep input g)^[distance input.labels g] (⟨start, []⟩, false)
  if final.2 then some final.1 else none

/-- Total finite implementation of the two phases. Both buffers must have exactly the actual
occurrence count; malformed widths reject before either phase. -/
@[expose] def run (input : Input) : Option WalkCode :=
  if input.labels.length = (CSP.occurrences input.body).length ∧
      input.comparison.length = (CSP.occurrences input.body).length then
    let fixed := (repair input).1
    (findStart input fixed).elim none fun o => buildWalk input fixed o.var
  else none

/-- Work representation: the binary start is framed, and bounded occurrence positions are
unary. This internal representation is converted to the binary `encWalkCode` on output. -/
private enc_structure encWalkCodeWork : WalkCode where
  start : encNat, steps : (encList (encProd encUnary encUnary))

@[local fun_prop]
private theorem poly_distance :
    ComputableInPolyTime (fun p : List Bool × List Bool => distance p.1 p.2)
      (encProd (encList encBool) (encList encBool)) encUnary := by
  fun_prop [distance]

@[local fun_prop]
private theorem poly_repairPair :
    ComputableInPolyTime (fun p : CSP Table ℕ × List Bool × List Bool =>
      repairPair p.1 p.2.1 p.2.2)
      (encProd (encCSP encTable encNat) (encProd (encList encBool) (encList encBool)))
      (encSilentOption (encProd encRecord encRecord)) := by
  fun_prop [repairPair]

private abbrev encRepairState := encProd (encList encBool) encUnary

private theorem poly_repairStep :
    ComputableInPolyTime (fun p : Input × (List Bool × ℕ) => repairStep p.1 p.2)
      (encProd encInput encRepairState) encRepairState := by
  fun_prop [repairStep]

@[local fun_prop]
private theorem poly_repair :
    ComputableInPolyTime repair encInput encRepairState := by
  unfold repair
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (by fun_prop) (by fun_prop) poly_repairStep (growth := fun _ => 1) ⟨.const 1, ?_⟩
  rintro input ⟨g, k⟩
  unfold repairStep
  cases repairPair input.body input.labels g <;>
    simp [length_encList, length_flip, encUnary_apply]; omega

@[local fun_prop]
private theorem poly_findStart :
    ComputableInPolyTime (fun p : Input × List Bool => findStart p.1 p.2)
      (encProd encInput (encList encBool)) (encSilentOption encRecord) := by
  fun_prop [findStart]

@[local fun_prop]
private theorem poly_flipped :
    ComputableInPolyTime (fun p : Input × WalkCode => flipped p.1 p.2)
      (encProd encInput encWalkCodeWork) (encList encBool) := by
  fun_prop [flipped]

@[local fun_prop]
private theorem poly_recordAt :
    ComputableInPolyTime (fun p : CSP Table ℕ × ℕ => recordAt p.1 p.2)
      (encProd (encCSP encTable encNat) encUnary) encRecord :=
  ComputableInPolyTime.listGetD_binary (OccurrenceRecord.mk 0 0 0) (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))

@[local fun_prop]
private theorem poly_finish :
    ComputableInPolyTime (fun p : Input × WalkCode => finish p.1 p.2)
      (encProd encInput encWalkCodeWork) encNat := by
  unfold finish
  exact ComputableInPolyTime.optionElimWithInput (encB := encProd encUnary encUnary)
    (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem poly_walkPair :
    ComputableInPolyTime (fun p : Input × List Bool × WalkCode =>
      walkPair p.1 p.2.1 p.2.2)
      (encProd encInput (encProd (encList encBool) encWalkCodeWork))
      (encSilentOption (encProd encRecord encRecord)) := by
  fun_prop [walkPair]

private abbrev encWalkState := encProd encWalkCodeWork encBool

private theorem poly_walkStep :
    ComputableInPolyTime (fun p : (Input × List Bool) × (WalkCode × Bool) =>
      walkStep p.1.1 p.1.2 p.2)
      (encProd (encProd encInput (encList encBool)) encWalkState) encWalkState := by
  polytime [walkStep]

@[local fun_prop]
private theorem poly_buildWalk :
    ComputableInPolyTime (fun p : Input × List Bool × ℕ => buildWalk p.1 p.2.1 p.2.2)
      (encProd encInput (encProd (encList encBool) encNat)) (encSilentOption encWalkCodeWork) := by
  have hloop : ComputableInPolyTime
      (fun p : Input × List Bool × ℕ =>
        (walkStep p.1 p.2.1)^[distance p.1.labels p.2.1] (⟨p.2.2, []⟩, false))
      (encProd encInput (encProd (encList encBool) encNat)) encWalkState := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth
      (par := fun p : Input × List Bool × ℕ => (p.1, p.2.1))
      (step := fun p : Input × List Bool => walkStep p.1 p.2)
      (by fun_prop) (by fun_prop) (by fun_prop) poly_walkStep
      (growth := fun p => (CSP.occurrences p.1.body).length * 12 + 6) ?_ ?_
    · have hr : ComputableInPolyTime
          (fun p : Input × List Bool × ℕ => (CSP.occurrences p.1.body).length)
          (encProd encInput (encProd (encList encBool) encNat)) encUnary := by fun_prop
      exact (hr.polyBounded.mul (.const 12)).add (.const 6)
    · rintro p ⟨w, _ | _⟩
      · cases hp : walkPair p.1 p.2.1 w with
        | none => simp [walkStep, hp]
        | some a =>
          rcases a with ⟨o, q⟩
          have ho : (CSP.occurrences p.1.body).idxOf o ≤ (CSP.occurrences p.1.body).length :=
            List.idxOf_le_length
          have hq : (CSP.occurrences p.1.body).idxOf q ≤ (CSP.occurrences p.1.body).length :=
            List.idxOf_le_length
          simp only [walkStep, Bool.false_eq_true, ↓reduceIte, hp, Option.elim_some]
          enc_len [encWalkCodeWork_apply, encList_append]
      · simp [walkStep]
  fun_prop [buildWalk]

private theorem poly_output : ComputableInPolyTime (fun w : WalkCode => w)
    encWalkCodeWork encWalkCode :=
  encWalkCode_mk_polyTime (encWalkCodeWork_start_polyTime .id') <|
    (encWalkCodeWork_steps_polyTime .id').reencodeList
      ((ComputableInPolyTime.unary_to_binary.comp (.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))

/-- Uniform native polynomial time on complete framed inputs, without validity, edge-instance,
even-delta-matroid or improvement assumptions. Width errors reject; all other data are processed
by list scans and occurrence clocks. -/
@[fun_prop] theorem computableInPolyTime_run :
    ComputableInPolyTime run encInput (encSilentOption encWalkCode) := by
  have hwork : ComputableInPolyTime run encInput (encSilentOption encWalkCodeWork) := by
    polytime [run]
  simpa only [Option.map_id'] using
    ComputableInPolyTime.optionMapWithInput (f := fun (_ : Input) (w : WalkCode) => w)
      (encC := encWalkCode) hwork (poly_output.comp (.snd _ _))

/-- Decode global positions into the existing dependent occurrence type. Out-of-range indices
reject. This is a representation bridge, with no additional mathematical walk predicate. -/
@[expose] def decode (F : CSP Table ℕ) (w : WalkCode) : Option (Walk F) := do
  let steps ← w.steps.mapM fun (o, p) => do
    let a ← (incidenceList F)[o]?
    let b ← (incidenceList F)[p]?
    pure (a, b)
  pure ⟨w.start, steps⟩

/-- The walk representation is lossless, including empty walks and repeated constraint visits. -/
theorem decode_code {F : CSP Table ℕ} (w : Walk F) : decode F (code w) = some w := by
  rcases w with ⟨start, steps⟩
  simpa [decode, code, List.mapM_map, Function.comp_def, getElem?_occurrenceIndex,
    Option.pure_def] using congrArg (Option.bind · fun s => some (Walk.mk start s))
    (List.mapM_pure (m := Option) (f := id) (l := steps))

private theorem distance_eq {F : CSP Table ℕ} (f g : List Bool)
    (hf : f.length = (incidenceList F).length)
    (hg : g.length = (incidenceList F).length) :
    distance f g = hammingDist (labeling F f) (labeling F g) := by
  have hu : (incidenceList F).toFinset = Finset.univ := by
    ext o
    simp [mem_incidenceList]
  conv_lhs => rw [buffer_eq f hf, buffer_eq g hg]
  rw [distance, List.zip_map', List.countP_map, hammingDist, ← hu,
    (incidenceList_nodup F).card_eq_countP]
  congr 1

private theorem pairs_records (F : CSP Table ℕ) :
    (CSP.occurrences F).product (CSP.occurrences F) =
      ((incidenceList F).product (incidenceList F)).map
        (fun (o, p) => (o.record, p.record)) := by
  simp [occurrences_eq_map_incidenceList, List.product, List.flatMap_map,
    List.map_flatMap, List.map_map,
    Function.comp_def]

private theorem findPair_records_eq (F : CSP Table ℕ)
    (pred : OccurrenceRecord ℕ × OccurrenceRecord ℕ → Bool)
    (P : Occurrence F × Occurrence F → Prop) [DecidablePred P]
    (h : ∀ o p : Occurrence F, pred (o.record, p.record) = true ↔ P (o, p)) :
    ((CSP.occurrences F).product (CSP.occurrences F)).find? pred =
      (EdgeInstance.findPair F P).map fun (o, p) => (o.record, p.record) := by
  unfold EdgeInstance.findPair
  rw [pairs_records, List.find?_map]
  congr 2
  funext ⟨o, p⟩
  rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq]
  exact h o p

private theorem repairPair_eq (F : CSP Table ℕ) (f g : List Bool)
    (hg : g.length = (incidenceList F).length) :
    repairPair F f g =
      (EdgeInstance.findPair F (EdgeInstance.RepairMove Table.sem
        (labeling F f) (labeling F g))).map fun (o, p) => (o.record, p.record) := by
  unfold repairPair
  refine findPair_records_eq F _ _ fun o p => ?_
  have hne : o.record ≠ p.record ↔ o ≠ p := Occurrence.record_injective.ne_iff
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, read_record, record_index,
    valid_eq, inconsistent_eq, labeling_flip_pair g o p hg, hne,
    show o.record.constraint = o.constraint.val from rfl,
    show p.record.constraint = p.constraint.val from rfl,
    show o.record.var = o.var from rfl, Fin.val_inj, EdgeInstance.RepairMove]
  simp only [← decide_not, decide_eq_true_eq]
  tauto


private theorem repair_length (input : Input) (n : ℕ) (state : List Bool × ℕ) :
    ((repairStep input)^[n] state).1.length = state.1.length := by
  have h : (fun s : List Bool × ℕ => s.1.length) ∘ repairStep input = fun s => s.1.length := by
    funext s
    simp only [Function.comp_apply]
    unfold repairStep
    cases repairPair input.body input.labels s.1 <;> simp [length_flip]
  exact congrFun (Function.iterate_invariant h n) state

private theorem repair_iter (input : Input) (n : ℕ) (g : List Bool) (k : ℕ)
    (hg : g.length = (incidenceList input.body).length) :
    let actual := EdgeInstance.repair Table.sem (labeling input.body input.labels) n
      (labeling input.body g)
    labeling input.body ((repairStep input)^[n] (g, k)).1 = actual.1 ∧
      ((repairStep input)^[n] (g, k)).2 = k + actual.2 := by
  induction n generalizing g k with
  | zero => simp [EdgeInstance.repair]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [repairStep, repairPair_eq _ _ _ hg]
    cases hs : EdgeInstance.findPair input.body (EdgeInstance.RepairMove Table.sem
        (labeling input.body input.labels) (labeling input.body g)) with
    | none =>
      have hfixed : repairStep input (g, k) = (g, k) := by
        simp [repairStep, repairPair_eq _ _ _ hg, hs]
      simp [Function.iterate_fixed hfixed, EdgeInstance.repair, hs]
    | some a =>
      rcases a with ⟨o, p⟩
      have hi := ih (flip g [occurrenceIndex o, occurrenceIndex p]) (k + 1)
        (by simpa only [length_flip] using hg)
      simpa only [Option.map_some, Option.elim_some, Prod.fst, Prod.snd, record_index,
        EdgeInstance.repair, hs, labeling_flip_pair g o p hg,
        Nat.add_assoc, Nat.add_comm 1] using hi

/-- Looking up the binary position of an actual occurrence recovers its exact positional
record, including both original local coordinates and its original variable name. -/
theorem recordAt_index {F : CSP Table ℕ} (o : Occurrence F) :
    recordAt F (occurrenceIndex o) = o.record := by
  have hi := occurrenceIndex_lt o
  simp [recordAt, occurrences_eq_map_incidenceList, List.getD_eq_getElem?_getD,
    getElem?_occurrenceIndex]

private theorem flipped_eq (input : Input) (w : Walk input.body)
    (hlen : input.labels.length = (incidenceList input.body).length) :
    labeling input.body (flipped input (code w)) = w.flip (labeling input.body input.labels) := by
  have he : (code w).steps.flatMap (fun (o, p) => [o, p]) =
      w.edges.map occurrenceIndex := by
    simp [code, Walk.edges, Walk.edgesOf, List.flatMap_map, List.map_flatMap]
  rw [flipped, he, labeling_flip _ _ hlen]
  rfl

/-- The finite binary-position endpoint of an encoded actual walk is exactly its original
mathematical endpoint, including the length-zero fallback. -/
theorem finish_eq (input : Input) (w : Walk input.body) :
    finish input (code w) = w.finish := by
  rcases w with ⟨r, s⟩
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rcases a with ⟨o, p⟩
    simp [finish, code, List.map_append, recordAt_index, Walk.finish,
      Walk.finishFrom_append, Walk.finishFrom, Occurrence.record]

private theorem walkPair_eq (input : Input) (g : List Bool) (w : Walk input.body)
    (hlen : input.labels.length = (incidenceList input.body).length) :
    walkPair input g (code w) =
      (EdgeInstance.findPair input.body (EdgeInstance.WalkMove Table.sem
        (labeling input.body g) (w.flip (labeling input.body input.labels)) w.finish)).map
        fun (o, p) => (o.record, p.record) := by
  unfold walkPair
  refine findPair_records_eq input.body _ _ fun o p => ?_
  have hf : (flipped input (code w)).length = (incidenceList input.body).length := by
    rw [flipped, length_flip, hlen]
  have hne : o.record ≠ p.record ↔ o ≠ p := Occurrence.record_injective.ne_iff
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, read_record, record_index,
    valid_eq, labeling_flip_pair _ o p hf, flipped_eq _ _ hlen, hne,
    show o.record.constraint = o.constraint.val from rfl,
    show p.record.constraint = p.constraint.val from rfl,
    show o.record.var = o.var from rfl, Fin.val_inj, finish_eq, EdgeInstance.WalkMove]
  tauto

private theorem walkStep_stopped (input : Input) (g : List Bool) (w : WalkCode) (n : ℕ) :
    (walkStep input g)^[n] (w, true) = (w, true) :=
  Function.iterate_fixed (by simp [walkStep]) n

private theorem buildWalk_iter (input : Input) (g : List Bool) (n : ℕ)
    (w : Walk input.body)
    (hlen : input.labels.length = (incidenceList input.body).length) :
    (let final := (walkStep input g)^[n] (code w, false)
      if final.2 then some final.1 else none) =
      (EdgeInstance.buildWalk Table.sem (labeling input.body input.labels)
        (labeling input.body g) n w).map code := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [walkStep, Bool.false_eq_true, ite_false, walkPair_eq _ _ _ hlen]
    cases hs : EdgeInstance.findPair input.body (EdgeInstance.WalkMove Table.sem
        (labeling input.body g) (w.flip (labeling input.body input.labels)) w.finish) with
    | none =>
      have hfixed : walkStep input g (code w, false) = (code w, false) := by
        simp [walkStep, walkPair_eq _ _ _ hlen, hs]
      simp [Function.iterate_fixed hfixed, EdgeInstance.buildWalk, hs]
    | some a =>
      rcases a with ⟨o, p⟩
      have he : (⟨(code w).start, (code w).steps ++
          [(occurrenceIndex o, occurrenceIndex p)]⟩ : WalkCode) = code (w.snoc o p) := by
        simp [code, Walk.snoc, List.map_append]
      simp only [Option.map_some, Option.elim_some, record_index, he, inconsistent_eq]
      rw [show p.record.var = p.var from rfl]
      by_cases hp : Inconsistent (labeling input.body input.labels) p.var
      · simp [hp, walkStep_stopped, EdgeInstance.buildWalk, hs]
      · simpa only [hp, decide_false, EdgeInstance.buildWalk, hs, ite_false] using
          ih (w.snoc o p)

private theorem findStart_eq (input : Input) (g : List Bool) :
    findStart input g =
      (EdgeInstance.findStart input.body (labeling input.body input.labels)
        (labeling input.body g) input.excluded).map Occurrence.record := by
  unfold findStart EdgeInstance.findStart
  rw [occurrences_eq_map_incidenceList, List.find?_map]
  congr 2
  funext o
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (decide (o.var ≠ input.excluded) && inconsistent input.body input.labels o.var &&
    !inconsistent input.body g o.var = true) ↔ _
  simp [inconsistent_eq, and_assoc]

/-- Exact compilation of the mathematical two-phase routine, including its deterministic scan
order, both Hamming clocks and failure cases. Only the two exact buffer-width guards are needed. -/
theorem run_eq (input : Input)
    (hf : input.labels.length = (incidenceList input.body).length)
    (hg : input.comparison.length = (incidenceList input.body).length) :
    run input = (EdgeInstance.augmentingWalk Table.sem
      (labeling input.body input.labels) (labeling input.body input.comparison)
      input.excluded).map code := by
  have hr := repair_iter input (distance input.labels input.comparison)
    input.comparison 0 hg
  have hlength : (repair input).1.length = (incidenceList input.body).length :=
    (repair_length input (distance input.labels input.comparison)
      (input.comparison, 0)).trans hg
  have he : labeling input.body (repair input).1 =
      (EdgeInstance.repair Table.sem (labeling input.body input.labels)
        (hammingDist (labeling input.body input.labels)
          (labeling input.body input.comparison)) (labeling input.body input.comparison)).1 := by
    simpa only [repair, distance_eq _ _ hf hg] using hr.1
  simp only [run, occurrences_eq_map_incidenceList, List.length_map, hf, hg, and_self, ite_true,
    findStart_eq, EdgeInstance.augmentingWalk, ← he]
  cases hs : EdgeInstance.findStart input.body (labeling input.body input.labels)
      (labeling input.body (repair input).1) input.excluded with
  | none => rfl
  | some o =>
    simp only [Option.map_some]
    simp only [Option.elim_some]
    unfold buildWalk
    rw [distance_eq _ _ hf hlength]
    exact buildWalk_iter input _ _ ⟨o.var, []⟩ hf

/-- A valid improving comparison yields an actual augmenting walk, decoded into the existing
model. The start alone avoids the excluded variable; the exchange bound is the original one. -/
theorem run_spec (input : Input)
    (hfwidth : input.labels.length = (incidenceList input.body).length)
    (hgwidth : input.comparison.length = (incidenceList input.body).length)
    (hedge : EdgeInstance input.body) (heven : EdgeInstance.EvenConstraints Table.sem input.body)
    (hf : ValidLabeling Table.sem (labeling input.body input.labels))
    (hg : ValidLabeling Table.sem (labeling input.body input.comparison))
    (hlt : (defects (labeling input.body input.comparison)).card <
      (defects (labeling input.body input.labels)).card) :
    ∃ w : Walk input.body, run input = some (code w) ∧ decode input.body (code w) = some w ∧
      w.IsAugmenting Table.sem (labeling input.body input.labels) ∧
      w.start ≠ input.excluded ∧
      2 * ((repair input).2 + w.steps.length) ≤
        hammingDist (labeling input.body input.labels) (labeling input.body input.comparison) := by
  obtain ⟨w, hw, ha, hx, hb⟩ := hedge.augmentingWalk_spec heven hf hg hlt input.excluded
  refine ⟨w, ?_, decode_code w, ha, hx, ?_⟩
  · rw [run_eq input hfwidth hgwidth, hw, Option.map_some]
  · have hk : (repair input).2 =
        (EdgeInstance.repair Table.sem (labeling input.body input.labels)
          (hammingDist (labeling input.body input.labels) (labeling input.body input.comparison))
          (labeling input.body input.comparison)).2 := by
      simpa only [repair, Nat.zero_add, distance_eq _ _ hfwidth hgwidth] using
        (repair_iter input (distance input.labels input.comparison) input.comparison 0 hgwidth).2
    simpa only [hk] using hb

/-- Repair flips bits without changing the comparison buffer's width, on every input. -/
theorem length_repair (input : Input) : (repair input).1.length = input.comparison.length :=
  repair_length input (distance input.labels input.comparison) (input.comparison, 0)

private theorem walk_length (input : Input) (g : List Bool) (n : ℕ) (s : WalkCode × Bool) :
    ((walkStep input g)^[n] s).1.steps.length ≤ s.1.steps.length + n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hb := ih (walkStep input g s)
    have hs : (walkStep input g s).1.steps.length ≤ s.1.steps.length + 1 := by
      unfold walkStep
      split
      · omega
      · cases walkPair input g s.1 <;> simp
    omega

/-- Every successful output has at most the original buffer's length in steps, independently
of semantic validity. With the width guard this is the actual occurrence count. -/
theorem run_steps_length_le (input : Input) {w : WalkCode} (hw : run input = some w) :
    w.steps.length ≤ input.labels.length := by
  unfold run at hw
  split at hw
  · cases ho : findStart input (repair input).1 with
    | none => simp only [ho, Option.elim_none] at hw; cases hw
    | some o =>
      rcases o with ⟨_, _, vertex⟩
      simp only [ho, Option.elim_some] at hw
      unfold buildWalk at hw
      dsimp only at hw
      split at hw
      · obtain rfl := Option.some.inj hw
        have hb := walk_length input (repair input).1
          (distance input.labels (repair input).1) (⟨vertex, []⟩, false)
        have hc : distance input.labels (repair input).1 ≤ input.labels.length :=
          List.countP_le_length.trans (by simp)
        exact (by simpa using hb : _ ≤ distance input.labels (repair input).1).trans hc
      · cases hw
  · cases hw

/-- The width guard rejects either short or long original/comparison buffers. -/
theorem run_eq_none_of_length (input : Input)
    (h : input.labels.length ≠ (incidenceList input.body).length ∨
      input.comparison.length ≠ (incidenceList input.body).length) : run input = none := by
  simp only [run, occurrences_eq_map_incidenceList, List.length_map]
  split
  · exact (h.elim (fun hn => hn ‹_ ∧ _›.1) (fun hn => hn ‹_ ∧ _›.2)).elim
  · rfl

end Cslib.Complexity.CSP.EdgeAugmenting
