/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct

/-!
# Encoding binary counting machines for signed universal simulation

A fixed binary counting machine can be serialized as a signed universal description.
For each local view the description lists the actions in occurrence order, retaining
duplicates. The signed count is the sum of the terminal output signs on the native
machine's paths within the same step budget.

## Main definitions

* `Turing.MultiTapeTM.Universal.Signed.descCounting`: the finite description of a binary
  counting machine with the original order and multiplicity of each local action list.

## Main results

* `Turing.MultiTapeTM.Universal.Signed.valid_descCounting`: at most two occurrences at each
  local view suffice for a valid signed description.
* `Turing.MultiTapeTM.Universal.Signed.run_descCounting`: the framed description's signed
  count equals the difference between the two native counts for single-bit terminal outputs.
* `Turing.MultiTapeTM.Universal.Signed.count_accepting_descCounting` counts only positive
  terminal outputs on an arbitrary job input, without requiring a description prefix.

These are original simulation lemmas. The finite table is defined noncomputably.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Turing.SignedReplay

variable {k : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ) (M : MultiTapeCTM k Bool Q)

private abbrev View (k : ℕ) (Q : Type) := Q × Option Bool × (Fin k → Option Bool)

private def viewKey (v : View k Q) : Key :=
  let (q, i, w) := v
  key (e q) (i.map eBit) (Option.map eBit ∘ w)

private def viewActions (v : View k Q) : List Act :=
  let (q, i, w) := v
  (M.tr q i w Empty.elim).map fun a =>
    Act.ofAction ((MultiTapeMachine.Action.emptyOracleEquiv a).map e eBit)

/-- The signed description of a counting machine, with one table entry for each local
transition occurrence, keeping the order and multiplicity of the machine's choices. -/
noncomputable def descCounting : Desc :=
  ⟨k, e M.initial, (Finset.univ : Finset (View k Q)).toList.flatMap fun v =>
    (viewActions e M v).map (viewKey e v, ·)⟩

omit [Fintype Q] in
private theorem filter_view [DecidableEq Q] (xs : List (View k Q)) (hx : xs.Nodup) (v : View k Q) :
    actions ⟨k, e M.initial, xs.flatMap fun a =>
      (viewActions e M a).map (viewKey e a, ·)⟩ (viewKey e v) =
      if v ∈ xs then viewActions e M v else [] := by
  classical
  have hinj : Function.Injective (viewKey e (k := k)) := key_injective e eBit
  induction xs with
  | nil => simp [actions]
  | cons a xs ih =>
    have hf :
        ((viewActions e M a).map (viewKey e a, ·)).filter
          (fun ent => decide (ent.1 = viewKey e v)) =
          if a = v then (viewActions e M a).map (viewKey e a, ·) else [] := by
      by_cases h : a = v
      · subst a
        simp [List.filter_map, Function.comp_def]
      · have hne : viewKey e a ≠ viewKey e v := fun h' => h (hinj h')
        simp [List.filter_map, Function.comp_def, hne, h]
    simp only [actions, List.flatMap_cons, List.filter_append, List.map_append] at *
    rw [hf, ih (List.nodup_cons.mp hx).2]
    by_cases heq : a = v
    · subst a
      simp [(List.nodup_cons.mp hx).1]
    · simp [heq, Ne.symm heq]

private theorem actions_descCounting (v : View k Q) :
    actions (descCounting e M) (viewKey e v) = viewActions e M v := by
  classical
  unfold descCounting
  rw [filter_view e M _ (Finset.nodup_toList _) v, ite_eq_left (by simp)]

private theorem binarySymbol_map (b : Option Bool) : binarySymbol (b.map eBit) = true := by
  rcases b with _ | b
  · simp [binarySymbol]
  · cases b <;> decide

private theorem binarySymbol_write (b : Option (Option Bool)) :
    (b.map (Option.map eBit)).all binarySymbol = true := by
  cases b <;> simp [binarySymbol_map]

/-- At most two alternatives at each local view suffice for a valid signed description. -/
theorem valid_descCounting (h : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2) :
    valid (descCounting e M) := by
  unfold valid
  apply List.all_eq_true.mpr
  intro entry he
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨act, ha, rfl⟩ := List.mem_map.mp hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
  dsimp only
  rw [actions_descCounting e M v]
  obtain ⟨q, i, w⟩ := v
  simp only [descCounting, viewKey, key, Act.ofAction, Action.map, viewActions, List.length_ofFn,
    List.length_map, beq_self_eq_true, true_and, Bool.and_eq_true, decide_eq_true_eq,
    binarySymbol_map]
  refine ⟨⟨⟨?_, trivial⟩, ?_⟩, h q i w⟩
  · exact List.all_eq_true.mpr fun b hb => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb
      exact binarySymbol_map _
  · exact List.all_eq_true.mpr fun b hb => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb
      exact binarySymbol_write _

private def terminalSign {x : List Bool} (sign : SignType → SignType) (c : Cfg k Bool Q x) : ℤ :=
  if c.state.isNone then (sign (verdict (c.output.map eBit)) : ℤ) else 0

private def mapHalt (next : State → Move State) (sign : SignType → SignType) (s : State) :
    Move State :=
  match next s with
  | .halt a => .halt (sign a)
  | other => other

private theorem count_mapHalt_toCfg (sign : SignType → SignType) (hZero : sign .zero = .zero)
    (h : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2) {x : List Bool}
    (t : ℕ) (s : State) (c : Cfg k Bool Q x) (hs : s.cfg.WellShaped k (x.map eBit))
    (hc : s.cfg.toCfg k (x.map eBit) s.output = c.map e eBit) :
    count (mapHalt (move (descCounting e M) (x.map eBit)) sign) t s =
      ((M.runList t c).map (terminalSign sign)).sum := by
  have zeroInt : (sign (0 : SignType) : ℤ) = 0 :=
    congrArg (fun a : SignType => (a : ℤ)) hZero
  induction t generalizing s c
  all_goals
    have hstate : s.cfg.state = c.state.map e := congrArg Cfg.state hc
    have hout : s.output = c.output.map eBit := congrArg Cfg.output hc
    have hmatched (q : Q) (hq : c.state = some q) :
        actions (descCounting e M) (s.cfg.key (x.map eBit) (e q)) =
          (M.actions c).map (fun a => Act.ofAction (a.map e eBit)) := by
      rw [key_toCfg hs s.output, hc, Cfg.inputSymbol_map]
      exact (actions_descCounting e M (q, c.inputSymbol, c.workTapeSymbols)).trans
        (by simp [viewActions, MultiTapeCTM.actions, hq, List.map_map, Function.comp_def])
    have hstep (q : Q) (hq : c.state = some q) (a : Action k Bool Q) :
        let z := advance (x.map eBit) s (Act.ofAction (a.map e eBit))
        z.cfg.WellShaped k (x.map eBit) ∧
          z.cfg.toCfg k (x.map eBit) z.output = (a.apply c).map e eBit := by
      have he : s.cfg.state = some (e q) := hstate.trans (congrArg (Option.map e) hq)
      obtain ⟨hf, hw⟩ := toCfg_apply hs he s.output (a.map e eBit)
      exact ⟨hw, by
        simpa only [advance, Act.ofAction, hc, Action.apply_map] using hf⟩
  case zero =>
    rw [M.runList_zero]
    cases hq : c.state with
    | none => simp [count, mapHalt, move, hstate, hq, terminalSign, hout]
    | some q =>
      simp only [count, mapHalt, move, hstate, hq, Option.map_some, hmatched q hq,
        List.map_singleton, List.sum_singleton, terminalSign, Option.isNone_some,
        Bool.false_eq_true,
        ite_false]
      rcases M.actions c with _ | ⟨a, _ | ⟨b, _ | ⟨u, us⟩⟩⟩ <;> first | rfl | exact zeroInt
  case succ t ih =>
    cases hq : c.state with
    | none =>
      rw [M.runList_halted hq]
      simp [count, mapHalt, move, hstate, hq, terminalSign, hout]
    | some q =>
      have hb : (M.actions c).length ≤ 2 := by
        simpa [MultiTapeCTM.actions, hq] using h q c.inputSymbol c.workTapeSymbols
      rw [M.runList_succ c t q hq]
      simp only [count, mapHalt, move, hstate, hq, Option.map_some, hmatched q hq]
      rcases hacts : M.actions c with _ | ⟨a, _ | ⟨b, _ | ⟨u, us⟩⟩⟩
      · exact zeroInt
      · simpa only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] using ih _ _ (hstep q hq a).1 (hstep q hq a).2
      · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_append, List.sum_append,
          ih _ _ (hstep q hq a).1 (hstep q hq a).2,
          ih _ _ (hstep q hq b).1 (hstep q hq b).2]
      · simp only [hacts, List.length_cons] at hb
        omega

private theorem count_mapHalt_initial (sign : SignType → SignType) (hZero : sign .zero = .zero)
    (h : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2) (t : ℕ) (x : List Bool) :
    let d := descCounting e M
    count (mapHalt (move d (x.map eBit)) sign) t (initial d) =
      (sign .pos : ℤ) * M.acceptCount t (M.initialConfig x).tapes +
      (sign .neg : ℤ) * M.branchCount (· == [false]) t (M.initialConfig x).tapes := by
  intro d
  obtain ⟨hc, hs⟩ := toCfg_init (d := d) (x := x.map eBit) (k := k) rfl
  have hcfg :
      (init d).toCfg k (x.map eBit) [] = ((M.initialConfig x).tapes).map e eBit := by
    rw [hc]
    exact (Cfg.map_init e eBit ..).symm
  rw [count_mapHalt_toCfg e M sign hZero h t (initial d) (M.initialConfig x).tapes hs hcfg]
  have hsign (out : List Bool) : (sign (verdict (out.map eBit)) : ℤ) =
      (if out = [true] then (sign .pos : ℤ) else 0) +
      (if out = [false] then (sign .neg : ℤ) else 0) := by
    change sign 0 = 0 at hZero
    rcases out with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [verdict, hZero]
    · cases a <;> simp [show eBit false = 0 from rfl, show eBit true = 1 from rfl, verdict]
    · simp [verdict, hZero]
  simp only [MultiTapeCTM.acceptCount, ← M.countP_runList]
  induction M.runList t (M.initialConfig x).tapes with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.cast_add, terminalSign,
      hsign, Bool.and_eq_true, beq_iff_eq, mul_add]
    cases a.state <;> by_cases hp : a.output = [true] <;>
      by_cases hn : a.output = [false] <;> simp [hp, hn] <;> omega

/-- Running the framed signed description preserves the difference of the two native counts
of terminal single-bit outputs at the same clock. Both machines read the entire framed input. -/
theorem run_descCounting (h : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2)
    (t : ℕ) (suffix : List Bool) :
    let d := descCounting e M
    let x := delimit (eDesc d) ++ suffix
    run t x =
      (M.acceptCount t (M.initialConfig x).tapes : ℤ) -
        (M.branchCount (· == [false]) t (M.initialConfig x).tapes : ℤ) := by
  dsimp only
  rw [run_frame_append _ _ (valid_descCounting e M h)]
  let x := delimit (eDesc (descCounting e M)) ++ suffix
  let d := descCounting e M
  have native := count_mapHalt_initial e M id rfl h t x
  have same : mapHalt (move d (x.map eBit)) id = move d (x.map eBit) := by
    funext z
    unfold mapHalt
    cases move d (x.map eBit) z <;> rfl
  change count (mapHalt (move d (x.map eBit)) id) t (initial d) = _ at native
  rw [same] at native
  rw [native]
  simp [x, sub_eq_add_neg]

private def acceptingSign : SignType → SignType
  | .pos => .pos
  | _ => .zero

/-- Positive acceptance of the signed description on an unframed job input equals the
native binary counting machine's positive accepting branch count at the same clock. -/
theorem count_accepting_descCounting (h : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2)
    (t : ℕ) (input : List Bool) :
    let d := descCounting e M
    count (PrivateBatch.accepting (move d (input.map eBit))) t (initial d) =
      (M.acceptCount t (M.initialConfig input).tapes : ℤ) := by
  intro d
  have native := count_mapHalt_initial e M acceptingSign rfl h t input
  have same : mapHalt (move d (input.map eBit)) acceptingSign =
      PrivateBatch.accepting (move d (input.map eBit)) := by
    funext z
    unfold mapHalt PrivateBatch.accepting
    cases move d (input.map eBit) z with
    | halt a => cases a <;> rfl
    | step | request => rfl
  change count (mapHalt (move d (input.map eBit)) acceptingSign) t (initial d) = _ at native
  rw [same] at native
  simpa [acceptingSign] using native

end Turing.MultiTapeTM.Universal.Signed
