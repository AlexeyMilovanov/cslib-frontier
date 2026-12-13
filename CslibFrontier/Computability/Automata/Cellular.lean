/-
Copyright (c) 2026 Henning Dieterichs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henning Dieterichs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# Language recognition by one-dimensional cellular automata

We specialize [GrandjeanPoupet2015, §2, Definitions 1–3] to the integer line with neighborhood
`{-1, 0, 1}`. All letters of a word of length `n` are present at round zero, in cells `0` through
`n - 1`. The other cells start in a quiescent state. All cells update simultaneously, and only
the state of cell `0` at the prescribed round determines acceptance.

Binary words ending in `true` illustrate why real time is `n - 1`. This language belongs
to `realTime Bool ∩ linearTime Bool`, but `n - 2` rounds do not suffice. After one round
the origin cannot distinguish `000` from `001`: the last bit is two cells away. A
radius-two rule could already read it.

## Main definitions

* `Cslib.Automata.CA.Recognizer`, with initial configuration `initial`, global update `step` and
  language `accepts` at a given observation schedule.
* `Cslib.Automata.CA.languagesAt`, `Cslib.Automata.CA.realTime` and `Cslib.Automata.CA.linearTime`:
  language classes for a prescribed number of rounds, in particular `n - 1` and `2 * n`.

## Main results

* `Cslib.Automata.CA.Recognizer.lightCone`: after `t` rounds, a cell depends only on the initial
  states within distance `t`.
* `Cslib.Automata.CA.isRegular_subset_realTime`: every regular language over a finite alphabet is
  recognizable in real time. See `Cellular.RegularSeparation` for strictness on nonempty
  alphabets.
* `Cslib.Automata.CA.realTime_subset_linearTime`: a two-round simulation with one round of memory
  converts the exact real-time clock to the exact linear-time clock.
* `Cslib.Automata.CA.endsWith_mem_languagesAt_iff`: over a nontrivial finite alphabet, testing the
  final letter is possible exactly when the observation allows at least `n - 1` rounds.

These are direct consequences of the model, not results attributed to the paper.

## References

* [A. Grandjean and V. Poupet, *Comparing 1D and 2D Real Time on Cellular Automata*,
  §2][GrandjeanPoupet2015]
-/

public section

namespace Cslib.Automata.CA

universe u

/-- A deterministic radius-one recognizer [GrandjeanPoupet2015, Definitions 1–2].
The embedding represents inclusion of the input alphabet in the finite state set.
The blank need not be distinct from the input letters. -/
structure Recognizer (α : Type u) where
  /-- States of a single cell. -/
  State : Type u
  /-- The same finite state set is used at every position and input length. -/
  [finite : Finite State]
  /-- Initial state of a cell carrying a letter. -/
  input : α ↪ State
  /-- Initial state outside the word. -/
  blank : State
  /-- New state as a function of the left, center and right states, in that order. -/
  rule : State → State → State → State
  /-- An all-blank neighborhood remains blank. -/
  quiescent : rule blank blank blank = blank
  /-- States in which the origin accepts. -/
  accept : Set State

attribute [instance] Recognizer.finite

variable {α : Type u}

namespace Recognizer

variable (A : Recognizer α)

/-- Place `w` starting at the origin, with blanks on both sides. -/
@[expose] def initial (w : List α) : ℤ → A.State
  | .ofNat i => w[i]?.elim A.blank A.input
  | .negSucc _ => A.blank

/-- One synchronous update of the entire line. -/
@[expose] def step (c : ℤ → A.State) (i : ℤ) : A.State :=
  A.rule (c (i - 1)) (c i) (c (i + 1))

/-- The language recognized by observing the origin after exactly `time w.length` updates. -/
def accepts (time : ℕ → ℕ) : Language α :=
  {w | A.step^[time w.length] (A.initial w) 0 ∈ A.accept}

/-- Membership is determined by the state at the origin, not by earlier visits to `accept`. -/
theorem mem_accepts {time : ℕ → ℕ} {w : List α} :
    w ∈ A.accepts time ↔ A.step^[time w.length] (A.initial w) 0 ∈ A.accept :=
  Iff.rfl

/-- On the empty input the whole line stays blank, regardless of the observation round. -/
@[simp] theorem nil_mem_accepts (time : ℕ → ℕ) : [] ∈ A.accepts time ↔ A.blank ∈ A.accept := by
  have empty : A.initial [] = fun _ => A.blank := by
    funext i
    cases i <;> rfl
  have fixed : A.step (fun _ => A.blank) = fun _ => A.blank := funext fun _ => A.quiescent
  rw [mem_accepts, empty, Function.iterate_fixed fixed]

/-- A signal can travel at most one cell per round. Agreement on the backward light cone's
base therefore suffices for agreement at its tip. -/
theorem lightCone {x y : ℤ → A.State} {t : ℕ} {i : ℤ}
    (agree : Set.EqOn x y (Set.Icc (i - t) (i + t))) :
    A.step^[t] x i = A.step^[t] y i := by
  induction t generalizing i with
  | zero => exact show x i = y i from agree (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step]
    congr 1 <;> apply ih <;> exact agree.mono (Set.Icc_subset_Icc (by omega) (by omega))

-- The two initial configurations agree everywhere except possibly at cell `w.length`.
-- Until that cell enters the origin's light cone, the answers must agree.
private theorem length_le_time_of_distinguishes_last {time : ℕ → ℕ} {w : List α} {a b : α}
    (ha : w ++ [a] ∈ A.accepts time) (hb : w ++ [b] ∉ A.accepts time) :
    w.length ≤ time (w.length + 1) := by
  by_contra! early
  have same : A.step^[time (w.length + 1)] (A.initial (w ++ [a])) 0 =
      A.step^[time (w.length + 1)] (A.initial (w ++ [b])) 0 := by
    apply A.lightCone
    rintro i ⟨_, hi⟩
    cases i with
    | negSucc => rfl
    | ofNat j =>
      rw [Int.ofNat_eq_natCast] at hi
      have hj : j < w.length := by omega
      simp only [initial, List.getElem?_append_left hj]
  apply hb
  simpa only [mem_accepts, List.length_append, List.length_singleton, same] using ha

end Recognizer

/-- Languages recognized by a single fixed machine per language, with `time n` synchronous
rounds on every input of length `n`. -/
@[expose] def languagesAt (α : Type u) (time : ℕ → ℕ) : Set (Language α) :=
  {L | ∃ A : Recognizer α, A.accepts time = L}

/-- Real time [GrandjeanPoupet2015, Definition 3]: `n - 1` rounds, zero for the empty word. -/
@[expose] def realTime (α : Type u) : Set (Language α) :=
  languagesAt α (fun n => n - 1)

/-- Linear time in the fixed `2n` convention of [GrandjeanPoupet2015, Definition 3]. -/
@[expose] def linearTime (α : Type u) : Set (Language α) :=
  languagesAt α (fun n => 2 * n)

/-! ## Changing the observation clock -/

private structure Buffer (σ : Type u) where
  previous : σ
  current : σ
  pending : σ

-- At even times `current` and `pending` agree. The next two updates therefore compute
-- the same successor twice, with no need for a global clock on the blank exterior.
private def halfSpeed (A : Recognizer α) : Recognizer α where
  State := Buffer A.State
  finite := Finite.of_injective (fun q => (q.previous, q.current, q.pending)) (by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simpa using h)
  input := ⟨fun a => ⟨A.input a, A.input a, A.input a⟩,
    fun _ _ h => A.input.injective (congrArg Buffer.current h)⟩
  blank := ⟨A.blank, A.blank, A.blank⟩
  rule l c r := ⟨c.current, c.pending, A.rule l.current c.current r.current⟩
  quiescent := by simp [A.quiescent]
  accept := {q | q.previous ∈ A.accept}

private theorem halfSpeed_even (A : Recognizer α) (w : List α) (t : ℕ) :
    (halfSpeed A).step^[2 * t] ((halfSpeed A).initial w) = fun i =>
      (⟨A.step^[t - 1] (A.initial w) i, A.step^[t] (A.initial w) i,
        A.step^[t] (A.initial w) i⟩ : Buffer A.State) := by
  induction t with
  | zero =>
    funext i
    cases i with
    | negSucc => rfl
    | ofNat i =>
      simp only [Nat.mul_zero, Nat.zero_sub, Function.iterate_zero_apply, Recognizer.initial]
      cases w[i]? <;> rfl
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * t), Function.iterate_add_apply, ih,
      Function.iterate_succ_apply' A.step]
    rfl

/-- At round `2 * n` the previous simulated configuration is the one from round `n - 1`.
This also works for the empty word, without assuming that accepting states are stable. -/
theorem realTime_subset_linearTime (α : Type u) : realTime α ⊆ linearTime α := by
  rintro _ ⟨A, rfl⟩
  refine ⟨halfSpeed A, ?_⟩
  ext w
  rw [Recognizer.mem_accepts, Recognizer.mem_accepts, halfSpeed_even]
  rfl

/-! ## Scanning a word with a DFA -/

variable [Finite α] {σ : Type u} [Finite σ]

-- The first track shifts one letter to the left per round. The second track reads each
-- arriving letter and keeps its state when the stream runs out.
private def scan (M : DFA α σ) : Recognizer α where
  State := Option α × σ
  input := ⟨fun a => (some a, M.step M.start a),
    fun _ _ h => Option.some.inj (congrArg Prod.fst h)⟩
  blank := (none, M.start)
  rule _ c r := (r.1, M.evalFrom c.2 r.1.toList)
  quiescent := rfl
  accept := {q | q.2 ∈ M.accept}

private theorem scan_state (M : DFA α σ) (w : List α) (t i : ℕ) :
    (scan M).step^[t] ((scan M).initial w) i =
      (w[i + t]?, M.eval ((w.drop i).take (t + 1))) := by
  induction t generalizing i with
  | zero =>
    rw [List.take_add_one, List.getElem?_drop]
    change w[i]?.elim (scan M).blank (scan M).input = _
    cases w[i]? <;> rfl
  | succ t ih =>
    rw [List.take_add_one, List.getElem?_drop, Function.iterate_succ_apply', Recognizer.step,
      ← Int.natCast_add_one, ih i, ih (i + 1), show i + 1 + t = i + (t + 1) by omega]
    simp only [DFA.eval, DFA.evalFrom_of_append]
    rfl

private theorem scan_accepts (M : DFA α σ) (time : ℕ → ℕ) (enough : ∀ n, n - 1 ≤ time n) :
    (scan M).accepts time = M.accepts := by
  ext w
  rw [Recognizer.mem_accepts, DFA.mem_accepts, ← Int.natCast_zero, scan_state, List.drop_zero,
    List.take_of_length_le (Nat.sub_le_iff_le_add.mp (enough w.length))]
  rfl

/-- Every regular language over a finite alphabet is recognizable in real time. The first
letter is processed at initialization, leaving only `n - 1` rounds for the rest. -/
theorem isRegular_subset_realTime (α : Type u) [Finite α] :
    {L : Language α | L.IsRegular} ⊆ realTime α := by
  intro L h
  obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.{u, u}.mp h
  exact ⟨scan M, scan_accepts M _ fun _ => le_rfl⟩

/-! ## Sharpness of the real-time bound -/

/-- Testing whether a word ends in `a` is possible iff `time n ≥ n - 1` at every length `n`.
By `Recognizer.lightCone`, reading too early at even one length hides the final letter.
Conversely, the DFA scan retains the last letter for any later observation.

Two distinct letters are necessary for the lower bound: on a singleton alphabet this
test only distinguishes empty from nonempty inputs. -/
theorem endsWith_mem_languagesAt_iff [Nontrivial α] (a : α) (time : ℕ → ℕ) :
    ({w | w.getLast? = some a} : Language α) ∈ languagesAt α time ↔
      ∀ n, n - 1 ≤ time n := by
  constructor
  · rintro ⟨A, hA⟩ (_ | n)
    · exact Nat.zero_le _
    · change n ≤ time (n + 1)
      obtain ⟨b, hb⟩ := exists_ne a
      let w := List.replicate n a
      have yes : w ++ [a] ∈ A.accepts time := by
        rw [hA]
        exact List.getLast?_concat
      have no : w ++ [b] ∉ A.accepts time := by
        rw [hA]
        change (w ++ [b]).getLast? ≠ some a
        simp [hb]
      simpa [w] using A.length_le_time_of_distinguishes_last yes no
  · intro enough
    let M : DFA α (Option α) := ⟨fun _ b => some b, none, {some a}⟩
    refine ⟨scan M, (scan_accepts M time enough).trans ?_⟩
    ext w
    rw [DFA.mem_accepts]
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, b, rfl⟩
    · rfl
    · rw [DFA.eval_append_singleton]
      change some b = some a ↔ (u ++ [b]).getLast? = some a
      simp

-- Check the binary example from the introduction at both standard clocks.
private example : ({w | w.getLast? = some true} : Language Bool) ∈
    realTime Bool ∩ linearTime Bool := by
  constructor
  · exact (endsWith_mem_languagesAt_iff true (fun n => n - 1)).mpr fun _ => le_rfl
  · exact (endsWith_mem_languagesAt_iff true (fun n => 2 * n)).mpr fun _ => by omega

-- At length three, this clock allows only one round to distinguish `000` from `001`.
private example : ({w | w.getLast? = some true} : Language Bool) ∉
    languagesAt Bool (fun n => n - 2) := by
  intro early
  exact Nat.not_succ_le_self 1 ((endsWith_mem_languagesAt_iff true _).mp early 3)

end Cslib.Automata.CA
