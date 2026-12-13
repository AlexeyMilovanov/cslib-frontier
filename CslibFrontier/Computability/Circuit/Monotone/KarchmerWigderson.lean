/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Monotone.Formula
import CslibFrontier.Computability.Circuit.Formula.Composition

/-!
# The monotone Karchmer–Wigderson theorem

In the *monotone Karchmer–Wigderson game* of a Boolean function `f`, Alice holds an input `x` with
`f x = 1`, Bob holds an input `y` with `f y = 0`, and they must find a bit that is one in `x` and
zero in `y` (`Communication.ExceedsAt`). **Karchmer and Wigderson** showed that the least depth of
a monotone formula for `f`, with constants free, is the communication complexity of this game
(`Monotone.eformulaDepth_eq_ecomplexity`) [KarchmerWigderson1990], [Jukna, Section 3.3][Jukna2012],
[Kushilevitz and Nisan, Chapter 10][KushilevitzNisan1997]. Both are finite exactly when `f` is
monotone (`Monotone.eformulaDepth_ne_top_iff`): when `x ≤ y`, no bit is one in `x` and zero in `y`.

The two translations follow the proof of the non-monotone theorem
(`Boolean.formulaDepth_eq_ecomplexity`), and are named in parallel with it. A monotone formula
gives a protocol (`Formula.monotoneKWProtocol`) on the pairs where it is true on Alice's input and
false on Bob's: at an AND gate Bob says which argument is false on his input, at an OR gate Alice
says which argument is true on hers, and an input leaf names its bit, which is then one in `x` and
zero in `y`. Conversely a protocol gives a monotone formula (`Protocol.monotoneKWFormula`), with an
OR at each of Alice's nodes, an AND at each of Bob's, and at each leaf the input it names, which is
true on the inputs of Alice and false on those of Bob that reach it.

## Main definitions

* `Cslib.Circuits.Formula.monotoneKWProtocol`: the protocol of a monotone formula.
* `Cslib.Communication.Protocol.monotoneKWFormula`: the monotone formula of a protocol.

## Main results

* `Cslib.Circuits.Monotone.exists_kwProtocol_of_computes`,
  `Cslib.Circuits.Monotone.exists_formula_of_solves`: a monotone formula gives a protocol for the
  monotone game of no greater depth, and conversely.
* `Cslib.Circuits.Monotone.eformulaDepth_eq_ecomplexity`: the monotone Karchmer–Wigderson theorem.
* `Cslib.Circuits.ecomplexity_kw_le_of_projection`,
  `Cslib.Circuits.Monotone.eformulaDepth_le_of_projection`: monotone coordinate-projection
  transfers for Karchmer–Wigderson complexity and formula depth.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

@[expose] public section

open Cslib.Communication

variable {n : ℕ}

/-! ### The protocol of a formula -/

namespace Cslib.Circuits.Formula

open Cslib.Circuits.Monotone

variable [NeZero n]

/-- The protocol of a monotone formula for the monotone Karchmer–Wigderson game. At an AND gate,
Bob sends the value of the first argument on his input, and the protocol continues with the first
argument if it is false there and with the second otherwise; at an OR gate, Alice sends the value
of the first argument on her input, and the protocol continues with the first argument if it is
true there and with the second otherwise; an input leaf names its bit. Constant subformulas, which
the protocol never reaches when the formula is true on Alice's input and false on Bob's, output
the bit `0`. -/
def monotoneKWProtocol : Formula Monotone.signature n → KWProtocol (Fin n)
  | .input i => .output i
  | .gate op args =>
    match op, args with
    | .const _, _ => .output 0
    | .and, args =>
      .bob (fun y => (args 0).eval interpretation y) (args 0).monotoneKWProtocol
        (args 1).monotoneKWProtocol
    | .or, args =>
      .alice (fun x => (args 0).eval interpretation x) (args 1).monotoneKWProtocol
        (args 0).monotoneKWProtocol

/-- The protocol of a monotone formula finds a bit that is one in Alice's input and zero in Bob's,
when the formula is true on Alice's input and false on Bob's. -/
theorem exceedsAt_run_monotoneKWProtocol (F : Formula Monotone.signature n)
    {x y : BitString n}
    (hx : F.eval interpretation x = true) (hy : F.eval interpretation y = false) :
    ExceedsAt x y (F.monotoneKWProtocol.run x y) := by
  induction F with
  | input => exact ⟨hx, hy⟩
  | gate op args ih =>
    cases op with
    | const => exact absurd (hx.symm.trans hy) (by simp)
    | and =>
      simp only [Formula.eval_gate, interpretation_and, Bool.and_eq_true,
        Bool.and_eq_false_iff] at hx hy
      cases h : (args 0).eval interpretation y
      · simpa [monotoneKWProtocol, h] using ih 0 hx.1 h
      · simpa [monotoneKWProtocol, h] using ih 1 hx.2 (hy.resolve_left (by simp [h]))
    | or =>
      simp only [Formula.eval_gate, interpretation_or, Bool.or_eq_true,
        Bool.or_eq_false_iff] at hx hy
      cases h : (args 0).eval interpretation x
      · simpa [monotoneKWProtocol, h] using ih 1 (hx.resolve_left (by simp [h])) hy.2
      · simpa [monotoneKWProtocol, h] using ih 0 h hy.1

/-- The protocol of a monotone formula sends at most as many bits as the formula has AND and OR
gates on a path. -/
theorem depth_monotoneKWProtocol_le (F : Formula Monotone.signature n) :
    F.monotoneKWProtocol.depth ≤ F.depthWith binaryCost := by
  induction F with
  | input => simp [monotoneKWProtocol]
  | gate op args ih =>
    have hle (j) := (ih j).trans (Finset.le_sup (f := fun j => (args j).depthWith binaryCost)
      (Finset.mem_univ j))
    cases op with
    | const => simp [monotoneKWProtocol]
    | and =>
      simp only [monotoneKWProtocol, Protocol.depth_bob, Formula.depthWith_gate, binaryCost_and]
      exact Nat.add_le_add_right (max_le (hle 0) (hle 1)) 1
    | or =>
      simp only [monotoneKWProtocol, Protocol.depth_alice, Formula.depthWith_gate, binaryCost_or]
      exact Nat.add_le_add_right (max_le (hle 1) (hle 0)) 1

end Cslib.Circuits.Formula

/-! ### The formula of a protocol -/

namespace Cslib.Communication.Protocol

open Cslib.Circuits Cslib.Circuits.Monotone

open Classical in
/-- The monotone formula of a protocol for the monotone Karchmer–Wigderson game on `A × B`: an OR
at each of Alice's nodes, an AND at each of Bob's, and at each leaf the input it names, or a
constant if one side is empty. -/
noncomputable def monotoneKWFormula : KWProtocol (Fin n) → Set (BitString n) →
    Set (BitString n) → Formula Monotone.signature n
  | .output i, A, B =>
    if A = ∅ then const false
    else if B = ∅ then const true
    else .input i
  | .alice send p₀ p₁, A, B =>
    or (p₀.monotoneKWFormula {x ∈ A | send x = false} B)
      (p₁.monotoneKWFormula {x ∈ A | send x = true} B)
  | .bob send p₀ p₁, A, B =>
    and (p₀.monotoneKWFormula A {y ∈ B | send y = false})
      (p₁.monotoneKWFormula A {y ∈ B | send y = true})

/-- The formula of a protocol solving the monotone Karchmer–Wigderson game on `A × B` is true on
`A` and false on `B`. -/
private theorem eval_monotoneKWFormula (p : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hp : p.Solves ExceedsAt A B) :
    (∀ x ∈ A, (p.monotoneKWFormula A B).eval interpretation x = true) ∧
      ∀ y ∈ B, (p.monotoneKWFormula A B).eval interpretation y = false := by
  induction p generalizing A B with
  | output i =>
    by_cases hA : A = ∅
    · simp [monotoneKWFormula, hA]
    by_cases hB : B = ∅
    · simp [monotoneKWFormula, hA, hB]
    obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.1 hA
    obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.1 hB
    simp only [monotoneKWFormula, hA, hB, ↓reduceIte, Formula.eval_input]
    exact ⟨fun x hx => (hp x hx y₀ hy₀).1, fun y hy => (hp x₀ hx₀ y hy).2⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (A := {x ∈ A | send x = false}) fun _ hx _ hy => by
      simpa [hx.2] using hp _ hx.1 _ hy
    have h₁ := ih₁ (A := {x ∈ A | send x = true}) fun _ hx _ hy => by
      simpa [hx.2] using hp _ hx.1 _ hy
    refine ⟨fun x hx => ?_, fun y hy => by simp [monotoneKWFormula, h₀.2 y hy, h₁.2 y hy]⟩
    cases h : send x <;> [simp [monotoneKWFormula, h₀.1 x ⟨hx, h⟩];
      simp [monotoneKWFormula, h₁.1 x ⟨hx, h⟩]]
  | bob send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (B := {y ∈ B | send y = false}) fun _ hx _ hy => by
      simpa [hy.2] using hp _ hx _ hy.1
    have h₁ := ih₁ (B := {y ∈ B | send y = true}) fun _ hx _ hy => by
      simpa [hy.2] using hp _ hx _ hy.1
    refine ⟨fun x hx => by simp [monotoneKWFormula, h₀.1 x hx, h₁.1 x hx], fun y hy => ?_⟩
    cases h : send y <;> [simp [monotoneKWFormula, h₀.2 y ⟨hy, h⟩];
      simp [monotoneKWFormula, h₁.2 y ⟨hy, h⟩]]

/-- The formula of a protocol solving the monotone Karchmer–Wigderson game on `A × B` is true on
`A`. -/
theorem eval_monotoneKWFormula_of_mem_left {p : KWProtocol (Fin n)} {A B : Set (BitString n)}
    (hp : p.Solves ExceedsAt A B) {x : BitString n} (hx : x ∈ A) :
    (p.monotoneKWFormula A B).eval interpretation x = true :=
  (eval_monotoneKWFormula p hp).1 x hx

/-- The formula of a protocol solving the monotone Karchmer–Wigderson game on `A × B` is false on
`B`. -/
theorem eval_monotoneKWFormula_of_mem_right {p : KWProtocol (Fin n)} {A B : Set (BitString n)}
    (hp : p.Solves ExceedsAt A B) {y : BitString n} (hy : y ∈ B) :
    (p.monotoneKWFormula A B).eval interpretation y = false :=
  (eval_monotoneKWFormula p hp).2 y hy

/-- The formula of a protocol has as many AND and OR gates on a path as the protocol sends
bits. -/
theorem depthWith_monotoneKWFormula_le (p : KWProtocol (Fin n)) (A B : Set (BitString n)) :
    (p.monotoneKWFormula A B).depthWith binaryCost ≤ p.depth := by
  induction p generalizing A B with
  | output =>
    unfold monotoneKWFormula
    split_ifs <;> simp
  | alice _ _ _ ih₀ ih₁ =>
    rw [monotoneKWFormula, depthWith_or, binaryCost_or, depth_alice]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1
  | bob _ _ _ ih₀ ih₁ =>
    rw [monotoneKWFormula, depthWith_and, binaryCost_and, depth_bob]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1

end Cslib.Communication.Protocol

/-! ### The monotone Karchmer–Wigderson theorem -/

namespace Cslib.Circuits.Monotone

variable {f : BooleanFunction n}

/-- A monotone formula computing `f` gives a protocol for its monotone Karchmer–Wigderson game,
with at most as many bits as the formula has AND and OR gates on a path. -/
theorem exists_kwProtocol_of_computes [NeZero n] {F : Formula signature n}
    (hF : F.Computes interpretation f) :
    ∃ p : KWProtocol (Fin n), p.Solves ExceedsAt {x | f x = true} {y | f y = false} ∧
      p.depth ≤ F.depthWith binaryCost :=
  ⟨F.monotoneKWProtocol, fun x hx y hy =>
    F.exceedsAt_run_monotoneKWProtocol ((hF x).trans hx) ((hF y).trans hy),
    F.depth_monotoneKWProtocol_le⟩

/-- A protocol for the monotone Karchmer–Wigderson game of `f` gives a monotone formula computing
`f`, with at most as many AND and OR gates on a path as the protocol sends bits. -/
theorem exists_formula_of_solves {p : KWProtocol (Fin n)}
    (hp : p.Solves ExceedsAt {x | f x = true} {y | f y = false}) :
    ∃ F : Formula signature n, F.Computes interpretation f ∧ F.depthWith binaryCost ≤ p.depth :=
  ⟨p.monotoneKWFormula {x | f x = true} {y | f y = false}, fun x => by
    cases h : f x
    exacts [Protocol.eval_monotoneKWFormula_of_mem_right hp h,
      Protocol.eval_monotoneKWFormula_of_mem_left hp h],
    p.depthWith_monotoneKWFormula_le _ _⟩

/-- **The monotone Karchmer–Wigderson theorem.** The least depth of a monotone formula for a
function of at least one bit, with constants free, is the communication complexity of its monotone
Karchmer–Wigderson game; in particular both are `⊤` when no monotone formula computes it. -/
theorem eformulaDepth_eq_ecomplexity [NeZero n] (f : BooleanFunction n) :
    eformulaDepth f = Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} :=
  le_antisymm
    (Protocol.le_ecomplexity_iff.2 fun _ hp => let ⟨_, hF, hd⟩ := exists_formula_of_solves hp
      (Formula.minDepthWith_le hF).trans (by exact_mod_cast hd))
    (Formula.le_minDepthWith_iff.2 fun _ hF => let ⟨_, hp, hd⟩ := exists_kwProtocol_of_computes hF
      (Protocol.ecomplexity_le_depth hp).trans (by exact_mod_cast hd))

end Cslib.Circuits.Monotone

/-! ### Coordinate-projection transfers -/

namespace Cslib.Circuits

/-- Coordinate projection word: each output bit `j` reads either an input bit `x i` or a fixed
Boolean constant `b j`. -/
private def projWord {m N : ℕ} (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (x : BitString m) : BitString N :=
  fun j => match π j with
    | some i => x i
    | none => b j

/-- Pulling a monotone Karchmer–Wigderson protocol back along a coordinate projection. -/
private def pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) : KWProtocol (Fin N) → KWProtocol (Fin m)
  | .output j => .output (match π j with | some i => i | none => 0)
  | .alice msg l r =>
    .alice (fun x => msg (projWord π b x)) (pullbackKWProtocol π b l) (pullbackKWProtocol π b r)
  | .bob msg l r =>
    .bob (fun y => msg (projWord π b y)) (pullbackKWProtocol π b l) (pullbackKWProtocol π b r)

private theorem depth_pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) (p : KWProtocol (Fin N)) :
    (pullbackKWProtocol π b p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ihl ihr => simp [pullbackKWProtocol, Protocol.depth, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [pullbackKWProtocol, Protocol.depth, ihl, ihr]

private theorem run_pullbackKWProtocol {m N : ℕ} [NeZero m] (π : Fin N → Option (Fin m))
    (b : Fin N → Bool) (p : KWProtocol (Fin N)) (x y : BitString m) :
    (pullbackKWProtocol π b p).run x y =
      match π (p.run (projWord π b x) (projWord π b y)) with
      | some i => i
      | none => 0 := by
  induction p with
  | output _ => rfl
  | alice msg l r ihl ihr =>
    simp only [pullbackKWProtocol, Protocol.run]
    cases msg (projWord π b x) <;> [exact ihl; exact ihr]
  | bob msg l r ihl ihr =>
    simp only [pullbackKWProtocol, Protocol.run]
    cases msg (projWord π b y) <;> [exact ihl; exact ihr]

/-- **Monotone Karchmer–Wigderson projection transfer:** if `f` is obtained from `g` by fixing
some input coordinates to constants and renaming/duplicating the rest, then the monotone
Karchmer–Wigderson complexity of `f` is at most that of `g`. -/
theorem ecomplexity_kw_le_of_projection {m N : ℕ} [NeZero m]
    {f : BooleanFunction m} {g : BooleanFunction N}
    (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (hproj : ∀ x, g (fun j => match π j with | some i => x i | none => b j) = f x) :
    Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} ≤
      Protocol.ecomplexity ExceedsAt {x | g x = true} {y | g y = false} := by
  cases hc : Protocol.ecomplexity ExceedsAt {x | g x = true} {y | g y = false}
      using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    obtain ⟨p, hp, hpc⟩ := Protocol.ecomplexity_le_iff.mp hc.le
    refine (Protocol.ecomplexity_le_depth (p := pullbackKWProtocol π b p) ?_).trans ?_
    · intro x hx y hy
      have hx' : g (projWord π b x) = true := (hproj x).trans hx
      have hy' : g (projWord π b y) = false := (hproj y).trans hy
      have hrun := hp (projWord π b x) hx' (projWord π b y) hy'
      rw [run_pullbackKWProtocol]
      rcases hπ : π (p.run (projWord π b x) (projWord π b y)) with _ | i
      · rcases hrun with ⟨h1, h2⟩
        simp only [projWord, hπ] at h1 h2
        exact absurd (h1.symm.trans h2) (by decide)
      · rcases hrun with ⟨h1, h2⟩
        simp only [projWord, hπ] at h1 h2
        exact ⟨h1, h2⟩
    · rw [depth_pullbackKWProtocol]
      exact_mod_cast hpc

/-- **Monotone formula depth projection transfer:** if `f` is a monotone projection of `g`, then
`eformulaDepth f ≤ eformulaDepth g`. -/
theorem Monotone.eformulaDepth_le_of_projection {m N : ℕ}
    {f : BooleanFunction m} {g : BooleanFunction N}
    (π : Fin N → Option (Fin m)) (b : Fin N → Bool)
    (hproj : ∀ x, g (fun j => match π j with | some i => x i | none => b j) = f x) :
    Monotone.eformulaDepth f ≤ Monotone.eformulaDepth g := by
  rw [Monotone.eformulaDepth, Formula.minDepthWith]
  refine le_iInf fun ⟨F, hFg⟩ => ?_
  let s : Fin N → Formula Monotone.signature m := fun j =>
    match π j with
    | some i => .input i
    | none => Monotone.const (b j)
  have hcomp : (F.bind s).Computes Monotone.interpretation f := by
    intro x
    rw [Formula.eval_bind]
    have harg : (fun j => (s j).eval Monotone.interpretation x) =
        (fun j => match π j with | some i => x i | none => b j) := by
      funext j
      cases hπ : π j <;> simp [s, hπ]
    rw [harg, hFg]
    exact hproj x
  have hdepth : (F.bind s).depthWith Monotone.binaryCost ≤ F.depthWith Monotone.binaryCost :=
    Formula.depthWith_bind_le (c := 0) (fun j => by cases hπ : π j <;> simp [s, hπ]) F
  exact (Formula.minDepthWith_le hcomp).trans (by exact_mod_cast hdepth)

end Cslib.Circuits
