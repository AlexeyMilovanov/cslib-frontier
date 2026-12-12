/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SignedTropical.Defs
import CslibFrontier.Tactic.SumRing

/-!
# Standard signed-input tropical circuit transforms

Structural transformations on signed-input extended scalar tropical circuits:

1. **Input pullback / zero-padding (`mapInputsOpt`):** pulls inputs back along
   `f : Fin N → Option (Fin M)`, padding `none` with `0` (`pullOpt`), preserving all seven
   complexity parameters (`StatsEq`) and structural predicates. Also provides the canonical
   pullback `invOpt` for an injection `e : Fin M ↪ Fin N`.
2. **Negation involutions (`negateCircuit`, `negateCircuitNegInput`):** compute `-f(x)` and
   `-f(-x)` everywhere on `ℝ^N`, preserving `s_+` while swapping
   `(s_max, W_max, q_max) ↔ (s_min, W_min, q_min)` (`StatsSwapped`).
3. **Affine translation (`addAffineLeaf`):** computes `f(x) + ⟨a, x⟩ + b`, increasing `s_+` by `1`
   and preserving all other six complexity parameters.

## Main definitions

* `Cslib.Circuits.SignedTropical.pullOpt`, `Cslib.Circuits.SignedTropical.mapProgramOpt`,
  `Cslib.Circuits.SignedTropical.mapInputsOpt`, `Cslib.Circuits.SignedTropical.invOpt`
* `Cslib.Circuits.SignedTropical.negateCircuit`
* `Cslib.Circuits.SignedTropical.negateProgramNegInput`,
  `Cslib.Circuits.SignedTropical.negateCircuitNegInput`
* `Cslib.Circuits.SignedTropical.addAffineLeaf`

## Main results

* `Cslib.Circuits.SignedTropical.evalCircuit_mapInputsOpt`,
  `Cslib.Circuits.SignedTropical.mapInputsOpt_statsEq`,
  `Cslib.Circuits.SignedTropical.mapInputsOpt_statsLe`
* `Cslib.Circuits.SignedTropical.evalCircuit_negateCircuit`,
  `Cslib.Circuits.SignedTropical.negateCircuit_stats`
* `Cslib.Circuits.SignedTropical.evalCircuit_negateCircuitNegInput`,
  `Cslib.Circuits.SignedTropical.negateCircuitNegInput_stats`
* `Cslib.Circuits.SignedTropical.evalCircuit_addAffineLeaf`,
  `Cslib.Circuits.SignedTropical.addAffineLeaf_stats`

## Implementation notes

* `remapLineOpt` and `invOpt` are written as pure terms using `open Classical in` rather than
  tactic blocks.
* `addAffineLeaf` reuses upstream `Wire.castSucc` and `evalWire_castSucc` instead of defining a
  local wire-lifting helper.
* Both negation transforms share `SignedTropical.neg_sup'` and `SignedTropical.neg_inf'` for
  `max`/`min` duality.
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset

variable {N M g : ℕ}

/-! ### Input pullback and zero-padding (`mapInputsOpt`) -/

/-- Pull back a vector `y : Fin M → ℝ` along `f : Fin N → Option (Fin M)`, padding `none` with
`0`. -/
@[expose] def pullOpt (f : Fin N → Option (Fin M)) (y : Fin M → ℝ) : Fin N → ℝ :=
  fun k => match f k with
  | some i => y i
  | none => 0

private def remapWireOpt (f : Fin N → Option (Fin M)) :
    Wire N g → Wire M (g + 1)
  | .input k =>
    match f k with
    | some i => .input i
    | none => .gate ⟨0, Nat.succ_pos g⟩
  | .gate j => .gate j.succ

private noncomputable def remapLineOpt (f : Fin N → Option (Fin M))
    (l : Line (signature N) N g) : Line (signature M) M (g + 1) :=
  open Classical in
  match l with
  | ⟨.affine a b, _⟩ =>
    ⟨.affine (fun i => ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k) b, Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, fun i => remapWireOpt f (ws i)⟩
  | ⟨.add, ws⟩ => ⟨.add, fun i => remapWireOpt f (ws i)⟩
  | ⟨.max r, ws⟩ => ⟨.max r, fun i => remapWireOpt f (ws i)⟩
  | ⟨.min r, ws⟩ => ⟨.min r, fun i => remapWireOpt f (ws i)⟩

/-- Transform a program on `Fin N` into one on `Fin M` by pulling inputs back along
`f : Fin N → Option (Fin M)` (mapping `none` to `0`). Prepends a single zero affine leaf at gate
`0`, leaving all seven complexity parameters unchanged. -/
noncomputable def mapProgramOpt (f : Fin N → Option (Fin M)) :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature M) M (g + 1)
  | _, .empty => Program.empty.gate ⟨.affine 0 0, Fin.elim0⟩
  | _, .gate p l => (mapProgramOpt f p).gate (remapLineOpt f l)

/-- Circuit input pullback / zero-padding along `f : Fin N → Option (Fin M)`. -/
noncomputable def mapInputsOpt (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) : Circuit (signature M) M 1 where
  size := C.size + 1
  program := mapProgramOpt f C.program
  outputs _ := remapWireOpt f (C.outputs 0)

private theorem evalWire_mapProgramOpt_zero (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (y : Fin M → ℝ) :
    evalWire (mapProgramOpt f P) y (.gate ⟨0, Nat.succ_pos g⟩) = 0 := by
  induction P with
  | empty =>
    change evalWire (Program.empty.gate ⟨.affine 0 0, Fin.elim0⟩) y (.gate (Fin.last 0)) = 0
    rw [evalWire_gate_last]
    simp [interpretation]
  | @gate m p l ih =>
    have h0 : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) =
        (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc := rfl
    rw [mapProgramOpt, h0, evalWire_gate_castSucc]
    exact ih

private theorem evalWire_mapProgramOpt_input (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (y : Fin M → ℝ) (k : Fin N) :
    evalWire (mapProgramOpt f P) y (remapWireOpt f (.input k)) =
      evalWire P (pullOpt f y) (.input k) := by
  cases hf : f k with
  | none =>
    simp only [remapWireOpt, hf, evalWire_input, pullOpt]
    exact evalWire_mapProgramOpt_zero f P y
  | some i =>
    simp [remapWireOpt, hf, pullOpt]

private theorem evalWire_mapProgramOpt (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (y : Fin M → ℝ) (w : Wire N g) :
    evalWire (mapProgramOpt f P) y (remapWireOpt f w) = evalWire P (pullOpt f y) w := by
  classical
  induction P with
  | empty =>
    cases w with
    | input k => exact evalWire_mapProgramOpt_input f .empty y k
    | gate j => exact j.elim0
  | @gate m p l ih =>
    cases w with
    | input k => exact evalWire_mapProgramOpt_input f (p.gate l) y k
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · -- New gate: group affine linear coefficients by fiber `f k = some i`.
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [remapWireOpt, hlast, mapProgramOpt, evalWire_gate_last]
        rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          simp only [remapLineOpt, interpretation, add_left_inj]
          have h1 : ∑ i : Fin M,
              (∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k) * y i =
              ∑ i : Fin M, ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k * y i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
          rw [h1]
          symm
          calc ∑ k : Fin N, a k * pullOpt f y k
              = ∑ k ∈ Finset.univ.filter (fun k => (f k).isSome), a k * pullOpt f y k := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
                cases hfk : f k with
                | none => simp [pullOpt, hfk]
                | some i =>
                  exfalso
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfk]⟩)
            _ = ∑ i : Fin M, ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k * y i := by
                rw [Finset.sum_filter]
                have hsum : ∀ k : Fin N,
                    (if (f k).isSome then a k * pullOpt f y k else 0) =
                      ∑ i : Fin M, if f k = some i then a k * y i else 0 := by
                  intro k
                  cases hfk : f k with
                  | none => simp
                  | some i =>
                    simp only [Option.isSome_some, ↓reduceIte, pullOpt, hfk, Option.some.injEq]
                    rw [Finset.sum_eq_single i]
                    · simp
                    · intro j _ hji
                      simp [Ne.symm hji]
                    · intro h
                      exact absurd (Finset.mem_univ i) h
                simp_rw [hsum, Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
                exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
        | scale c hc =>
          simp only [remapLineOpt, interpretation]
          exact congrArg (c * ·) (ih (ws 0))
        | add =>
          simp only [remapLineOpt, interpretation]
          rw [ih (ws 0), ih (ws 1)]
        | max r =>
          simp only [remapLineOpt, interpretation]
          exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)
        | min r =>
          simp only [remapLineOpt, interpretation]
          exact Finset.inf'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)
      · -- Earlier gate: commutes with `castSucc`.
        have hs : j'.castSucc.succ = j'.succ.castSucc := rfl
        simp only [remapWireOpt, hs, mapProgramOpt, evalWire_gate_castSucc]
        exact ih (.gate j')

theorem evalCircuit_mapInputsOpt (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (y : Fin M → ℝ) :
    evalCircuit (mapInputsOpt f C) y = evalCircuit C (pullOpt f y) :=
  evalWire_mapProgramOpt f C.program y (C.outputs 0)

theorem mapProgramOpt_isBiasFree (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsBiasFree P) :
    IsBiasFree (mapProgramOpt f P) := by
  induction P with
  | empty => exact ⟨trivial, rfl⟩
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := h
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine _ _ => exact hl
    | scale _ _ | add | max _ | min _ => trivial

theorem mapProgramOpt_isNoZeroScale (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsNoZeroScale P) :
    IsNoZeroScale (mapProgramOpt f P) := by
  induction P with
  | empty => exact ⟨trivial, trivial⟩
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := h
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | scale _ _ => exact hl
    | affine _ _ | add | max _ | min _ => trivial

theorem mapProgramOpt_isMonotoneSingleVar (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsMonotoneSingleVar P)
    (hinj : ∀ k₁ k₂ i, f k₁ = some i → f k₂ = some i → k₁ = k₂) :
    IsMonotoneSingleVar (mapProgramOpt f P) := by
  classical
  induction P with
  | empty => exact ⟨trivial, Or.inl rfl⟩
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := h
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine a b =>
      simp only [remapLineOpt, Op.IsMonotoneSingleVar]
      rcases hl with rfl | ⟨k₀, rfl⟩
      · left
        funext i
        exact Finset.sum_const_zero
      · cases hfk : f k₀ with
        | none =>
          -- `k₀` is dropped by `f`, so the pulled-back linear part vanishes identically.
          left
          funext i
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : k ≠ k₀ := by
            intro heq
            subst heq
            have hfk' : f k = some i := (Finset.mem_filter.mp hk).2
            rw [hfk] at hfk'
            exact Option.some_ne_none i hfk'.symm
          exact ite_eq_right hne
        | some i₀ =>
          -- By injectivity on fibers, only `i = i₀` collects the unit weight `1`.
          right
          refine ⟨i₀, ?_⟩
          funext i
          by_cases hi : i = i₀
          · subst hi
            have hfset : Finset.univ.filter (fun k : Fin N => f k = some i) = {k₀} := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hk => hinj k k₀ i hk hfk, fun hk => hk ▸ hfk⟩
            simp [hfset]
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hne : k ≠ k₀ := by
              intro heq
              subst heq
              have hfk' : f k = some i := (Finset.mem_filter.mp hk).2
              rw [hfk] at hfk'
              exact hi (Option.some.inj hfk'.symm)
            exact ite_eq_right hne
    | scale _ _ | add | max _ | min _ => trivial

theorem mapInputsOpt_statsEq (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) :
    StatsEq (mapInputsOpt f C) C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (mapProgramOpt f P) = addGates P ∧
      maxGates (mapProgramOpt f P) = maxGates P ∧
      maxWires (mapProgramOpt f P) = maxWires P ∧
      minGates (mapProgramOpt f P) = minGates P ∧
      minWires (mapProgramOpt f P) = minWires P ∧
      minFanInProd (mapProgramOpt f P) = minFanInProd P ∧
      maxFanInProd (mapProgramOpt f P) = maxFanInProd P by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h C.program
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  intro g P
  induction P with
  | empty => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | gate p l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    rcases l with ⟨op, ws⟩
    cases op <;> exact ⟨congrArg (· + _) h1, congrArg (· + _) h2, congrArg (· + _) h3,
      congrArg (· + _) h4, congrArg (· + _) h5, congrArg (· * _) h6, congrArg (· * _) h7⟩

theorem mapInputsOpt_isBiasFree (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsBiasFree C.program) :
    IsBiasFree (mapInputsOpt f C).program :=
  mapProgramOpt_isBiasFree f C.program h

theorem mapInputsOpt_isNoZeroScale (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsNoZeroScale C.program) :
    IsNoZeroScale (mapInputsOpt f C).program :=
  mapProgramOpt_isNoZeroScale f C.program h

theorem mapInputsOpt_isMonotoneSingleVar (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsMonotoneSingleVar C.program)
    (hinj : ∀ k₁ k₂ i, f k₁ = some i → f k₂ = some i → k₁ = k₂) :
    IsMonotoneSingleVar (mapInputsOpt f C).program :=
  mapProgramOpt_isMonotoneSingleVar f C.program h hinj

theorem mapInputsOpt_statsLe (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) : StatsLe (mapInputsOpt f C) C :=
  (mapInputsOpt_statsEq f C).toStatsLe

/-- Pullback option map associated with an injection `e : Fin M ↪ Fin N`. -/
@[expose] noncomputable def invOpt (e : Fin M ↪ Fin N) : Fin N → Option (Fin M) :=
  Function.extend e some (fun _ => none)

theorem pullOpt_invOpt_apply (e : Fin M ↪ Fin N) (y : Fin M → ℝ) (i : Fin M) :
    pullOpt (invOpt e) y (e i) = y i := by
  simp [pullOpt, invOpt, e.injective.extend_apply]

theorem pullOpt_invOpt_eq_zero (e : Fin M ↪ Fin N) (y : Fin M → ℝ) {k : Fin N}
    (hk : ∀ i : Fin M, e i ≠ k) :
    pullOpt (invOpt e) y k = 0 := by
  have hnot : k ∉ Set.range e := fun ⟨i, hi⟩ => hk i hi
  simp [pullOpt, invOpt, Function.extend_apply' _ _ _ hnot]

theorem invOpt_inj (e : Fin M ↪ Fin N) :
    ∀ k₁ k₂ i, invOpt e k₁ = some i → invOpt e k₂ = some i → k₁ = k₂ := by
  intro k₁ k₂ i h₁ h₂
  have hget : ∀ k, invOpt e k = some i → e i = k := by
    intro k hk
    by_cases hex : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hex
      rw [invOpt, e.injective.extend_apply] at hk
      exact congrArg e (Option.some.inj hk).symm
    · rw [invOpt, Function.extend_apply' _ _ _ hex] at hk
      exact nomatch hk
  rw [← hget k₁ h₁, ← hget k₂ h₂]

/-! ### Negation involutions (`-f(x)` and `-f(-x)`) and affine translation -/

/-- Build a program of `k` affine leaves evaluating to `-x_0, ..., -x_{k-1}`. -/
private def negInputPrefix (N : ℕ) : ∀ k : ℕ, Program (signature N) N k
  | 0 => .empty
  | k + 1 =>
    (negInputPrefix N k).gate
      ⟨.affine (fun j => if j.val = k then -1 else 0) 0, Fin.elim0⟩

private theorem evalWire_negInputPrefix (x : Fin N → ℝ) :
    ∀ (k : ℕ) (i : Fin k) (hi : i.val < N),
      evalWire (negInputPrefix N k) x (.gate i) = -x ⟨i.val, hi⟩
  | 0, i, _ => i.elim0
  | k + 1, i, hi => by
    induction i using Fin.lastCases with
    | last =>
      rw [negInputPrefix, evalWire_gate_last]
      simp only [interpretation, add_zero]
      rw [Finset.sum_eq_single ⟨k, hi⟩]
      · simp
      · intro j _ hne
        have hval : j.val ≠ k := fun hv => hne (Fin.ext hv)
        simp [hval]
      · intro h
        exact absurd (Finset.mem_univ _) h
    | cast i' =>
      rw [negInputPrefix, evalWire_gate_castSucc]
      exact evalWire_negInputPrefix x k i' hi

private def negRemapWire : Wire N g → Wire N (N + g)
  | .input i => .gate ⟨i.val, by omega⟩
  | .gate j => .gate ⟨N + j.val, by omega⟩

private def negFlipLine (l : Line (signature N) N g) : Line (signature N) N (N + g) :=
  match l with
  | ⟨.affine a b, _⟩ => ⟨.affine (fun i => -a i) (-b), Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, fun i => negRemapWire (ws i)⟩
  | ⟨.add, ws⟩ => ⟨.add, fun i => negRemapWire (ws i)⟩
  | ⟨.max r, ws⟩ => ⟨.min r, fun i => negRemapWire (ws i)⟩
  | ⟨.min r, ws⟩ => ⟨.max r, fun i => negRemapWire (ws i)⟩

/-- Program negation involution computing `-evalWire P x w` while swapping `max ↔ min`. -/
private def negateProgram :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N (N + g)
  | _, .empty => negInputPrefix N N
  | _, .gate p l => (negateProgram p).gate (negFlipLine l)

/-- Circuit negation involution `-C`, computing `-evalCircuit C x` everywhere and swapping
`(s_max, W_max, q_max) ↔ (s_min, W_min, q_min)` with `s_+` unchanged. -/
def negateCircuit (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := N + C.size
  program := negateProgram C.program
  outputs _ := negRemapWire (C.outputs 0)

private theorem evalWire_negateProgram_prefix (P : Program (signature N) N g)
    (x : Fin N → ℝ) (i : Fin N) :
    evalWire (negateProgram P) x (.gate ⟨i.val, by omega⟩) = -x i := by
  induction P with
  | empty => exact evalWire_negInputPrefix x N i i.isLt
  | @gate m p l ih =>
    have hc : (⟨i.val, by omega⟩ : Fin (N + (m + 1))) =
        (⟨i.val, by omega⟩ : Fin (N + m)).castSucc := rfl
    rw [negateProgram, hc, evalWire_gate_castSucc]
    exact ih

private theorem evalWire_negateProgram (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) :
    evalWire (negateProgram P) x (negRemapWire w) = -evalWire P x w := by
  induction P with
  | empty =>
    cases w with
    | input i => exact evalWire_negateProgram_prefix .empty x i
    | gate j => exact j.elim0
  | @gate m p l ih =>
    cases w with
    | input i => exact evalWire_negateProgram_prefix (p.gate l) x i
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · -- New gate: negate affine leaves and dualize `max ↔ min`.
        have hlast : (⟨N + (Fin.last m).val, by omega⟩ : Fin (N + (m + 1))) =
            Fin.last (N + m) := Fin.ext rfl
        simp only [negRemapWire, hlast, negateProgram, evalWire_gate_last]
        rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          sum_ring [negFlipLine, interpretation]
        | scale c hc =>
          simp [negFlipLine, interpretation, ih (ws 0)]
        | add =>
          simp only [negFlipLine, interpretation, ih (ws 0), ih (ws 1)]
          ring
        | max r =>
          simp only [negFlipLine, interpretation]
          rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
          exact (SignedTropical.neg_sup' Finset.univ_nonempty _).symm
        | min r =>
          simp only [negFlipLine, interpretation]
          rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
          exact (SignedTropical.neg_inf' Finset.univ_nonempty _).symm
      · have hc : (⟨N + j'.castSucc.val, by omega⟩ : Fin (N + (m + 1))) =
            (⟨N + j'.val, by omega⟩ : Fin (N + m)).castSucc := rfl
        simp only [negRemapWire, hc, negateProgram, evalWire_gate_castSucc]
        exact ih (.gate j')

theorem evalCircuit_negateCircuit (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    evalCircuit (negateCircuit C) x = -evalCircuit C x :=
  evalWire_negateProgram C.program x (C.outputs 0)

private theorem negInputPrefix_stats (N : ℕ) : ∀ k : ℕ,
    addGates (negInputPrefix N k) = 0 ∧
    maxGates (negInputPrefix N k) = 0 ∧
    maxWires (negInputPrefix N k) = 0 ∧
    minGates (negInputPrefix N k) = 0 ∧
    minWires (negInputPrefix N k) = 0 ∧
    minFanInProd (negInputPrefix N k) = 1 ∧
    maxFanInProd (negInputPrefix N k) = 1
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := negInputPrefix_stats N k
    simp [negInputPrefix, h1, h2, h3, h4, h5, h6, h7]

theorem negateCircuit_stats (C : Circuit (signature N) N 1) :
    StatsSwapped (negateCircuit C) C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (negateProgram P) = addGates P ∧
      maxGates (negateProgram P) = minGates P ∧
      maxWires (negateProgram P) = minWires P ∧
      minGates (negateProgram P) = maxGates P ∧
      minWires (negateProgram P) = maxWires P ∧
      minFanInProd (negateProgram P) = maxFanInProd P ∧
      maxFanInProd (negateProgram P) = minFanInProd P by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h C.program
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  intro g P
  induction P with
  | empty => exact negInputPrefix_stats N N
  | gate p l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    rcases l with ⟨op, ws⟩
    cases op <;> exact ⟨congrArg (· + _) h1, congrArg (· + _) h2, congrArg (· + _) h3,
      congrArg (· + _) h4, congrArg (· + _) h5, congrArg (· * _) h6, congrArg (· * _) h7⟩

/-- Simultaneous output and input negation `x ↦ -f_C(-x)`: keeps linear coefficients and input
wires unchanged, flips biases `b ↦ -b`, and swaps `max ↔ min`. -/
@[expose] def negateProgramNegInput :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p ⟨.affine a b, _⟩ => (negateProgramNegInput p).gate ⟨.affine a (-b), Fin.elim0⟩
  | _, .gate p ⟨.scale c hc, ws⟩ => (negateProgramNegInput p).gate ⟨.scale c hc, ws⟩
  | _, .gate p ⟨.add, ws⟩ => (negateProgramNegInput p).gate ⟨.add, ws⟩
  | _, .gate p ⟨.max r, ws⟩ => (negateProgramNegInput p).gate ⟨.min r, ws⟩
  | _, .gate p ⟨.min r, ws⟩ => (negateProgramNegInput p).gate ⟨.max r, ws⟩

/-- Circuit computing `x ↦ -evalCircuit C (-x)` everywhere on `ℝ^N`. -/
@[expose] def negateCircuitNegInput (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := C.size
  program := negateProgramNegInput C.program
  outputs := C.outputs

theorem evalCircuit_negateCircuitNegInput (C : Circuit (signature N) N 1)
    (x : Fin N → ℝ) :
    evalCircuit (negateCircuitNegInput C) x = -evalCircuit C (-x) := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g) (w : Wire N g),
      evalWire (negateProgramNegInput P) x w = -evalWire P (-x) w from h C.program (C.outputs 0)
  intro g P
  induction P with
  | empty =>
    intro w
    cases w with
    | input i => simp
    | gate j => exact j.elim0
  | gate p l ih =>
    intro w
    induction w using Wire.lastCases with
    | last =>
      rcases l with ⟨op, ws⟩
      cases op with
      | affine a b =>
        sum_ring [negateProgramNegInput, evalWire_gate_last, interpretation, Pi.neg_apply]
      | scale c hc =>
        simp [negateProgramNegInput, evalWire_gate_last, interpretation, ih (ws 0)]
      | add =>
        simp only [negateProgramNegInput, evalWire_gate_last, interpretation,
          ih (ws 0), ih (ws 1)]
        ring
      | max r =>
        simp only [negateProgramNegInput, evalWire_gate_last, interpretation]
        rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
        exact (SignedTropical.neg_sup' Finset.univ_nonempty _).symm
      | min r =>
        simp only [negateProgramNegInput, evalWire_gate_last, interpretation]
        rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
        exact (SignedTropical.neg_inf' Finset.univ_nonempty _).symm
    | castSucc w =>
      rcases l with ⟨op, ws⟩
      cases op <;> simp only [negateProgramNegInput, evalWire_castSucc] <;> exact ih w

theorem negateCircuitNegInput_stats (C : Circuit (signature N) N 1) :
    StatsSwapped (negateCircuitNegInput C) C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (negateProgramNegInput P) = addGates P ∧
      maxGates (negateProgramNegInput P) = minGates P ∧
      maxWires (negateProgramNegInput P) = minWires P ∧
      minGates (negateProgramNegInput P) = maxGates P ∧
      minWires (negateProgramNegInput P) = maxWires P ∧
      minFanInProd (negateProgramNegInput P) = maxFanInProd P ∧
      maxFanInProd (negateProgramNegInput P) = minFanInProd P by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h C.program
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  intro g P
  induction P with
  | empty => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | gate p l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    rcases l with ⟨op, ws⟩
    cases op <;> exact ⟨congrArg (· + _) h1, congrArg (· + _) h2, congrArg (· + _) h3,
      congrArg (· + _) h4, congrArg (· + _) h5, congrArg (· * _) h6, congrArg (· * _) h7⟩

/-- Append one signed affine leaf `⟨a, x⟩ + b` and one binary `+`-gate to `C`, increasing `s_+`
by `1` and leaving all other six parameters identical. -/
def addAffineLeaf (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) : Circuit (signature N) N 1 where
  size := C.size + 2
  program :=
    let p₁ := C.program.gate ⟨.affine a b, Fin.elim0⟩
    p₁.gate ⟨.add, fun i => if i.val = 0 then (C.outputs 0).castSucc
      else .gate (Fin.last C.size)⟩
  outputs _ := .gate (Fin.last (C.size + 1))

theorem evalCircuit_addAffineLeaf (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) (x : Fin N → ℝ) :
    evalCircuit (addAffineLeaf C a b) x = evalCircuit C x + ((∑ i : Fin N, a i * x i) + b) := by
  simp only [evalCircuit_eq_evalWire, addAffineLeaf, evalWire_gate_last, interpretation]
  simp [evalWire_gate_last, interpretation]

theorem addAffineLeaf_stats (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) :
    circuitAddGates (addAffineLeaf C a b) = circuitAddGates C + 1 ∧
    circuitMaxGates (addAffineLeaf C a b) = circuitMaxGates C ∧
    circuitMaxWires (addAffineLeaf C a b) = circuitMaxWires C ∧
    circuitMinGates (addAffineLeaf C a b) = circuitMinGates C ∧
    circuitMinWires (addAffineLeaf C a b) = circuitMinWires C ∧
    circuitMinFanInProd (addAffineLeaf C a b) = circuitMinFanInProd C ∧
    circuitMaxFanInProd (addAffineLeaf C a b) = circuitMaxFanInProd C := by
  simp [addAffineLeaf]

end Cslib.Circuits.SignedTropical
