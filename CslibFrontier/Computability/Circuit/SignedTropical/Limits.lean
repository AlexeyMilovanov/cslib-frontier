/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SignedTropical.Defs
public import CslibFrontier.Computability.Circuit.Tropical.Recession
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Recession homogenization and directional-derivative face restriction

Asymptotic reductions for signed-input extended scalar tropical circuits:

1. **Homogenization & `0 · g` elimination:** `homogenizeCircuit` strips affine biases and
   replaces `0 · g` gates with zero leaves without changing any of the seven complexity parameters,
   computing the recession limit `lim_{M → +∞} f(M • x) / M` (`homogenize_recession_tendsto`).
   Any circuit approximating a positively 1-homogeneous target up to raywise sublinear error
   homogenizes to an exact circuit on the domain (`homogenize_eq_target`).
2. **Finite-real directional-derivative face restriction:** `faceRestrictDir` restricts every
   `max`/`min` gate to its active `argmax`/`argmin` branches at base point `u`, yielding the exact
   right directional derivative `lim_{t → 0⁺} (f(u + t • v) - f(u)) / t`
   (`faceRestrictDir_tendsto`) without increasing any complexity parameter.

## Main definitions

* `Cslib.Circuits.SignedTropical.homogenizeLine`,
  `Cslib.Circuits.SignedTropical.homogenizeProgram`,
  `Cslib.Circuits.SignedTropical.homogenizeCircuit`
* `Cslib.Circuits.SignedTropical.argmaxFinset`, `Cslib.Circuits.SignedTropical.argminFinset`
* `Cslib.Circuits.SignedTropical.faceRestrictLine`,
  `Cslib.Circuits.SignedTropical.faceRestrictProgram`,
  `Cslib.Circuits.SignedTropical.faceRestrictDir`

## Main results

* `Cslib.Circuits.SignedTropical.homogenizeCircuit_statsLe`
* `Cslib.Circuits.SignedTropical.homogenize_recession_tendsto`
* `Cslib.Circuits.SignedTropical.homogenize_eq_target`
* `Cslib.Circuits.SignedTropical.tendsto_sup'_rightDeriv`,
  `Cslib.Circuits.SignedTropical.tendsto_inf'_rightDeriv`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_statsLe`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_tendsto`

## Implementation notes

* `argmaxFinset` and `argminFinset` name the active branch sets so `tendsto_sup'_rightDeriv`,
  `tendsto_inf'_rightDeriv`, and `faceRestrictLine` avoid inline `let`-bindings in statements and
  share their nonemptiness witnesses (`argmaxFinset_nonempty`, `argminFinset_nonempty`).
* `tendsto_inf'_rightDeriv` is derived from `tendsto_sup'_rightDeriv` by negation duality rather
  than duplicating the limit proof.
* Program-level wire inductions use `Wire.lastCases` together with `evalWire_castSucc` so the
  input and earlier-gate cases are discharged uniformly.
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset Filter Topology

variable {N g : ℕ}

/-! ### Lemma W1.1(1): Zero-elimination and recession homogenization -/

/-- Homogenize one line: drop affine biases and replace `0 · g` with the zero leaf `⟨0, x⟩ + 0`. -/
@[expose] noncomputable def homogenizeLine (l : Line (signature N) N g) :
    Line (signature N) N g :=
  open Classical in
  match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, w⟩ => if c = 0 then ⟨.affine 0 0, Fin.elim0⟩ else ⟨.scale c hc, w⟩
  | ⟨.add, w⟩ => ⟨.add, w⟩
  | ⟨.max r, w⟩ => ⟨.max r, w⟩
  | ⟨.min r, w⟩ => ⟨.min r, w⟩

/-- Homogenize a program preserving gate count and wire indexing. -/
@[expose] noncomputable def homogenizeProgram :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (homogenizeProgram p).gate (homogenizeLine l)

/-- Homogenize a single-output circuit (`C^∞`). -/
@[expose] noncomputable def homogenizeCircuit (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := C.size
  program := homogenizeProgram C.program
  outputs := C.outputs

theorem homogenizeProgram_isBiasFree (P : Program (signature N) N g) :
    IsBiasFree (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | affine a b => rfl
    | scale c hc =>
      by_cases h0 : c = 0 <;> simp [homogenizeLine, h0, Op.IsBiasFree]
    | add | max _ | min _ => trivial

theorem homogenizeProgram_isNoZeroScale (P : Program (signature N) N g) :
    IsNoZeroScale (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc =>
      by_cases h0 : c = 0
      · simp [homogenizeLine, h0, Op.IsNoZeroScale]
      · simp only [homogenizeLine, h0, ↓reduceIte, Op.IsNoZeroScale]
        exact lt_of_le_of_ne hc (Ne.symm h0)
    | affine _ _ | add | max _ | min _ => trivial

theorem homogenizeProgram_isMonotoneSingleVar (P : Program (signature N) N g)
    (hm : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    obtain ⟨hmp, hml⟩ := hm
    refine ⟨ih hmp, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | affine a b => exact hml
    | scale c hc =>
      by_cases h0 : c = 0 <;> simp [homogenizeLine, h0, Op.IsMonotoneSingleVar]
    | add | max _ | min _ => trivial

private structure LineStatsEq (l₁ l₂ : Line (signature N) N g) : Prop where
  addCount_eq : l₁.op.addCount = l₂.op.addCount
  maxCount_eq : l₁.op.maxCount = l₂.op.maxCount
  maxWireCount_eq : l₁.op.maxWireCount = l₂.op.maxWireCount
  minCount_eq : l₁.op.minCount = l₂.op.minCount
  minWireCount_eq : l₁.op.minWireCount = l₂.op.minWireCount
  minFanInFactor_eq : l₁.op.minFanInFactor = l₂.op.minFanInFactor
  maxFanInFactor_eq : l₁.op.maxFanInFactor = l₂.op.maxFanInFactor

private theorem homogenizeLine_stats (l : Line (signature N) N g) :
    LineStatsEq (homogenizeLine l) l := by
  classical
  rcases l with ⟨op, w⟩
  cases op with
  | scale c hc =>
    by_cases h0 : c = 0 <;> constructor <;> simp [homogenizeLine, h0]
  | affine _ _ | add | max _ | min _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem homogenizeProgram_addGates (P : Program (signature N) N g) :
    addGates (homogenizeProgram P) = addGates P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· + ·) ih (homogenizeLine_stats l).addCount_eq

theorem homogenizeProgram_maxGates (P : Program (signature N) N g) :
    maxGates (homogenizeProgram P) = maxGates P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· + ·) ih (homogenizeLine_stats l).maxCount_eq

theorem homogenizeProgram_maxWires (P : Program (signature N) N g) :
    maxWires (homogenizeProgram P) = maxWires P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· + ·) ih (homogenizeLine_stats l).maxWireCount_eq

theorem homogenizeProgram_minGates (P : Program (signature N) N g) :
    minGates (homogenizeProgram P) = minGates P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· + ·) ih (homogenizeLine_stats l).minCount_eq

theorem homogenizeProgram_minWires (P : Program (signature N) N g) :
    minWires (homogenizeProgram P) = minWires P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· + ·) ih (homogenizeLine_stats l).minWireCount_eq

theorem homogenizeProgram_minFanInProd (P : Program (signature N) N g) :
    minFanInProd (homogenizeProgram P) = minFanInProd P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· * ·) ih (homogenizeLine_stats l).minFanInFactor_eq

theorem homogenizeProgram_maxFanInProd (P : Program (signature N) N g) :
    maxFanInProd (homogenizeProgram P) = maxFanInProd P := by
  induction P with
  | empty => rfl
  | gate p l ih => exact congrArg₂ (· * ·) ih (homogenizeLine_stats l).maxFanInFactor_eq

theorem homogenizeCircuit_statsLe (C : Circuit (signature N) N 1) :
    StatsLe (homogenizeCircuit C) C where
  addGates_le := (homogenizeProgram_addGates C.program).le
  maxGates_le := (homogenizeProgram_maxGates C.program).le
  maxWires_le := (homogenizeProgram_maxWires C.program).le
  minGates_le := (homogenizeProgram_minGates C.program).le
  minWires_le := (homogenizeProgram_minWires C.program).le
  minFanInProd_le := (homogenizeProgram_minFanInProd C.program).le
  maxFanInProd_le := (homogenizeProgram_maxFanInProd C.program).le

/-- **Lemma W1.1(1) (wire-level recession limit):**
`evalWire P (M • x) w / M → evalWire P^∞ x w`. -/
theorem evalWire_homogenize_tendsto (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun M : ℝ => evalWire P (M • x) w / M) atTop
      (nhds (evalWire (homogenizeProgram P) x w)) := by
  classical
  induction P with
  | empty =>
    -- Base case: input wires scale linearly with `M`.
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      simp only [evalWire_input, Pi.smul_apply, smul_eq_mul]
      field_simp
    | gate j => exact j.elim0
  | gate p l ih =>
    -- Split into the newly appended gate vs earlier wires (inputs and previous gates).
    induction w using Wire.lastCases with
    | last =>
      rcases l with ⟨op, ws⟩
      cases op with
      | affine a b =>
        -- Affine leaf: bias contributes `b / M → 0`.
        simp only [homogenizeProgram, homogenizeLine, evalWire_gate_last, interpretation]
        have hlim : Tendsto (fun M : ℝ => (∑ i : Fin N, a i * x i) + b / M) atTop
            (nhds ((∑ i : Fin N, a i * x i) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        simp only [Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ i : Fin N, a i * (M * x i) = M * ∑ i : Fin N, a i * x i := by
          sum_ring
        rw [hsum, add_div, mul_div_cancel_left₀ _ hM.ne']
      | scale c hc =>
        -- Scaling gate: zero scale collapses to the zero leaf; positive scale commutes with `/ M`.
        by_cases h0 : c = 0
        · subst h0
          simp [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation]
        · simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, h0, ↓reduceIte,
            interpretation]
          refine ((ih (ws 0)).const_mul c).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
          exact (mul_div_assoc c _ M).symm
      | add =>
        have hadd := (ih (ws 0)).add (ih (ws 1))
        simpa only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation,
          add_div] using hadd
      | max r =>
        -- Positive division by `M > 0` is an order isomorphism and commutes with `sup'`/`inf'`.
        simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation]
        refine (Tendsto.finset_sup'_nhds_apply (Finset.univ_nonempty (α := Fin (r + 1)))
          (fun i _ => ih (ws i))).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        exact (map_finset_sup' (OrderIso.divRight₀ M hM) Finset.univ_nonempty _).symm
      | min r =>
        simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation]
        refine (Tendsto.finset_inf'_nhds_apply (Finset.univ_nonempty (α := Fin (r + 1)))
          (fun i _ => ih (ws i))).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        exact (map_finset_inf' (OrderIso.divRight₀ M hM) Finset.univ_nonempty _).symm
    | castSucc w =>
      simpa only [homogenizeProgram, evalWire_castSucc] using ih w

/-- **Lemma W1.1(1) (circuit-level recession limit).** -/
theorem homogenize_recession_tendsto (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    Tendsto (fun M : ℝ => evalCircuit C (M • x) / M) atTop
      (nhds (evalCircuit (homogenizeCircuit C) x)) :=
  evalWire_homogenize_tendsto C.program x (C.outputs 0)

/-- Any circuit approximating a positively 1-homogeneous `target` on a domain `D` up to raywise
sublinear error homogenizes to a bias-free, no-zero-scale circuit computing `target` identically
on `D`. -/
theorem homogenize_eq_target {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ}
    (hhom : ∀ x ∈ D, ∀ M : ℝ, 0 < M → target (M • x) = M * target x)
    (happrox : Tropical.ApproxRaywise D (evalCircuit C) target) :
    ∀ x ∈ D, evalCircuit (homogenizeCircuit C) x = target x :=
  happrox.eq_of_tendsto hhom fun x _ => homogenize_recession_tendsto C x

/-! ### Lemma W1.1(2): Finite-real directional-derivative face restriction -/

/-- Indices attaining the maximum of `a` on a finite nonempty type. -/
@[expose] noncomputable def argmaxFinset {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Finset ι :=
  open Classical in
  Finset.univ.filter fun i => a i = Finset.univ.sup' Finset.univ_nonempty a

/-- Indices attaining the minimum of `a` on a finite nonempty type. -/
@[expose] noncomputable def argminFinset {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Finset ι :=
  open Classical in
  Finset.univ.filter fun i => a i = Finset.univ.inf' Finset.univ_nonempty a

theorem argmaxFinset_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    (argmaxFinset a).Nonempty := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩

theorem argminFinset_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    (argminFinset a).Nonempty := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩

/-- Reindex a `Finset` onto `Fin (I.card - 1 + 1)` via `I.equivFin`. -/
private theorem sup'_equivFin {r : ℕ} (I : Finset (Fin (r + 1))) (hI : I.Nonempty)
    (ws : Fin (r + 1) → Wire N g) (f : Wire N g → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (I.card - 1 + 1) =>
        f (ws (I.equivFin.symm ⟨j.val,
          Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val)) =
      I.sup' hI (fun i => f (ws i)) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
    exact Finset.le_sup' (fun i => f (ws i))
      (I.equivFin.symm ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).property
  · refine Finset.sup'_le hI _ fun i hi => ?_
    let k : Fin I.card := I.equivFin ⟨i, hi⟩
    let j : Fin (I.card - 1 + 1) :=
      ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (Nat.sub_add_cancel hI.card_pos).symm⟩
    have hsymm : (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val = i := by
      have hk : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩ :
          Fin I.card) = k := Fin.ext rfl
      rw [hk]
      simp [k]
    refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin (I.card - 1 + 1) =>
      f (ws (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val)) (Finset.mem_univ j))
    rw [hsymm]

private theorem inf'_equivFin {r : ℕ} (I : Finset (Fin (r + 1))) (hI : I.Nonempty)
    (ws : Fin (r + 1) → Wire N g) (f : Wire N g → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (I.card - 1 + 1) =>
        f (ws (I.equivFin.symm ⟨j.val,
          Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel hI.card_pos)⟩).val)) =
      I.inf' hI (fun i => f (ws i)) := by
  have h := congrArg Neg.neg (sup'_equivFin I hI ws (fun w => -f w))
  simpa only [SignedTropical.neg_sup', neg_neg] using h

/-- Restrict one line to its active `argmax`/`argmin` branches at base point `u`. -/
@[expose] noncomputable def faceRestrictLine (val : Wire N g → ℝ)
    (l : Line (signature N) N g) : Line (signature N) N g :=
  match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, ws⟩
  | ⟨.add, ws⟩ => ⟨.add, ws⟩
  | ⟨.max r, ws⟩ =>
    let a : Fin (r + 1) → ℝ := fun i => val (ws i)
    let I := argmaxFinset a
    ⟨.max (I.card - 1), fun j =>
      ws (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (argmaxFinset_nonempty a).card_pos)⟩).val⟩
  | ⟨.min r, ws⟩ =>
    let a : Fin (r + 1) → ℝ := fun i => val (ws i)
    let I := argminFinset a
    ⟨.min (I.card - 1), fun j =>
      ws (I.equivFin.symm ⟨j.val,
        Nat.lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (argminFinset_nonempty a).card_pos)⟩).val⟩

/-- Program computing the right directional derivative `D f(u; ·)` of a bias-free program `P`. -/
@[expose] noncomputable def faceRestrictProgram (u : Fin N → ℝ) :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (faceRestrictProgram u p).gate (faceRestrictLine (evalWire p u) l)

/-- Circuit computing the right directional derivative `D f_C(u; ·)` on `ℝ^N`. -/
@[expose] noncomputable def faceRestrictDir (C : Circuit (signature N) N 1)
    (u : Fin N → ℝ) : Circuit (signature N) N 1 where
  size := C.size
  program := faceRestrictProgram u C.program
  outputs := C.outputs

private theorem filter_card_sub_one_add_one_le {r : ℕ} (I : Finset (Fin (r + 1)))
    (hne : I.Nonempty) : I.card - 1 + 1 ≤ r + 1 := by
  have h1 : 1 ≤ I.card := hne.card_pos
  have h2 : I.card ≤ r + 1 := (Finset.card_le_univ I).trans (by rw [Fintype.card_fin])
  omega

theorem faceRestrictProgram_isBiasFree (u : Fin N → ℝ)
    (P : Program (signature N) N g) : IsBiasFree (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine _ _ => rfl
    | scale _ _ | add | max _ | min _ => trivial

theorem faceRestrictProgram_isNoZeroScale (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsNoZeroScale P) :
    IsNoZeroScale (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := h
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | scale _ _ => exact hl
    | affine _ _ | add | max _ | min _ => trivial

theorem faceRestrictProgram_isMonotoneSingleVar (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := h
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine _ _ => exact hl
    | scale _ _ | add | max _ | min _ => trivial

private structure ProgramStatsLe (P₁ P₂ : Program (signature N) N g) : Prop where
  addGates_le : addGates P₁ ≤ addGates P₂
  maxGates_le : maxGates P₁ ≤ maxGates P₂
  maxWires_le : maxWires P₁ ≤ maxWires P₂
  minGates_le : minGates P₁ ≤ minGates P₂
  minWires_le : minWires P₁ ≤ minWires P₂
  minFanInProd_le : minFanInProd P₁ ≤ minFanInProd P₂
  maxFanInProd_le : maxFanInProd P₁ ≤ maxFanInProd P₂

private theorem faceRestrictProgram_statsLe (u : Fin N → ℝ) (P : Program (signature N) N g) :
    ProgramStatsLe (faceRestrictProgram u P) P := by
  induction P with
  | empty => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | gate p l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    rcases l with ⟨op, ws⟩
    cases op with
    | affine a b =>
      exact ⟨by simpa [faceRestrictProgram, faceRestrictLine] using h1,
        by simpa [faceRestrictProgram, faceRestrictLine] using h2,
        by simpa [faceRestrictProgram, faceRestrictLine] using h3,
        by simpa [faceRestrictProgram, faceRestrictLine] using h4,
        by simpa [faceRestrictProgram, faceRestrictLine] using h5,
        by simpa [faceRestrictProgram, faceRestrictLine] using h6,
        by simpa [faceRestrictProgram, faceRestrictLine] using h7⟩
    | scale c hc =>
      exact ⟨by simpa [faceRestrictProgram, faceRestrictLine] using h1,
        by simpa [faceRestrictProgram, faceRestrictLine] using h2,
        by simpa [faceRestrictProgram, faceRestrictLine] using h3,
        by simpa [faceRestrictProgram, faceRestrictLine] using h4,
        by simpa [faceRestrictProgram, faceRestrictLine] using h5,
        by simpa [faceRestrictProgram, faceRestrictLine] using h6,
        by simpa [faceRestrictProgram, faceRestrictLine] using h7⟩
    | add =>
      exact ⟨Nat.add_le_add_right h1 1, h2, h3, h4, h5,
        by simpa [faceRestrictProgram, faceRestrictLine] using h6,
        by simpa [faceRestrictProgram, faceRestrictLine] using h7⟩
    | max r =>
      have hle := filter_card_sub_one_add_one_le _
        (argmaxFinset_nonempty (fun j : Fin (r + 1) => evalWire p u (ws j)))
      exact ⟨h1, Nat.add_le_add_right h2 1, Nat.add_le_add h3 hle, h4, h5,
        by simpa [faceRestrictProgram, faceRestrictLine] using h6,
        Nat.mul_le_mul h7 hle⟩
    | min r =>
      have hle := filter_card_sub_one_add_one_le _
        (argminFinset_nonempty (fun j : Fin (r + 1) => evalWire p u (ws j)))
      exact ⟨h1, h2, h3, Nat.add_le_add_right h4 1, Nat.add_le_add h5 hle,
        Nat.mul_le_mul h6 hle,
        by simpa [faceRestrictProgram, faceRestrictLine] using h7⟩

theorem faceRestrictDir_statsLe (C : Circuit (signature N) N 1) (u : Fin N → ℝ) :
    StatsLe (faceRestrictDir C u) C := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := faceRestrictProgram_statsLe u C.program
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem tendsto_of_rightDeriv {f : ℝ → ℝ} {a d : ℝ}
    (hf : Tendsto (fun t : ℝ => (f t - a) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d)) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hmul : Tendsto (fun t : ℝ => a + t * ((f t - a) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a + 0 * d)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul hf)
  rw [zero_mul, add_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  field_simp [ht.ne']
  ring

/-- Right directional derivative of a finite nonempty `sup'` of functions admitting finite
right directional derivatives at `0`. -/
theorem tendsto_sup'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    Tendsto (fun t : ℝ =>
        (Finset.univ.sup' Finset.univ_nonempty (fun i => f i t) -
          Finset.univ.sup' Finset.univ_nonempty a) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((argmaxFinset a).sup' (argmaxFinset_nonempty a) d)) := by
  classical
  set μ := Finset.univ.sup' Finset.univ_nonempty a
  set I := argmaxFinset a
  obtain ⟨i₀, hi₀⟩ := argmaxFinset_nonempty a
  have hi₀_eq : a i₀ = μ := (Finset.mem_filter.mp hi₀).2
  -- Phase 1: inactive branches are eventually strictly below the active witness `i₀`.
  have hcont : ∀ i : ι, Tendsto (f i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a i)) :=
    fun i => tendsto_of_rightDeriv (hf i)
  have hstrict : ∀ j : ι, j ∉ I →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f j t < f i₀ t := by
    intro j hj
    have hj_lt : a j < a i₀ := by
      rw [hi₀_eq]
      refine lt_of_le_of_ne (Finset.le_sup' a (Finset.mem_univ j)) fun heq =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
    exact (hcont j).eventually_lt (hcont i₀) hj_lt
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : ι, j ∉ I → f j t < f i₀ t := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ I
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (hstrict j hj).mono fun _ ht _ => ht
  -- Phase 2: on `I`, difference quotients converge to `I.sup' d` and agree with the full `sup'`.
  have hlim : Tendsto (fun t : ℝ => I.sup' ⟨i₀, hi₀⟩ (fun i => (f i t - a i) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.sup' ⟨i₀, hi₀⟩ d)) :=
    Tendsto.finset_sup'_nhds_apply ⟨i₀, hi₀⟩ fun i _ => hf i
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hall] with t (ht : 0 < t) hlt
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun i => f i t) =
      I.sup' ⟨i₀, hi₀⟩ (fun i => f i t) := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
      by_cases hj : j ∈ I
      · exact Finset.le_sup' (fun i => f i t) hj
      · exact (hlt j hj).le.trans (Finset.le_sup' (fun i => f i t) hi₀)
    · refine Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i _ =>
        Finset.le_sup' (fun j => f j t) (Finset.mem_univ i)
  rw [hsup_eq]
  refine (Finset.sup'_congr ⟨i₀, hi₀⟩ rfl fun i hi => ?_).trans
    (map_finset_sup' ((OrderIso.subRight μ).trans (OrderIso.divRight₀ t ht)) ⟨i₀, hi₀⟩ _).symm
  have hai : a i = μ := (Finset.mem_filter.mp hi).2
  simp [hai]

/-- Right directional derivative of a finite nonempty `inf'` of functions admitting finite
right directional derivatives at `0`, derived from `tendsto_sup'_rightDeriv` by negation. -/
theorem tendsto_inf'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    Tendsto (fun t : ℝ =>
        (Finset.univ.inf' Finset.univ_nonempty (fun i => f i t) -
          Finset.univ.inf' Finset.univ_nonempty a) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((argminFinset a).inf' (argminFinset_nonempty a) d)) := by
  classical
  have hneg : ∀ i : ι, Tendsto (fun t : ℝ => (-f i t - -a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-d i)) := by
    intro i
    refine (hf i).neg.congr fun t => ?_
    ring
  have hsup := (tendsto_sup'_rightDeriv hneg).neg
  have hset : argmaxFinset (fun i => -a i) = argminFinset a := by
    ext i
    simp [argmaxFinset, argminFinset, ← SignedTropical.neg_inf']
  have hrhs : -((argmaxFinset (fun i => -a i)).sup' (argmaxFinset_nonempty _) (fun i => -d i)) =
      (argminFinset a).inf' (argminFinset_nonempty a) d := by
    rw [SignedTropical.neg_sup']
    exact Finset.inf'_congr (argmaxFinset_nonempty _) hset fun i _ => neg_neg (d i)
  rw [hrhs] at hsup
  refine hsup.congr fun t => ?_
  rw [← SignedTropical.neg_inf' Finset.univ_nonempty (fun i => f i t),
    ← SignedTropical.neg_inf' Finset.univ_nonempty a]
  ring

/-- **Lemma W1.1(2) (wire-level finite-real directional derivative):** holds for every program
(note additive biases cancel in `(f(u + t • v) - f(u)) / t`). -/
theorem evalWire_faceRestrict_tendsto (P : Program (signature N) N g)
    (u v : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun t : ℝ => (evalWire P (u + t • v) w - evalWire P u w) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalWire (faceRestrictProgram u P) v w)) := by
  classical
  induction P with
  | empty =>
    -- Base case: input wires have constant difference quotient `v i`.
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [evalWire_input, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp [ht.ne']
    | gate j => exact j.elim0
  | gate p l ih =>
    induction w using Wire.lastCases with
    | last =>
      rcases l with ⟨op, ws⟩
      cases op with
      | affine a b =>
        -- Affine leaf: biases cancel identically in the difference quotient.
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [faceRestrictProgram, faceRestrictLine]
        rw [evalWire_gate_last, evalWire_gate_last, evalWire_gate_last]
        simp only [interpretation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]
        have hsub : (∑ i : Fin N, a i * (u i + t * v i)) + b -
            ((∑ i : Fin N, a i * u i) + b) = t * ∑ i : Fin N, a i * v i := by
          sum_ring
        rw [hsub, mul_div_cancel_left₀ _ ht.ne']
      | scale c hc =>
        simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation]
        refine ((ih (ws 0)).const_mul c).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        ring
      | add =>
        simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation]
        refine ((ih (ws 0)).add (ih (ws 1))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        ring
      | max r =>
        -- `max` gate: apply `tendsto_sup'_rightDeriv` and match the active-branch reindexing.
        have hder := tendsto_sup'_rightDeriv
          (f := fun i t => evalWire p (u + t • v) (ws i))
          (a := fun i => evalWire p u (ws i))
          (d := fun i => evalWire (faceRestrictProgram u p) v (ws i))
          (fun i => ih (ws i))
        have hval : (argmaxFinset (fun i => evalWire p u (ws i))).sup'
            (argmaxFinset_nonempty _) (fun i => evalWire (faceRestrictProgram u p) v (ws i)) =
            evalWire (faceRestrictProgram u (p.gate ⟨.max r, ws⟩)) v (.gate (Fin.last _)) := by
          simp only [faceRestrictProgram, evalWire_gate_last, faceRestrictLine, interpretation]
          exact (sup'_equivFin _ _ ws _).symm
        rw [← hval]
        simpa only [evalWire_gate_last, interpretation] using hder
      | min r =>
        -- `min` gate: apply `tendsto_inf'_rightDeriv` and match the active-branch reindexing.
        have hder := tendsto_inf'_rightDeriv
          (f := fun i t => evalWire p (u + t • v) (ws i))
          (a := fun i => evalWire p u (ws i))
          (d := fun i => evalWire (faceRestrictProgram u p) v (ws i))
          (fun i => ih (ws i))
        have hval : (argminFinset (fun i => evalWire p u (ws i))).inf'
            (argminFinset_nonempty _) (fun i => evalWire (faceRestrictProgram u p) v (ws i)) =
            evalWire (faceRestrictProgram u (p.gate ⟨.min r, ws⟩)) v (.gate (Fin.last _)) := by
          simp only [faceRestrictProgram, evalWire_gate_last, faceRestrictLine, interpretation]
          exact (inf'_equivFin _ _ ws _).symm
        rw [← hval]
        simpa only [evalWire_gate_last, interpretation] using hder
    | castSucc w =>
      simpa only [faceRestrictProgram, evalWire_castSucc] using ih w

/-- **Lemma W1.1(2) (circuit-level directional derivative).** -/
theorem faceRestrictDir_tendsto (C : Circuit (signature N) N 1) (u v : Fin N → ℝ) :
    Tendsto (fun t : ℝ => (evalCircuit C (u + t • v) - evalCircuit C u) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalCircuit (faceRestrictDir C u) v)) :=
  evalWire_faceRestrict_tendsto C.program u v (C.outputs 0)

end Cslib.Circuits.SignedTropical
