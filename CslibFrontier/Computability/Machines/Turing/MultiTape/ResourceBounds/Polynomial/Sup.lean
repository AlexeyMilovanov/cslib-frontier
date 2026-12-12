/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial bounds for maxima of finite register families

The number of registers may vary with the instance. A uniform polynomial bound for
individual entries is equivalent to one for the maximum, even when there is no bound
on the number of entries in terms of the size measure.
-/

public section

namespace Turing.MultiTapeTM.PolyBounded

variable {ι : Type*} {size : ι → ℕ}

/-- The same polynomial bounds a register maximum and each entry of the bank.
The size of an instance together with an index is the size of the instance alone. -/
theorem sup_sigma_iff {V : ι → Type*} [∀ i, Fintype (V i)] {g : (i : ι) → V i → ℕ} :
    PolyBounded size (fun i => Finset.univ.sup (g i)) ↔
      PolyBounded (fun p : (i : ι) × V i => size p.1) (fun p => g p.1 p.2) := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, fun a => (Finset.le_sup (f := g a.1) (Finset.mem_univ a.2)).trans (h a.1)⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, fun i => Finset.sup_le fun j _ => h ⟨i, j⟩⟩

/-- **A register file of two banks.** An appended bank inherits a bound from
its two constituent banks. -/
theorem sup_append {m n : ι → ℕ} (a : (i : ι) → Fin (m i) → ℕ) (b : (i : ι) → Fin (n i) → ℕ)
    (ha : PolyBounded size (fun i => Finset.univ.sup (a i)))
    (hb : PolyBounded size (fun i => Finset.univ.sup (b i))) :
    PolyBounded size (fun i => Finset.univ.sup (Fin.append (a i) (b i))) :=
  (ha.max hb).mono fun i => Finset.sup_le fun j _ => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact (Finset.le_sup (Finset.mem_univ j)).trans (le_max_left _ _)
    · rw [Fin.append_right]
      exact (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)

/-- **A register file with one more register.** -/
theorem sup_cons {n : ι → ℕ} (x : ι → ℕ) (xs : (i : ι) → Fin (n i) → ℕ)
    (hx : PolyBounded size x)
    (hxs : PolyBounded size (fun i => Finset.univ.sup (xs i))) :
    PolyBounded size
      (fun i => Finset.univ.sup (Fin.cons (α := fun _ => ℕ) (x i) (xs i))) :=
  (hx.max hxs).mono fun i => Finset.sup_le fun j _ => by
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero]; exact le_max_left _ _
    · rw [Fin.cons_succ]
      exact (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)

/-- **A register file with one register overwritten.** -/
theorem sup_update {α : Type*} [Fintype α] [DecidableEq α] (f : ι → α → ℕ) (a : ι → α)
    (v : ι → ℕ) (hf : PolyBounded size (fun i => Finset.univ.sup (f i)))
    (hv : PolyBounded size v) :
    PolyBounded size (fun i => Finset.univ.sup (Function.update (f i) (a i) (v i))) :=
  (hf.max hv).mono fun i => Finset.sup_le fun j _ => by
    rw [Function.update_apply]
    split_ifs
    · exact le_max_right _ _
    · exact (Finset.le_sup (Finset.mem_univ j)).trans (le_max_left _ _)

end Turing.MultiTapeTM.PolyBounded
