/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SparseDecoupling
import Mathlib.Data.List.GetD

/-!
# Real-capacitance modifications of electrical netlists

Defines the single-branch capacitor stamp (`Cslib.Electrical.Netlist.capacitanceRows`), netlist
reconstruction with a new rational capacitance (`Cslib.Electrical.Netlist.setCapacitance`), and
modified nodal semantics with a real capacitance (`Cslib.Electrical.Netlist.mnaWithCapacitance`,
`Cslib.Electrical.Netlist.IsTrajectoryOnWithCapacitance`), together with the equivalence theorem
`Cslib.Electrical.Netlist.isTrajectoryOn_setCapacitance_iff` for well-formed netlists.

## Main definitions

* `Cslib.Electrical.Netlist.capacitance?`, `Cslib.Electrical.Netlist.setCapacitance`,
  `Cslib.Electrical.Netlist.capacitanceRows`.
* `Cslib.Electrical.Netlist.mnaWithCapacitance`,
  `Cslib.Electrical.Netlist.IsTrajectoryOnWithCapacitance`.

## Main results

* `Cslib.Electrical.Netlist.isTrajectoryOn_setCapacitance_iff`: for a well-formed netlist, a
  capacitor on branch `b`, a rational capacitance `C > 0` and a time set with unique derivatives,
  the trajectories of the rebuilt netlist are those with the real capacitance `C`.
-/

public section

open Set Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist)

/-- The capacitance of branch `b`, if it is a capacitor. -/
@[expose] def capacitance? (b : ℕ) : Option ℚ :=
  match (c.branch b).elem with
  | .capacitor C => some C
  | _ => none

/-- The netlist with the element of branch `b` replaced by a capacitor of capacitance `C`
between the same terminals. -/
@[expose] def setCapacitance (b : ℕ) (C : ℚ) : Netlist :=
  { c with branches := c.branches.set b { c.branch b with elem := .capacitor C } }

/-- The sparse rows of the stamp `∂E/∂C` of the capacitance of branch `b`: the voltage row of
the branch, in row `nodes + b`. -/
@[expose] def capacitanceRows (b : ℕ) : List (List (ℕ × ℚ)) :=
  List.replicate (c.nodes + b) [] ++ [vSparse c.nodes (c.branch b).pos (c.branch b).neg]

variable {c} {b : ℕ} {C C₀ : ℚ}

/-- Replacing a capacitor's value preserves the node count. -/
@[simp] theorem nodes_setCapacitance : (c.setCapacitance b C).nodes = c.nodes := rfl

/-- Replacing a capacitor's value preserves the descriptor system size. -/
@[simp] theorem size_setCapacitance : (c.setCapacitance b C).size = c.size := by
  simp [setCapacitance, size]

private theorem branch_setCapacitance (hb : b < c.branches.length) (i : ℕ) :
    (c.setCapacitance b C).branch i =
      if i = b then { c.branch b with elem := .capacitor C } else c.branch i := by
  by_cases hi : i = b
  · subst hi
    simp only [branch, setCapacitance, List.getD_eq_getElem?_getD, List.getElem?_set_self hb,
      Option.getD_some, ite_true]
  · simp only [hi, ↓reduceIte]
    simp only [branch, setCapacitance, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hi)]

private theorem elem_of_capacitance? (h : c.capacitance? b = some C₀) :
    (c.branch b).elem = .capacitor C₀ := by
  unfold capacitance? at h
  split at h <;> simp_all

/-- Setting a capacitor's capacitance to a positive value preserves netlist well-formedness. -/
theorem check_setCapacitance (hc : c.check = true) (hb : b < c.branches.length)
    (hC : 0 < C) : (c.setCapacitance b C).check = true := by
  have hmem : c.branch b ∈ c.branches := by
    simp [branch, List.getD_eq_getElem?_getD, hb]
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  intro br hbr
  rcases List.mem_or_eq_of_mem_set hbr with h | rfl
  · exact hc br h
  · obtain ⟨⟨h₁, h₂⟩, -⟩ := hc _ hmem
    exact ⟨⟨h₁, h₂⟩, by simpa [Element.check] using hC⟩

private theorem eEntry_setCapacitance (hb : b < c.branches.length)
    (h : c.capacitance? b = some C₀) (r j : ℕ) :
    (c.setCapacitance b C).eEntry r j = c.eEntry r j +
      (C - C₀) * (if r = c.nodes + b then vrow c.nodes (c.branch b).pos (c.branch b).neg j
        else 0) := by
  have he := elem_of_capacitance? h
  simp only [eEntry, nodes_setCapacitance, branch_setCapacitance hb]
  by_cases h₁ : r < c.nodes
  · simp [h₁, show r ≠ c.nodes + b by omega]
  · by_cases h₂ : r = c.nodes + b
    · subst h₂
      simp [he, Element.stamp]
      ring
    · have : r - c.nodes ≠ b := by omega
      simp [h₁, h₂, this]

private theorem fEntry_setCapacitance (hb : b < c.branches.length)
    (h : c.capacitance? b = some C₀) (r j : ℕ) :
    (c.setCapacitance b C).fEntry r j = c.fEntry r j := by
  have he := elem_of_capacitance? h
  simp only [fEntry, nodes_setCapacitance]
  by_cases h₁ : r < c.nodes
  · simp only [h₁, ↓reduceIte]
    by_cases hj : j - c.nodes = b
    · simp [branch_setCapacitance hb, hj, Branch.incidence]
    · simp [branch_setCapacitance hb, hj]
  · simp only [h₁, ↓reduceIte]
    by_cases hr : r - c.nodes = b
    · simp [branch_setCapacitance hb, hr, he, Element.stamp]
    · simp [branch_setCapacitance hb, hr]

private theorem bEntry_setCapacitance (hb : b < c.branches.length)
    (h : c.capacitance? b = some C₀) (r : ℕ) : (c.setCapacitance b C).bEntry r = c.bEntry r := by
  have he := elem_of_capacitance? h
  simp only [bEntry, nodes_setCapacitance]
  by_cases h₁ : r < c.nodes
  · simp only [h₁, ↓reduceIte]
  · simp only [h₁, ↓reduceIte]
    by_cases hr : r - c.nodes = b
    · simp [branch_setCapacitance hb, hr, he, Element.stamp]
    · simp [branch_setCapacitance hb, hr]

/-- The capacitance stamp has at most `c.size` rows when the branch index is valid. -/
theorem length_capacitanceRows (hb : b < c.branches.length) :
    (c.capacitanceRows b).length ≤ c.size := by
  simp [capacitanceRows, size]; omega

private theorem sparseGet_capacitanceRows (r j : ℕ) :
    sparseGet ((c.capacitanceRows b).getD r []) j =
      if r = c.nodes + b then vrow c.nodes (c.branch b).pos (c.branch b).neg j else 0 := by
  rcases Nat.lt_trichotomy r (c.nodes + b) with h | rfl | h
  · rw [capacitanceRows, List.getD_append _ _ _ _ (by simpa using h)]
    simp only [show r ≠ c.nodes + b by omega, ↓reduceIte]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [↓reduceIte]
    rw [capacitanceRows, List.getD_append_right _ _ _ _ (by simp)]
    simp [sparseGet_vSparse]
  · simp only [show r ≠ c.nodes + b by omega, ↓reduceIte]
    rw [capacitanceRows, List.getD_eq_default _ _ (by simp; omega)]
    rfl

private theorem gEntry_setCapacitance (hb : b < c.branches.length)
    (h : c.capacitance? b = some C₀) (r q : ℕ) :
    (c.setCapacitance b C).gEntry r q = c.gEntry r q := by
  have he := elem_of_capacitance? h
  simp only [gEntry, nodes_setCapacitance]
  by_cases h₁ : r < c.nodes
  · simp only [h₁, ↓reduceIte]
  · simp only [h₁, ↓reduceIte]
    by_cases hr : r - c.nodes = b
    · simp [branch_setCapacitance hb, hr, he, Element.stamp]
    · simp [branch_setCapacitance hb, hr]

/-- **The modified nodal equations with a real capacitance.** The equations `E ż = F z + G u + b`
of `c` (`Netlist.mna`) with the capacitance of the capacitor on branch `b` set to the real number
`C`: only row `nodes + b` of `E` changes. That row is the derivative term of the capacitor's
equation `d/dt (C (φ_pos - φ_neg)) = i_b`, the stamp `eV = C` (`Element.stamp`) times the voltage
row of the branch; `F`, `G` and `b` are those of `c`. For a rational `C` these are the equations
of the rebuilt netlist `c.setCapacitance b C` (`isTrajectoryOn_setCapacitance_iff`). -/
@[expose] noncomputable def mnaWithCapacitance (c : Netlist) (b : ℕ) (C : ℝ) :
    DescriptorSystem (Fin c.size) (Fin c.inputs) :=
  { c.mna with
    E := Matrix.of fun r j => if (r : ℕ) = c.nodes + b then
      C * (vrow c.nodes (c.branch b).pos (c.branch b).neg j : ℝ) else c.mna.E r j }

/-- **Circuit trajectories with a real capacitance.** Node potentials `φ` and branch currents `i`
form a trajectory with input `u` on the time set `s` of the circuit `c` with the capacitance of
branch `b` set to the real number `C`: `z = (φ, i)` solves the modified nodal equations
`c.mnaWithCapacitance b C`, which differ from those of `c` only in the capacitance. For a
rational `C > 0`, a well-formed `c` and a capacitor on branch `b`, this is the Kirchhoff
semantics `(c.setCapacitance b C).IsTrajectoryOn` of the rebuilt netlist
(`isTrajectoryOn_setCapacitance_iff`). -/
@[expose] def IsTrajectoryOnWithCapacitance (c : Netlist) (b : ℕ) (C : ℝ)
    (u : ℝ → Fin c.inputs → ℝ) (φ : ℝ → Fin c.nodes → ℝ) (i : ℝ → Fin c.branches.length → ℝ)
    (s : Set ℝ) : Prop :=
  (c.mnaWithCapacitance b C).IsSolutionOn u (fun t => Fin.append (φ t) (i t)) s

/-- `E` of `c.mnaWithCapacitance b C` is that of `c` plus `C - C₀` times the stamp
`capacitanceRows`, for a capacitor of capacitance `C₀` on branch `b`. -/
theorem mnaWithCapacitance_E {C : ℝ} (h : c.capacitance? b = some C₀) :
    (c.mnaWithCapacitance b C).E = realOfSparse c.size c.size c.eSparse +
      (C - C₀) • realOfSparse c.size c.size (c.capacitanceRows b) := by
  have he := elem_of_capacitance? h
  ext r j
  simp only [mnaWithCapacitance, Matrix.of_apply, mna_E_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, ofSparse_apply, smul_eq_mul, sparseGet_eSparse r.is_lt,
    sparseGet_capacitanceRows]
  split_ifs with hr
  · simp only [eEntry, hr, show ¬ c.nodes + b < c.nodes by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, he, Element.stamp, zero_mul, add_zero]
    push_cast
    ring
  · simp

/-- Transport of solutions along `Fin.cast`, for two descriptor systems with the same entries. -/
private theorem isSolutionOn_cast {m : Type*} [Fintype m] {N N' : ℕ} (h : N' = N)
    {S : DescriptorSystem (Fin N) m} {S' : DescriptorSystem (Fin N') m}
    (hE : ∀ r j, S'.E r j = S.E (Fin.cast h r) (Fin.cast h j))
    (hF : ∀ r j, S'.F r j = S.F (Fin.cast h r) (Fin.cast h j))
    (hG : ∀ r q, S'.G r q = S.G (Fin.cast h r) q) (hb : ∀ r, S'.b r = S.b (Fin.cast h r))
    {u : ℝ → m → ℝ} {z : ℝ → Fin N → ℝ} {s : Set ℝ} :
    S'.IsSolutionOn u (fun t r => z t (Fin.cast h r)) s ↔ S.IsSolutionOn u z s := by
  subst h
  obtain ⟨E, F, G, b⟩ := S
  obtain ⟨E', F', G', b'⟩ := S'
  simp only [Fin.cast_refl, id_eq] at hE hF hG hb ⊢
  obtain rfl : E' = E := Matrix.ext hE
  obtain rfl : F' = F := Matrix.ext hF
  obtain rfl : G' = G := Matrix.ext hG
  obtain rfl : b' = b := funext hb
  rfl

private theorem append_cast {n k k' : ℕ} (hk : k = k') (h : n + k' = n + k) (a : Fin n → ℝ)
    (i : Fin k' → ℝ) :
    (fun r => Fin.append a (fun j => i (Fin.cast hk j)) (Fin.cast h r)) = Fin.append a i := by
  subst hk
  simp

/-- **A real capacitance generalizes the rebuilt netlist.** For a well-formed netlist with a
capacitor on branch `b`, a rational `C > 0` and a time set with unique derivatives (such as
`[0, ∞)`), the Kirchhoff trajectories of `c.setCapacitance b C` are exactly the trajectories of
`c` with the real capacitance `↑C` (`IsTrajectoryOnWithCapacitance`), the branch currents being
indexed by the branches of `c`. -/
theorem isTrajectoryOn_setCapacitance_iff (hc : c.check = true) (hb : b < c.branches.length)
    (h : c.capacitance? b = some C₀) (hC : 0 < C) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin (c.setCapacitance b C).branches.length → ℝ} :
    (c.setCapacitance b C).IsTrajectoryOn u φ i s ↔
      c.IsTrajectoryOnWithCapacitance b C u φ
        (fun t j => i t (Fin.cast (by simp [setCapacitance]) j)) s := by
  have hN : (c.setCapacitance b C).size = c.size := size_setCapacitance
  refine (isTrajectoryOn_iff (check_setCapacitance hc hb hC) hs).trans ?_
  refine Iff.trans ?_ (isSolutionOn_cast hN (S' := (c.setCapacitance b C).mna) ?_ ?_ ?_ ?_)
  · exact iff_of_eq (congrArg (fun z => (c.setCapacitance b C).mna.IsSolutionOn u z s)
      (funext fun t => (append_cast _ hN (φ t) (i t)).symm))
  · intro r j
    have hr : (r : ℕ) < c.size := hN ▸ r.is_lt
    rw [E_apply, eEntry_setCapacitance hb h, mnaWithCapacitance_E h]
    simp only [Matrix.add_apply, Matrix.smul_apply, realOfSparse, Matrix.map_apply,
      ofSparse_apply, Fin.val_cast, sparseGet_eSparse hr, sparseGet_capacitanceRows, smul_eq_mul]
    push_cast
    rfl
  · intro r j
    change _ = c.mna.F _ _
    rw [F_apply, F_apply, fEntry_setCapacitance hb h]
    rfl
  · intro r q
    change _ = c.mna.G _ _
    rw [G_apply, gEntry_setCapacitance hb h]
    exact (G_apply (Fin.cast hN r) q).symm
  · intro r
    change _ = c.mna.b _
    rw [b_apply, b_apply, bEntry_setCapacitance hb h]
    rfl

end Netlist

end Cslib.Electrical
