/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced

/-!
# Direct rational certificate check for Brune's condition

Defines `Text.Decomposition.residualRow`, `Text.Decomposition.checkPaired`, and the generator
`Text.Decomposition.pairedCert`, and proves `Text.Decomposition.paired_of_checkPaired`: if
`checkPaired` accepts a multiplier certificate over `ℚ`, the wiring satisfies
`Text.Decomposition.Paired` at zero input.

## Main definitions

* `Cslib.Electrical.Text.Decomposition.readCoeff`,
  `Cslib.Electrical.Text.Decomposition.residualCoeff`,
  `Cslib.Electrical.Text.Decomposition.residualRow`.
* `Cslib.Electrical.Text.Decomposition.checkPaired`,
  `Cslib.Electrical.Text.Decomposition.pairedCert`.

## Main results

* `Cslib.Electrical.Text.Decomposition.paired_of_checkPaired`: soundness of the direct pairing
  check.
-/

public section

open Finset Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical.Text.Decomposition

variable {N : ParsedNetlist} {D : Decomposition} {n : ℕ} {m : Fin D.parts.length → ℕ}

/-- The coefficient of the current of local branch `l` in the current that the port `p` is read
to carry: the terminal current at its positive terminal, or minus the terminal current at its
negative terminal when the positive one is the ground. -/
@[expose] def readCoeff (c : Netlist) (p : Port) (l : ℕ) : ℚ :=
  if p.pos ≠ 0 then (c.branch l).incidence p.pos else -(c.branch l).incidence p.neg

/-- The coefficient of the current of local branch `l` in the **circulating current** at local
node `x`: the terminal current at `x` minus the current that the ports, carrying the currents
read by `readCoeff`, inject at `x`. -/
@[expose] def residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x l : ℕ) : ℚ :=
  (c.branch l).incidence x -
    (List.ofFn fun j : Fin m => (ports j).incidence x * readCoeff c (ports j) l).sum

/-- The row, over the unknowns of the joined netlist `N` with its ports `G` driven, of the
circulating current of part `P` at its local node `x`: the part's branch currents are read at the
global positions of its branch map. -/
@[expose] def residualRow (N : Netlist) {n : ℕ} (G : Fin n → Port) (P : DecompositionPart)
    {m : ℕ} (ports : Fin m → Port) (x : ℕ) : List ℚ :=
  List.ofFn fun col : Fin (N.withPorts G).size =>
    if (N.withPorts G).nodes ≤ col ∧ (col : ℕ) - (N.withPorts G).nodes < N.branches.length then
      (List.ofFn fun l : Fin P.netlist.branches.length =>
        if P.branchMap.getD l 0 = (col : ℕ) - (N.withPorts G).nodes then
          residualCoeff P.netlist ports x l else 0).sum
    else 0

variable (N D) in
/-- **The direct check of Brune's condition**, with zero input. For every part `r` and every local
node `k + 1`, the certificate gives multipliers `w` (one per equation of the joined netlist with
its ports driven, `F z + b = 0`) with `wᵀ F` equal to the row of the circulating current and
`wᵀ b = 0`. Then the circulating current is `wᵀ F z = -wᵀ b = 0` at every operating point. -/
@[expose] def checkPaired {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) (W : List (List (List ℚ))) : Bool :=
  (List.finRange D.parts.length).all fun r => (List.finRange (D.part r).netlist.nodes).all fun k =>
    let c' := N.netlist.withPorts G
    let w := (W.getD r []).getD k []
    isZeroRows 1 c'.size (rowsMap₂ (· - ·) 1 c'.size (rowsMul 1 c'.size c'.size [w] c'.fRows)
        [residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)]) &&
      sumIsZero 1 (rowsMulVec 1 c'.size [w] c'.bList) []

variable (N D) in
/-- **The generator** (untrusted) of the multipliers for `checkPaired`: for each part and local
node, a solution of `Fᵀ w = row` by Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`). -/
@[expose] def pairedCert {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) : List (List (List ℚ)) :=
  let c' := N.netlist.withPorts G
  let Ft : RatTable := ⟨c'.size, c'.size, ListMatrix.transpose c'.size c'.fRows⟩
  (List.finRange D.parts.length).map fun r => (List.finRange (D.part r).netlist.nodes).map fun k =>
    ((ratSolve ⟨Ft, residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)⟩).solution
      ).getD []

private theorem getD_ofFn {k : ℕ} (e : Fin k → ℚ) (j : Fin k) : (List.ofFn e).getD j 0 = e j := by
  simp [List.getD_eq_getElem?_getD]

/-- The circulating current of a part at a local node, in terms of its terminal currents. -/
private theorem sum_residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x : ℕ)
    (i : Fin c.branches.length → ℝ) :
    ∑ l : Fin c.branches.length, (residualCoeff c ports x l : ℝ) * i l =
      c.terminalCurrent i x - Port.injection ports (fun j =>
        if (ports j).pos ≠ 0 then c.terminalCurrent i (ports j).pos
        else -c.terminalCurrent i (ports j).neg) x := by
  simp only [residualCoeff, readCoeff, List.sum_ofFn, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    sub_mul, Finset.sum_sub_distrib, Netlist.terminalCurrent, Port.injection, Netlist.branch_eq,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [Rat.cast_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The row of the circulating current, applied to the unknowns of the joined netlist with its
ports driven, is the circulating current of the restricted part currents. -/
private theorem residualRow_mulVec {G : Fin n → Port} (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (x : ℕ) {φ : Fin (N.netlist.withPorts G).nodes → ℝ}
    {i' : Fin (N.netlist.withPorts G).branches.length → ℝ} :
    (realOfRows 1 (N.netlist.withPorts G).size [residualRow N.netlist G (D.parts.get r) ports x]
        *ᵥ Fin.append φ i') 0 =
      ∑ l : Fin (D.part r).netlist.branches.length,
        (residualCoeff (D.part r).netlist ports x l : ℝ) *
        D.restrictCur (fun _ => Netlist.innerCurrents G i') r 0 l := by
  classical
  have hent : ∀ col : Fin (N.netlist.withPorts G).size,
      realOfRows 1 (N.netlist.withPorts G).size
          [residualRow N.netlist G (D.parts.get r) ports x] 0 col =
        ∑ l : Fin (D.part r).netlist.branches.length,
          if (N.netlist.withPorts G).nodes ≤ col ∧
              (col : ℕ) - (N.netlist.withPorts G).nodes < N.netlist.branches.length ∧
              (D.parts.get r).branchMap.getD l 0 = (col : ℕ) - (N.netlist.withPorts G).nodes
          then (residualCoeff (D.part r).netlist ports x l : ℝ) else 0 := by
    intro col
    simp only [realOfRows, Matrix.map_apply, ofLists_apply, ofList_apply, Fin.val_zero,
      List.getD_cons_zero, residualRow, getD_ofFn]
    split_ifs with hc
    · rw [List.sum_ofFn, Rat.cast_sum]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [hc.1, hc.2, true_and, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero]
        rfl
    · rw [Rat.cast_zero]
      exact (Finset.sum_eq_zero fun l _ => ite_eq_right fun h' => hc ⟨h'.1, h'.2.1⟩).symm
  simp only [mulVec, dotProduct, hent, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [restrictCur, ite_mul, zero_mul]
  split_ifs with hb
  · rw [Finset.sum_eq_single_of_mem
      ⟨(N.netlist.withPorts G).nodes + (D.parts.get r).branchMap.getD l 0,
        by
          have hlen := Netlist.length_withPorts (c := N.netlist) G
          simp only [Netlist.size]
          omega⟩
      (mem_univ _) fun col _ hne =>
        ite_eq_right fun ⟨h1, _, h3⟩ => hne (Fin.ext (by simp only; omega))]
    rw [ite_eq_left ⟨by simp, by simpa using hb, by simp⟩]
    congr 1
    have h0 : (D.parts.get r).branchMap.getD l 0 < (N.netlist.withPorts G).branches.length := by
      have := Netlist.length_withPorts (c := N.netlist) G
      omega
    exact Fin.append_right φ i' ⟨_, h0⟩
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun col _ => ite_eq_right fun ⟨_, h2, h3⟩ => hb (h3 ▸ h2)

/-- **Soundness of the direct check.** If `checkPaired` accepts a certificate, the wiring keeps
the parts' port currents paired at every DC operating point with zero input. -/
theorem paired_of_checkPaired (hN : N.netlist.check = true)
    {G : Fin n → Port} (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {W : List (List (List ℚ))} (hW : checkPaired N D ports G W = true) :
    Paired N D ports G 0 := by
  intro φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  refine ⟨fun j => if (ports r j).pos ≠ 0 then tc (ports r j).pos else -tc (ports r j).neg,
    fun k => ?_⟩
  obtain ⟨i', hi', hI'⟩ := Netlist.exists_withPorts_currents (c := N.netlist) G i I
  have hop' := (Netlist.isOperatingPoint_withPorts_iff hN hG).2 ⟨hi' ▸ hop, hI'⟩
  have hc' := Netlist.withPorts_check hN hG
  replace hop' := (Netlist.isOperatingPoint_iff hc').1 hop'
  erw [mulVec_zero, add_zero] at hop'
  simp only [checkPaired, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    at hW
  obtain ⟨h1, h2⟩ := hW r k
  have h1' := realOfRows_eq_zero h1
  rw [← realOfRows_sub, ← realOfRows_mul] at h1'
  have h2' : realOfRows 1 (N.netlist.withPorts G).size [((W.getD r []).getD k [])] *ᵥ
      realOfList _ (N.netlist.withPorts G).bList = 0 :=
    realOfRows_mulVec_eq_zero_of_sumIsZero h2
  have key := congrArg (fun M => (M *ᵥ Fin.append (Fin.append φ I) i') 0) (sub_eq_zero.1 h1')
  beta_reduce at key
  erw [← mulVec_mulVec] at key
  erw [eq_neg_of_add_eq_zero_left hop', mulVec_neg, h2', neg_zero, residualRow_mulVec,
    hi'] at key
  have := sum_residualCoeff (D.part r).netlist (ports r) ((k : ℕ) + 1)
    (D.restrictCur (fun _ => i) r 0)
  rw [← key] at this
  simp only [Pi.zero_apply] at this
  linarith

end Cslib.Electrical.Text.Decomposition
