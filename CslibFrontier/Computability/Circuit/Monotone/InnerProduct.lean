/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Tactic.FinCases

/-!
# A monotone extension of inner product modulo two

Each party supplies a string followed by its complement. The circuit has four independent
input blocks, and monotonicity holds on the whole cube. On complementary inputs each pair of
wires carries a bit and its negation. The leaves compute products and the internal nodes compute
XOR, in both polarities. A balanced tree combines these pairs with linear size and logarithmic
depth.

## Main results

* `Cslib.Circuits.Monotone.exists_dualRail_dotProduct` constructs the extension for every length.
-/

public section

namespace Cslib.Circuits.Monotone

private def rails (b : Bool) : Fin 2 → Bool := ![b, !b]

private def xorRails : Circuit signature (2 + 2) 2 :=
  let term (i j k l : Fin 4) :=
    (Circuit.oneGate (σ := signature) Op.or ![0, 1]).comp
      ((Circuit.oneGate (σ := signature) Op.and ![i, j]).append
        (Circuit.oneGate (σ := signature) Op.and ![k, l]))
  (term 0 3 1 2).append (term 0 2 1 3)

private theorem eval_xorRails (a b : Bool) :
    xorRails.eval interpretation (Fin.append (rails a) (rails b)) = rails (a + b) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> rfl

private theorem depth_xorRails : xorRails.depth ≤ 2 := by
  circuit_bound [xorRails]

private def productRails {n : ℕ} (i : Fin n) :
    Circuit signature ((n + n) + (n + n)) 2 :=
  (Circuit.oneGate (σ := signature) Op.and
    ![Fin.castAdd (n + n) (Fin.castAdd n i), Fin.natAdd (n + n) (Fin.castAdd n i)]).append
    (Circuit.oneGate (σ := signature) Op.or
      ![Fin.castAdd (n + n) (Fin.natAdd n i), Fin.natAdd (n + n) (Fin.natAdd n i)])

private theorem eval_productRails {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    (productRails i).eval interpretation
      (Fin.append (Fin.append x (fun i => !x i)) (Fin.append y (fun i => !y i))) =
      rails (x i * y i) := by
  funext j
  rw [productRails, Circuit.eval_append]
  fin_cases j
  · erw [Fin.append_left _ _ (0 : Fin 1)]
    simp only [Circuit.eval_oneGate, interpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.append_left, Fin.append_right]
    rfl
  · erw [Fin.append_right _ _ (0 : Fin 1)]
    simp only [Circuit.eval_oneGate, interpretation_or, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.append_left, Fin.append_right]
    cases x i <;> cases y i <;> rfl

private def zeroRails (m : ℕ) : Circuit signature m 2 :=
  (Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0).append
    (Circuit.oneGate (σ := signature) (Op.const true) Fin.elim0)

private theorem eval_balanced_xorRails {m : ℕ} (v : Fin m → Bool)
    (cs : List (Circuit signature m 2))
    (h : ∀ c ∈ cs, c.eval interpretation v = rails (c.eval interpretation v 0)) :
    (Circuit.balanced xorRails (zeroRails m) cs).eval interpretation v =
      rails (cs.map (fun c => c.eval interpretation v 0)).sum := by
  rw [Circuit.eval_balanced]
  refine List.balancedFold_induction
    (p := fun (l : List (Circuit signature m 2)) u =>
      (∀ c ∈ l, c.eval interpretation v = rails (c.eval interpretation v 0)) →
      u = rails (l.map (fun c => c.eval interpretation v 0)).sum)
    ?_ ?_ ?_ cs h
  · intro _
    funext i
    fin_cases i <;> rfl
  · intro c hc
    simpa using hc c (by simp)
  · intro s t a b _ _ ha hb hst
    rw [ha (fun c hc => hst c (List.mem_append_left _ hc)),
      hb (fun c hc => hst c (List.mem_append_right _ hc)),
      eval_xorRails, List.map_append, List.sum_append]

/-- A monotone circuit of linear size and logarithmic depth agrees with the inner product
modulo two on inputs consisting of each string followed by its complement. -/
theorem exists_dualRail_dotProduct (n : ℕ) :
    ∃ C : Circuit signature ((n + n) + (n + n)) 1,
      C.size ≤ 8 * n + 2 ∧ C.depth ≤ 1 + 2 * Nat.clog 2 n ∧
      ∀ x y : Fin n → Bool, C.eval interpretation
        (Fin.append (Fin.append x (fun i => !x i)) (Fin.append y (fun i => !y i))) 0 = x ⬝ᵥ y := by
  let terms := List.ofFn (productRails (n := n))
  let c := Circuit.balanced xorRails (zeroRails _) terms
  refine ⟨(Circuit.wiring signature (fun _ => 0)).comp c, ?_, ?_, ?_⟩
  · rw [Circuit.size_comp, Circuit.size_wiring, Nat.add_zero]
    apply (Circuit.size_balanced_le _ _ _).trans
    simp only [terms, List.map_ofFn, List.sum_ofFn, Function.comp_apply, productRails,
      List.length_ofFn, zeroRails, xorRails, Circuit.size_append, Circuit.size_comp,
      Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · apply (Circuit.depth_comp_le _ _).trans
    rw [Circuit.depth_wiring, Nat.zero_add]
    have hterms : ∀ d ∈ terms, d.depth ≤ 1 := by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      circuit_bound [productRails]
    apply (Circuit.depth_balanced_le _ _ hterms (fun _ => by circuit_bound [zeroRails])).trans
    rw [show terms.length = n from List.length_ofFn]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ depth_xorRails) 1
  · intro x y
    rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
    unfold c
    rw [eval_balanced_xorRails]
    · simp only [terms, List.map_ofFn, List.sum_ofFn, Function.comp_apply, eval_productRails,
        dotProduct]
      rfl
    · intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      rw [eval_productRails]
      rfl

end Cslib.Circuits.Monotone
