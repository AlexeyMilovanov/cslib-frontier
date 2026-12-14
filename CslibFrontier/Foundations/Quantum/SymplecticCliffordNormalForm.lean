/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.PauliStoneVonNeumann
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Clifford Normal Form for Hyperbolic Pauli Pairs

This module proves the symplectic Clifford normal form for families of `K` pairwise-commuting
hyperbolic Pauli pairs on `n` qubits: every such family `(P₁, P₂)` satisfies `K ≤ n` and admits
a Clifford unitary `U : unitaryGroup (Fin n → Bool) ℂ` mapping `(hermPauliOp (P₁ i), hermPauliOp
(P₂ i))` with **exact `+1` unsigned signs** to either canonical single-qubit `(X_i, Z_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XZ`) or canonical single-qubit `(X_i, Y_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XY`) on the first `K` qubits.

## Proof overview

1. **Symplectic basis completion (`Cslib.Quantum.exists_symplectic_basis_extension`):**
   Using the isotropic centralizer dimension bound (`K ≤ n`) and `𝔽₂`-linear symplectic projection,
   any `K` pairwise-commuting hyperbolic pairs in `(PauliVec n, pauliSymp)` extend to a full
   symplectic basis `(Xvec, Zvec) : Fin n → PauliVec n`.
2. **Clifford unitary via Pauli Stone–von Neumann:**
   Given a full symplectic basis `(Xvec, Zvec)` and signed Hermitian Pauli generators
   `A_j = ± hermPauliOp (Xvec j)`, `B_j = ± hermPauliOp (Zvec j)`, their ordered products
   (`pauliListProd`) form a `PauliRep (Fin n) (Fin n → Bool)`. Applying
   `PauliRep.exists_unitary_eq_pauli` yields a multiplicity-1 unitary `U` conjugating `A_j ↦ X_j`
   and `B_j ↦ Z_j` with exact `+1` signs. Because `(Xvec, Zvec)` spans `PauliVec n`, every Pauli
   operator is conjugated to a signed Pauli operator, certifying `IsCliffordUnitary U`.
3. **Canonical `(X, Z)` and `(X, Y)` normal forms:**
   Setting `A_j = hermPauliOp (Xvec j)` and `B_j = hermPauliOp (Zvec j)` yields
   `exists_clifford_hyperbolic_XZ`; replacing the first `K` generators `B_i` with
   `(-i) • (hermPauliOp (P₁ i) * hermPauliOp (P₂ i))` yields `exists_clifford_hyperbolic_XY`.

## Main results

* `Cslib.Quantum.exists_symplectic_basis_extension`:
  symplectic basis completion for `K` pairwise-commuting hyperbolic pairs in `PauliVec n`.
* `Cslib.Quantum.exists_clifford_hyperbolic_XZ`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Z_i)` with `+1`
  signs on the first `K` qubits.
* `Cslib.Quantum.exists_clifford_hyperbolic_XY`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Y_i)` with `+1`
  signs on the first `K` qubits.
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker

/-! ### 1. Symplectic bilinear form helpers and basis completion -/

/-- A linear combination of Paulis symplectic-orthogonal to `w` is symplectic-orthogonal to `w`. -/
theorem pauliSymp_sum_smul_eq_zero {n m : ℕ} (c : Fin m → ZMod 2)
    (V : Fin m → PauliVec n) (w : PauliVec n) (hw : ∀ i, pauliSymp (V i) w = 0) :
    pauliSymp (∑ i : Fin m, c i • V i) w = 0 := by
  rw [pauliSymp_sum_left]
  exact Finset.sum_eq_zero fun i _ => by rw [pauliSymp_smul_left, hw i, mul_zero]

/-- Symplectic pairing of a linear combination `∑ i, c i • V i` with a dual vector `w` pairing
nontrivially only with `V j` extracts the `j`-th coefficient `c j`. -/
theorem pauliSymp_sum_smul_eq_single {n m : ℕ} (c : Fin m → ZMod 2)
    (V : Fin m → PauliVec n) (j : Fin m) (w : PauliVec n)
    (h1 : pauliSymp (V j) w = 1) (h0 : ∀ i, i ≠ j → pauliSymp (V i) w = 0) :
    pauliSymp (∑ i : Fin m, c i • V i) w = c j := by
  rw [pauliSymp_sum_left, Finset.sum_eq_single j]
  · rw [pauliSymp_smul_left, h1, mul_one]
  · intro i _ hij; rw [pauliSymp_smul_left, h0 i hij, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma hyperbolic_card_le {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    K ≤ n := by
  have h := isotropic_centralizer_dim_le P₁ P₂ hpair
    (fun i j hij => ⟨(hcomm i j hij).1, (hcomm i j hij).2.1⟩) ⊥
    (fun p hp _ _ => by rw [(Submodule.mem_bot (ZMod 2)).mp hp, pauliSymp_zero_left])
    Finset.univ (fun i _ q hq => by
      rw [(Submodule.mem_bot (ZMod 2)).mp hq, pauliSymp_zero_left, pauliSymp_zero_left]
      exact ⟨rfl, rfl⟩)
  rwa [finrank_bot, zero_add, Finset.card_univ, Fintype.card_fin] at h

private lemma exists_nonzero_symp_orth {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n) :
    ∃ u : PauliVec n, u ≠ 0 ∧ ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 := by
  let Φ : PauliVec n →ₗ[ZMod 2] (Fin K → ZMod 2) × (Fin K → ZMod 2) :=
    { toFun := fun p => (fun i => pauliSymp p (P₁ i), fun i => pauliSymp p (P₂ i))
      map_add' := fun p q => Prod.ext (funext fun i => pauliSymp_add_left p q (P₁ i))
        (funext fun i => pauliSymp_add_left p q (P₂ i))
      map_smul' := fun c p => Prod.ext (funext fun i => pauliSymp_smul_left c p (P₁ i))
        (funext fun i => pauliSymp_smul_left c p (P₂ i)) }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, finrank_pauliVec] at hrk
    have hle : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * K :=
      (Submodule.finrank_le _).trans_eq (by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega)
    omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have h0 := LinearMap.mem_ker.mp hu_ker
  exact ⟨u, hu_ne, fun i => ⟨congrFun (congrArg Prod.fst h0) i, congrFun (congrArg Prod.snd h0) i⟩⟩

private lemma exists_hyperbolic_step {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ u v : PauliVec n, pauliSymp u v = 1 ∧
      ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 ∧
        pauliSymp v (P₁ i) = 0 ∧ pauliSymp v (P₂ i) = 0 := by
  obtain ⟨u, hu_ne, hu_orth⟩ := exists_nonzero_symp_orth hKlt P₁ P₂
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : PauliVec n, pauliSymp u v₀ = 1 := by
    by_contra hall; push Not at hall
    exact hu_ne (pauliSymp_nondeg fun q => ZMod.ne_one_iff_eq_zero.mp (hall q))
  let v : PauliVec n :=
    v₀ + (∑ i : Fin K, pauliSymp v₀ (P₂ i) • P₁ i) + ∑ i : Fin K, pauliSymp v₀ (P₁ i) • P₂ i
  have hv_P1 (j : Fin K) : pauliSymp v (P₁ j) = 0 := by
    dsimp only [v]
    rw [pauliSymp_add_left, pauliSymp_add_left,
      pauliSymp_sum_smul_eq_zero _ P₁ (P₁ j) fun i =>
        if hij : i = j then hij ▸ pauliSymp_self _ else (hcomm i j hij).1,
      add_zero,
      pauliSymp_sum_smul_eq_single _ P₂ j (P₁ j) (by rw [pauliSymp_comm, hpair j])
        fun i hij => by rw [pauliSymp_comm, (hcomm j i hij.symm).2.1],
      CharTwo.add_self_eq_zero]
  have hv_P2 (j : Fin K) : pauliSymp v (P₂ j) = 0 := by
    dsimp only [v]
    rw [pauliSymp_add_left, pauliSymp_add_left,
      pauliSymp_sum_smul_eq_single _ P₁ j (P₂ j) (hpair j) fun i hij => (hcomm i j hij).2.1,
      pauliSymp_sum_smul_eq_zero _ P₂ (P₂ j) fun i =>
        if hij : i = j then hij ▸ pauliSymp_self _ else (hcomm i j hij).2.2,
      add_zero, CharTwo.add_self_eq_zero]
  have huv : pauliSymp u v = 1 := by
    dsimp only [v]
    rw [pauliSymp_add_right, pauliSymp_add_right,
      pauliSymp_comm u (∑ i : Fin K, pauliSymp v₀ (P₂ i) • P₁ i),
      pauliSymp_comm u (∑ i : Fin K, pauliSymp v₀ (P₁ i) • P₂ i),
      pauliSymp_sum_smul_eq_zero _ P₁ u fun i => by rw [pauliSymp_comm, (hu_orth i).1],
      pauliSymp_sum_smul_eq_zero _ P₂ u fun i => by rw [pauliSymp_comm, (hu_orth i).2],
      add_zero, add_zero, hv₀]
  exact ⟨u, v, huv, fun i => ⟨(hu_orth i).1, (hu_orth i).2, hv_P1 i, hv_P2 i⟩⟩

private lemma exists_symplectic_basis_aux {n : ℕ} :
    ∀ d K : ℕ, ∀ (hK : K + d = n) (P₁ P₂ : Fin K → PauliVec n),
      (∀ i, pauliSymp (P₁ i) (P₂ i) = 1) →
      (∀ i j, i ≠ j →
        pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) →
      ∃ (Xvec Zvec : Fin n → PauliVec n),
        (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₁ i ∧
          Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₂ i) ∧
        (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
        (∀ j k : Fin n, j ≠ k →
          pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
            pauliSymp (Zvec j) (Zvec k) = 0) := by
  intro d; induction d with
  | zero =>
    intro K hK P₁ P₂ hpair hcomm
    obtain rfl : K = n := by omega
    exact ⟨P₁, P₂, fun _ => ⟨rfl, rfl⟩, hpair, hcomm⟩
  | succ d ih =>
    intro K hK P₁ P₂ hpair hcomm
    obtain ⟨u, v, huv, horth⟩ := exists_hyperbolic_step (by omega : K < n) P₁ P₂ hpair hcomm
    let P₁' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₁ ⟨i.val, h⟩ else u
    let P₂' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₂ ⟨i.val, h⟩ else v
    have hpair' : ∀ i : Fin (K + 1), pauliSymp (P₁' i) (P₂' i) = 1 := fun i => by
      dsimp only [P₁', P₂']; split_ifs with h
      · exact hpair ⟨i.val, h⟩
      · exact huv
    have hcomm' : ∀ i j : Fin (K + 1), i ≠ j →
        pauliSymp (P₁' i) (P₁' j) = 0 ∧ pauliSymp (P₁' i) (P₂' j) = 0 ∧
          pauliSymp (P₂' i) (P₂' j) = 0 := fun i j hij => by
      dsimp only [P₁', P₂']; split_ifs with hi hj hj
      · exact hcomm ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun h =>
          hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      · rw [pauliSymp_comm _ u, pauliSymp_comm _ v, pauliSymp_comm _ v]
        exact ⟨(horth ⟨i.val, hi⟩).1, (horth ⟨i.val, hi⟩).2.2.1, (horth ⟨i.val, hi⟩).2.2.2⟩
      · exact ⟨(horth ⟨j.val, hj⟩).1, (horth ⟨j.val, hj⟩).2.1, (horth ⟨j.val, hj⟩).2.2.2⟩
      · exact absurd (Fin.ext (by omega)) hij
    obtain ⟨Xvec, Zvec, hext, hbp, hbc⟩ := ih (K + 1) (by omega) P₁' P₂' hpair' hcomm'
    refine ⟨Xvec, Zvec, fun i => ?_, hbp, hbc⟩
    simpa only [P₁', P₂', i.isLt, ↓reduceDIte] using hext ⟨i.val, by omega⟩

/-- **Symplectic Basis Completion:** Every family of `K` pairwise-commuting hyperbolic Pauli pairs
on `n` qubits satisfies `K ≤ n` and extends to a full symplectic basis `(Xvec, Zvec)` of
`PauliVec n`. -/
theorem exists_symplectic_basis_extension {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (Xvec Zvec : Fin n → PauliVec n),
      (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₁ i ∧
        Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₂ i) ∧
      (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
      (∀ j k : Fin n, j ≠ k →
        pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
          pauliSymp (Zvec j) (Zvec k) = 0) := by
  have hKn : K ≤ n := hyperbolic_card_le P₁ P₂ hpair hcomm
  obtain ⟨Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_aux (n - K) K (by omega) P₁ P₂ hpair hcomm
  exact ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩

/-! ### 2. Ordered Pauli products and Clifford unitary from a symplectic Pauli representation -/

private lemma unitary_conj_mul {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    U.val * (M * N) * U.valᴴ = (U.val * M * U.valᴴ) * (U.val * N * U.valᴴ) := by
  have hU1 : U.valᴴ * U.val = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hU1, Matrix.one_mul]

private lemma pauliListProd_eq_one_of_forall_false {n : ℕ}
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : Fin n → Bool) (l : List (Fin n)) (ha : ∀ j ∈ l, a j = false) :
    pauliListProd M a l = 1 := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [pauliListProd, ha j List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      Matrix.one_mul, ih fun k hk => ha k (List.mem_cons_of_mem j hk)]

private lemma pauliListProd_isHermitian {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : ∀ j, (M j).IsHermitian) (hC : ∀ j k, M j * M k = M k * M j)
    (a : Fin n → Bool) (l : List (Fin n)) : (pauliListProd M a l).IsHermitian := by
  induction l with
  | nil => exact Matrix.isHermitian_one
  | cons j js ih =>
    rw [pauliListProd, IsHermitian, conjTranspose_mul, ih.eq]
    cases haj : a j
    · simp only [Bool.false_eq_true, ↓reduceIte, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    · simp only [↓reduceIte, (hH j).eq]
      exact (pauliListProd_comm a js fun k _ => hC j k).symm

private lemma pauliListProd_single {n : ℕ}
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (k : Fin n) (l : List (Fin n)) (hnodup : l.Nodup) (hk : k ∈ l) :
    pauliListProd M (Pi.single k true) l = M k := by
  induction l with
  | nil => exact absurd hk List.not_mem_nil
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    simp only [pauliListProd]
    by_cases hjk : j = k
    · subst hjk
      have hrest : pauliListProd M (Pi.single j true) js = 1 :=
        pauliListProd_eq_one_of_forall_false M _ js fun r hr =>
          (Pi.single_eq_of_ne (M := fun _ => Bool) (fun h : r = j => hnodup.1 (h ▸ hr)) true).trans
            rfl
      rw [Pi.single_eq_same, ite_eq_left rfl, hrest, Matrix.mul_one]
    · rw [show (Pi.single k true : Fin n → Bool) j = false from
          Pi.single_eq_of_ne (M := fun _ => Bool) hjk true,
        ite_eq_right Bool.false_ne_true, Matrix.one_mul,
        ih hnodup.2 ((List.mem_cons.mp hk).resolve_left (Ne.symm hjk))]

private lemma mul_pauliListProd_sign {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {s : Fin n → Bool}
    (hcomm : ∀ j, N * M j = (signVal (s j) : ℂ) • (M j * N))
    (a : Fin n → Bool) (l : List (Fin n)) :
    N * pauliListProd M a l =
      (signVal (l.map fun j => a j * s j).sum : ℂ) • (pauliListProd M a l * N) := by
  induction l with
  | nil =>
    simp only [pauliListProd, List.map_nil, List.sum_nil, Bool.zero_eq_false, signVal_false,
      Complex.ofReal_one, one_smul, Matrix.mul_one, Matrix.one_mul]
  | cons j js ih =>
    simp only [pauliListProd, List.map_cons, List.sum_cons]
    have hstep : N * (if a j then M j else 1) =
        (signVal (a j * s j) : ℂ) • ((if a j then M j else 1) * N) := by
      cases a j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.mul_eq_and, Bool.false_and,
          signVal_false, Complex.ofReal_one, one_smul, Matrix.mul_one, Matrix.one_mul]
      · simpa only [↓reduceIte, Bool.mul_eq_and, Bool.true_and] using hcomm j
    rw [← Matrix.mul_assoc, hstep, Matrix.smul_mul, Matrix.mul_assoc, ih, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    congr 1; exact_mod_cast (signVal_xor (a j * s j) _).symm

private lemma pauliListProd_mul_pauliListProd_sign {n : ℕ}
    {A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hanti : ∀ k j, B k * A j = (signVal (decide (j = k)) : ℂ) • (A j * B k))
    (a b : Fin n → Bool) :
    pauliListProd B b (List.finRange n) * pauliListProd A a (List.finRange n) =
      (signVal (a ⬝ᵥ b) : ℂ) •
        (pauliListProd A a (List.finRange n) * pauliListProd B b (List.finRange n)) := by
  have hB (k : Fin n) : B k * pauliListProd A a (List.finRange n) =
      (signVal (a k) : ℂ) • (pauliListProd A a (List.finRange n) * B k) := by
    have h := mul_pauliListProd_sign (hanti k) a (List.finRange n)
    rwa [← Fin.sum_univ_def, Finset.sum_eq_single k
      (fun j _ hjk => by
        simp only [hjk, decide_false, Bool.mul_eq_and, Bool.and_false, Bool.zero_eq_false])
      (fun hm => absurd (Finset.mem_univ k) hm), decide_eq_true rfl, Bool.mul_eq_and,
      Bool.and_true] at h
  have hA (k : Fin n) : pauliListProd A a (List.finRange n) * B k =
      (signVal (a k) : ℂ) • (B k * pauliListProd A a (List.finRange n)) := by
    rw [hB k, smul_smul, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul]
  have hAB := mul_pauliListProd_sign hA b (List.finRange n)
  rw [← Fin.sum_univ_def, show (∑ j : Fin n, b j * a j) = a ⬝ᵥ b from dotProduct_comm b a] at hAB
  rw [hAB, smul_smul, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul]

private lemma pauliMulPhase_ne_zero {n : ℕ} (p q : PauliVec n) : pauliMulPhase p q ≠ 0 := by
  rcases pauliMulPhase_mem p q with h | h | h | h <;> rw [h] <;> norm_num [Complex.I_ne_zero]

private lemma pauliListProd_exists_pauli_phase {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (v : Fin n → PauliVec n)
    (hM : ∀ j, ∃ s : Bool, M j = (if s then (-1 : ℂ) else 1) • hermPauliOp (v j))
    (a : Fin n → Bool) (l : List (Fin n)) :
    ∃ c : ℂ, c ≠ 0 ∧ pauliListProd M a l =
        c • hermPauliOp (l.map fun j => if a j then v j else 0).sum := by
  induction l with
  | nil =>
    exact ⟨1, one_ne_zero, by
      simp only [pauliListProd, List.map_nil, List.sum_nil, hermPauliOp_zero, one_smul]⟩
  | cons j js ih =>
    obtain ⟨c₂, hc₂, hjs⟩ := ih
    simp only [pauliListProd, List.map_cons, List.sum_cons]
    cases a j
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, zero_add]; exact ⟨c₂, hc₂, hjs⟩
    · simp only [↓reduceIte]
      obtain ⟨s, hs⟩ := hM j
      have hs_ne : (if s then (-1 : ℂ) else 1) ≠ 0 := by cases s <;> norm_num
      refine ⟨(if s then (-1 : ℂ) else 1) * c₂ * pauliMulPhase (v j)
          (js.map fun j => if a j then v j else 0).sum,
        mul_ne_zero (mul_ne_zero hs_ne hc₂) (pauliMulPhase_ne_zero _ _), ?_⟩
      rw [hs, hjs, Matrix.smul_mul, Matrix.mul_smul, hermPauliOp_mul, smul_smul, smul_smul]

private lemma pauliVec_symplectic_decomp {n : ℕ} (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (p : PauliVec n) :
    let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
    let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
    p = ((List.finRange n).map fun j => if a j then Xvec j else 0).sum +
        ((List.finRange n).map fun j => if b j then Zvec j else 0).sum := by
  intro a b
  let S : PauliVec n → PauliVec n := fun x =>
    (∑ j : Fin n, x.1 j • Xvec j) + ∑ j : Fin n, x.2 j • Zvec j
  let Ψ : PauliVec n → PauliVec n := fun q =>
    (fun j => pauliSymp q (Zvec j), fun j => pauliSymp q (Xvec j))
  have hΨS (x : PauliVec n) : Ψ (S x) = x := Prod.ext
    (funext fun k => by
      simp only [Ψ, S, pauliSymp_add_left,
        pauliSymp_sum_smul_eq_single _ Xvec k (Zvec k) (hbp k) fun j h => (hbc j k h).2.1,
        pauliSymp_sum_smul_eq_zero _ Zvec (Zvec k) fun j =>
          if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).2.2, add_zero])
    (funext fun k => by
      simp only [Ψ, S, pauliSymp_add_left,
        pauliSymp_sum_smul_eq_zero _ Xvec (Xvec k) fun j =>
          if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).1, zero_add,
        pauliSymp_sum_smul_eq_single _ Zvec k (Xvec k) (by rw [pauliSymp_comm, hbp k])
          fun j h => by rw [pauliSymp_comm, (hbc k j h.symm).2.1]])
  have hΨ_inj : Function.Injective Ψ := Finite.injective_iff_surjective.mpr fun x => ⟨S x, hΨS x⟩
  have hite (c : ZMod 2) (v : PauliVec n) : (if decide (c ≠ 0) then v else 0) = c • v := by
    rcases ZMod.eq_zero_or_one c with rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_smul, one_ne_zero, not_false_eq_true, decide_true, one_smul]
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  simp_rw [a, b, hite]
  exact hΨ_inj (hΨS (Ψ p)).symm

private lemma exists_sign_of_smul_hermPauliOp_sq_one {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {c : ℂ} {q : PauliVec n}
    (hM : M = c • hermPauliOp q) (hsq : M * M = 1) :
    ∃ s : Bool, M = (if s then (-1 : ℂ) else 1) • hermPauliOp q := by
  rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self] at hsq
  have h00 : c * c = 1 := by
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
      congrFun (congrFun hsq 0) 0
  rcases mul_eq_zero.mp (by linear_combination h00 : (c - 1) * (c + 1) = 0) with h1 | h2
  · exact ⟨false, by rw [hM, sub_eq_zero.mp h1]; simp only [Bool.false_eq_true, ↓reduceIte]⟩
  · exact ⟨true, by rw [hM, eq_neg_of_add_eq_zero_left h2]; simp only [↓reduceIte]⟩

private lemma exists_unitary_of_pauliRep_fin {n : ℕ} (R : PauliRep (Fin n) (Fin n → Bool)) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ,
      (∀ a : Fin n → Bool, U.val * R.X a * U.valᴴ = pauliXPow a) ∧
      (∀ b : Fin n → Bool, U.val * R.Z b * U.valᴴ = pauliZPow b) := by
  obtain ⟨L, Φ, hΦ1, hΦ2, hRX, hRZ⟩ := R.exists_unitary_eq_pauli
  have hLcard : L.card = 1 := by
    have htr := Matrix.trace_mul_comm Φ Φᴴ
    rw [hΦ2, hΦ1, Matrix.trace_one, Matrix.trace_one, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at htr
    have hnat : 2 ^ n = 2 ^ n * L.card := Nat.cast_injective (by exact_mod_cast htr)
    exact (Nat.mul_right_inj (pow_ne_zero n two_ne_zero)).mp (by omega)
  obtain ⟨l₀_val, hL_eq⟩ := Finset.card_eq_one.mp hLcard
  let l₀ : L := ⟨l₀_val, hL_eq ▸ Finset.mem_singleton_self l₀_val⟩
  have hl_uniq : ∀ l : L, l = l₀ := fun l =>
    Subtype.ext (Finset.mem_singleton.mp (hL_eq ▸ l.property))
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y => Φ x (y, l₀)
  have hVhV : Vᴴ * V = 1 := by
    ext x y
    have h := congrFun (congrFun hΦ1 (x, l₀)) (y, l₀)
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    simp only [Matrix.conjTranspose_apply, Prod.mk.injEq, and_true] at h ⊢
    exact h
  let U : unitaryGroup (Fin n → Bool) ℂ :=
    ⟨Vᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hVhV])⟩
  have hsumL {f : L → ℂ} : ∑ l : L, f l = f l₀ :=
    Finset.sum_eq_single l₀ (fun l _ hl => absurd (hl_uniq l) hl)
      fun hm => absurd (Finset.mem_univ l₀) hm
  have hconj (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (hM : M = Φ * (N ⊗ₖ (1 : Matrix L L ℂ)) * Φᴴ) : U.val * M * U.valᴴ = N := by
    have hMV : M = V * N * Vᴴ := by
      rw [hM]; ext x y
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.conjTranspose_apply, hsumL, ↓reduceIte, mul_one]; rfl
    change Vᴴ * M * Vᴴᴴ = N
    rw [Matrix.conjTranspose_conjTranspose, hMV]
    calc Vᴴ * (V * N * Vᴴ) * V = (Vᴴ * V) * N * (Vᴴ * V) := by noncomm_ring
      _ = N := by rw [hVhV, Matrix.one_mul, Matrix.mul_one]
  exact ⟨U, fun a => hconj _ _ (hRX a), fun b => hconj _ _ (hRZ b)⟩

private lemma isCliffordUnitary_of_symplectic_pauliRep {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hA : ∀ j, ∃ s : Bool, A j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Xvec j))
    (hB : ∀ j, ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j))
    {U : unitaryGroup (Fin n → Bool) ℂ}
    (hUX : ∀ a : Fin n → Bool, U.val * pauliListProd A a (List.finRange n) * U.valᴴ = pauliXPow a)
    (hUZ : ∀ b : Fin n → Bool, U.val * pauliListProd B b (List.finRange n) * U.valᴴ = pauliZPow b) :
    IsCliffordUnitary U := by
  intro p
  let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
  let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
  obtain ⟨c₁, hc₁, hXa⟩ := pauliListProd_exists_pauli_phase Xvec hA a (List.finRange n)
  obtain ⟨c₂, hc₂, hZb⟩ := pauliListProd_exists_pauli_phase Zvec hB b (List.finRange n)
  set px := ((List.finRange n).map fun j => if a j then Xvec j else 0).sum
  set pz := ((List.finRange n).map fun j => if b j then Zvec j else 0).sum
  have hmul : hermPauliOp px * hermPauliOp pz = pauliMulPhase px pz • hermPauliOp p := by
    rw [hermPauliOp_mul, ← pauliVec_symplectic_decomp Xvec Zvec hbp hbc p]
  have hc_ne : c₁ * c₂ * pauliMulPhase px pz ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₁ hc₂) (pauliMulPhase_ne_zero px pz)
  let q : PauliVec n := (toZModSpace (Fin n) a, toZModSpace (Fin n) b)
  have hUprod : U.val * (pauliListProd A a (List.finRange n) *
      pauliListProd B b (List.finRange n)) * U.valᴴ = (-Complex.I) ^ yCount q • hermPauliOp q := by
    rw [unitary_conj_mul U, hUX a, hUZ b, hermPauliOp, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, smul_smul,
      show (-Complex.I) ^ yCount q * Complex.I ^ yCount q = 1 by
        rw [← mul_pow]; simp only [neg_mul, Complex.I_mul_I, neg_neg, one_pow], one_smul]
  have hprod : pauliListProd A a (List.finRange n) * pauliListProd B b (List.finRange n) =
      (c₁ * c₂ * pauliMulPhase px pz) • hermPauliOp p := by
    rw [hXa, hZb, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
  have hconj_p : U.val * hermPauliOp p * U.valᴴ =
      ((c₁ * c₂ * pauliMulPhase px pz)⁻¹ * (-Complex.I) ^ yCount q) • hermPauliOp q := by
    rw [hprod, Matrix.mul_smul, Matrix.smul_mul] at hUprod
    simpa only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] using
      congrArg (fun M => (c₁ * c₂ * pauliMulPhase px pz)⁻¹ • M) hUprod
  have hsq : (U.val * hermPauliOp p * U.valᴴ) * (U.val * hermPauliOp p * U.valᴴ) = 1 := by
    rw [← unitary_conj_mul U, hermPauliOp_mul_self, Matrix.mul_one]
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  obtain ⟨s, hs⟩ := exists_sign_of_smul_hermPauliOp_sq_one hconj_p hsq
  exact ⟨q, s, hs⟩

private lemma exists_clifford_of_symplectic_paulis {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hA : ∀ j, ∃ s : Bool, A j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Xvec j))
    (hB : ∀ j, ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j)) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ j : Fin n,
        U.val * A j * U.valᴴ = hermPauliOp (Pi.single j 1, 0) ∧
        U.val * B j * U.valᴴ = hermPauliOp (0, Pi.single j 1) := by
  have hprops (F : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (V : Fin n → PauliVec n)
      (hF : ∀ j, ∃ s : Bool, F j = (if s then (-1 : ℂ) else 1) • hermPauliOp (V j))
      (hV : ∀ j k, j ≠ k → pauliSymp (V j) (V k) = 0) :
      (∀ j, (F j).IsHermitian) ∧ (∀ j, F j * F j = 1) ∧ (∀ j k, F j * F k = F k * F j) :=
    ⟨fun j => by
      obtain ⟨s, hs⟩ := hF j
      rw [hs, IsHermitian, conjTranspose_smul, (hermPauliOp_isHermitian _).eq]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, star_neg, star_one],
     fun j => by
      obtain ⟨s, hs⟩ := hF j
      rw [hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul_neg, one_mul, one_smul],
     fun j k => by
      obtain ⟨s₁, hs₁⟩ := hF j; obtain ⟨s₂, hs₂⟩ := hF k
      have hcomm : pauliSymp (V j) (V k) = 0 :=
        if hjk : j = k then hjk ▸ pauliSymp_self _ else hV j k hjk
      rw [hs₁, hs₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, mul_comm (if s₁ then (-1 : ℂ) else 1), hermPauliOp_mul_comm_iff,
        hcomm, ite_eq_left rfl, one_smul]⟩
  obtain ⟨hAH, hAsq, hAC⟩ := hprops A Xvec hA fun j k hjk => (hbc j k hjk).1
  obtain ⟨hBH, hBsq, hBC⟩ := hprops B Zvec hB fun j k hjk => (hbc j k hjk).2.2
  have hBA (k j : Fin n) : B k * A j = (signVal (decide (j = k)) : ℂ) • (A j * B k) := by
    obtain ⟨s₁, hs₁⟩ := hB k; obtain ⟨s₂, hs₂⟩ := hA j
    rw [hs₁, hs₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul, hermPauliOp_mul_comm_iff, pauliSymp_comm]
    by_cases hjk : j = k
    · subst hjk
      rw [hbp j, ite_eq_right one_ne_zero, decide_eq_true rfl, signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one, smul_smul]
      congr 1; ring
    · rw [(hbc j k hjk).2.1, ite_eq_left rfl, decide_eq_false hjk, signVal_false,
        Complex.ofReal_one, one_smul, one_mul, mul_comm]
  let R : PauliRep (Fin n) (Fin n → Bool) :=
    { X := fun a => pauliListProd A a (List.finRange n)
      Z := fun b => pauliListProd B b (List.finRange n)
      isHermitian_X := fun a => pauliListProd_isHermitian hAH hAC a (List.finRange n)
      isHermitian_Z := fun b => pauliListProd_isHermitian hBH hBC b (List.finRange n)
      X_mul := fun a a' =>
        pauliListProd_mul a a' (List.finRange n) (fun i _ j _ => hAC i j) (fun i _ => hAsq i)
      Z_mul := fun b b' =>
        pauliListProd_mul b b' (List.finRange n) (fun i _ j _ => hBC i j) (fun i _ => hBsq i)
      X_zero := pauliListProd_eq_one_of_forall_false A 0 _ fun _ _ => rfl
      Z_zero := pauliListProd_eq_one_of_forall_false B 0 _ fun _ _ => rfl
      Z_mul_X := fun a b => pauliListProd_mul_pauliListProd_sign hBA a b }
  obtain ⟨U, hUX, hUZ⟩ := exists_unitary_of_pauliRep_fin R
  refine ⟨U, isCliffordUnitary_of_symplectic_pauliRep Xvec Zvec hbp hbc A B hA hB hUX hUZ,
    fun j => ?_⟩
  rw [← pauliListProd_single A j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j),
    ← pauliListProd_single B j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j),
    hUX, hUZ, ← bitEquiv_symm_true, ← toZModSpace_single j true, hermPauliOp_of_X, hermPauliOp_of_Z]
  exact ⟨rfl, rfl⟩

/-! ### 3. Canonical `(X, Z)` and `(X, Y)` Clifford normal forms -/

/-- **Symplectic Clifford Normal Form `(X, Z)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Z_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XZ {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ = hermPauliOp (0, Pi.single ⟨i.val, by omega⟩ 1) := by
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ := exists_symplectic_basis_extension P₁ P₂ hpair hcomm
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec hbp hbc
    (fun j => hermPauliOp (Xvec j)) (fun j => hermPauliOp (Zvec j))
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩)
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩)
  refine ⟨hKn, U, hU, fun i => ?_⟩
  have h1 := hact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
  rwa [(hext i).1, (hext i).2] at h1

private lemma negI_mul_anticomm_pauli_signed {n : ℕ} {p q : PauliVec n}
    (hpq : pauliSymp p q = 1) :
    ∃ s : Bool, (-Complex.I) • (hermPauliOp p * hermPauliOp q) =
      (if s then (-1 : ℂ) else 1) • hermPauliOp (p + q) := by
  have hanti : hermPauliOp q * hermPauliOp p = -(hermPauliOp p * hermPauliOp q) := by
    rw [hermPauliOp_mul_comm_iff, pauliSymp_comm, hpq, ite_eq_right one_ne_zero, neg_one_smul]
  have hsq : ((-Complex.I) • (hermPauliOp p * hermPauliOp q)) *
      ((-Complex.I) • (hermPauliOp p * hermPauliOp q)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    calc -(hermPauliOp p * hermPauliOp q * (hermPauliOp p * hermPauliOp q))
        = -(hermPauliOp p * (hermPauliOp q * hermPauliOp p) * hermPauliOp q) := by noncomm_ring
      _ = (hermPauliOp p * hermPauliOp p) * (hermPauliOp q * hermPauliOp q) := by
            rw [hanti]; noncomm_ring
      _ = 1 := by rw [hermPauliOp_mul_self, hermPauliOp_mul_self, Matrix.mul_one]
  exact exists_sign_of_smul_hermPauliOp_sq_one (by rw [hermPauliOp_mul, smul_smul]) hsq

/-- **Symplectic Clifford Normal Form `(X, Y)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Y_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XY {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ =
          hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, Pi.single ⟨i.val, by omega⟩ 1) := by
  let P₂' : Fin K → PauliVec n := fun i => P₁ i + P₂ i
  have hpair' (i : Fin K) : pauliSymp (P₁ i) (P₂' i) = 1 := by
    simp only [P₂', pauliSymp_add_right, pauliSymp_self, zero_add, hpair i]
  have hcomm' (i j : Fin K) (hij : i ≠ j) :
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂' j) = 0 ∧
        pauliSymp (P₂' i) (P₂' j) = 0 :=
    ⟨(hcomm i j hij).1,
     by simp only [P₂', pauliSymp_add_right, (hcomm i j hij).1, (hcomm i j hij).2.1, add_zero],
     by simp only [P₂', pauliSymp_add_left, pauliSymp_add_right, (hcomm i j hij).1,
          (hcomm i j hij).2.1, pauliSymp_comm (P₂ i) (P₁ j), (hcomm j i hij.symm).2.1,
          (hcomm i j hij).2.2, add_zero]⟩
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_extension P₁ P₂' hpair' hcomm'
  let A : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun j => hermPauliOp (Xvec j)
  let B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun j =>
    if h : j.val < K then
      (-Complex.I) • (hermPauliOp (P₁ ⟨j.val, h⟩) * hermPauliOp (P₂ ⟨j.val, h⟩))
    else hermPauliOp (Zvec j)
  have hB_signed (j : Fin n) :
      ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j) := by
    dsimp only [B]; split_ifs with hj
    · rw [(hext ⟨j.val, hj⟩).2]; exact negI_mul_anticomm_pauli_signed (hpair ⟨j.val, hj⟩)
    · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec hbp hbc A B
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; rfl⟩) hB_signed
  refine ⟨hKn, U, hU, fun i => ?_⟩
  let i' : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
  obtain ⟨hAi, hBi⟩ := hact i'
  have hP1 : A i' = hermPauliOp (P₁ i) := by dsimp only [A]; rw [(hext i).1]
  have hP2_eq : hermPauliOp (P₂ i) = Complex.I • (A i' * B i') := by
    dsimp only [B, i']
    rw [dite_eq_left i.isLt, hP1, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      hermPauliOp_mul_self, Matrix.one_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨by rwa [← hP1], ?_⟩
  rw [hP2_eq, Matrix.mul_smul, Matrix.smul_mul, unitary_conj_mul U, hAi, hBi,
    ← bitEquiv_symm_true, ← toZModSpace_single i' true, hermPauliOp_of_X, hermPauliOp_of_Z,
    ← pauliXWithY, ← hermPauliOp_eq_pauliXWithY (Pi.single_eq_same (M := fun _ => Bool) i' true),
    toZModSpace_single, bitEquiv_symm_true]

end Cslib.Quantum
