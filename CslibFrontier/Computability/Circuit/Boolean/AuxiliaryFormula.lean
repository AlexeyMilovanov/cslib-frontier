/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Communication.DenseRestriction
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Circuit.Formula.Composition

/-!
# Protocols for dense restrictions as formulas with auxiliary variables

[ChukhinKulikovMihajlinSmal2026], Lemma 6.1 (printed p. 13; PDF p. 14) extends the
Karchmer–Wigderson correspondence to the restricted composition `R_g(X)` (`composeKW`). A
protocol of depth `d` solving `R_g(X)` on `X × X` gives a De Morgan formula `φ(Z, p)` of depth at
most `d`. It reads the `m × n` matrix variables `Z` and one auxiliary variable `p_c` for each
`c ∈ {0, 1}ᵐ`, and on every `Z ∈ X` it equals `p_{gᵐ(Z)}` for every assignment `p`
(`exists_auxFormula`). The auxiliary variables occur only positively, so `φ` is monotone in `p`
(`auxFormula_monotone`).

The formula is built like `Protocol.kwFormula`, by recursion on the protocol along the rectangle
`A × B` that reaches each node. Alice's nodes become AND gates and Bob's become OR gates. An
answer leaf `(i, j)` becomes the literal of `Z_{i,j}` that is false on `A` and true on `B`, and a
reject leaf becomes `p_c` for the common value `c` of `gᵐ` there. By induction,
`φ(Z, p) ≤ p_{gᵐ(Z)}` on `A` and `φ(Z, p) ≥ p_{gᵐ(Z)}` on `B`. The source first removes nodes
with an empty rectangle; the recursion here uses constants at such leaves instead.

Inputs are laid out as the `m * n` matrix bits followed by the `2 ^ m` auxiliary bits
(`auxInput`): `Z_{i,j}` is bit `finProdFinEquiv (i, j)` and `p_c` is bit
`m * n + BitString.equivFin c`.

The predictor `τ_φ` of Section 6.3 (`predictor`) reads off the row values that a formula
determines. The formula of a protocol for `R_g(X)` predicts `gᵐ` correctly on `X`
(`predictor_auxFormula`). This is the bridge to the union bound over formulas in Lemmas 6.4–6.5,
which, like Lemmas 6.2–6.3 and Theorem 6.6, are not formalized yet.

## Main definitions

* `Cslib.Circuits.Boolean.auxInput`: a matrix and an assignment to the auxiliary variables as
  one input.
* `Cslib.Circuits.Boolean.auxFormula`: the formula of a protocol for `R_g(X)`.
* `Cslib.Circuits.Boolean.predictor`: the predictor `τ_φ` of a formula.
* `Cslib.Circuits.Boolean.specializeRow`: specialize a matrix formula to row `i` and
  auxiliary bits `q`.

## Main results

* `Cslib.Circuits.Boolean.exists_auxFormula`: Lemma 6.1.
* `Cslib.Circuits.Boolean.predictor_auxFormula`: the predictor of a protocol's formula is
  correct on `X`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Communication Cslib.BitString Formula

variable {m n : ℕ}

/-- The row values `gᵐ(Z) = (g(Z₁), …, g(Zₘ))` of a matrix. -/
@[expose] def rowValues (g : BitString n → Bool) (Z : Fin m → BitString n) : BitString m :=
  fun i => g (Z i)

/-- A matrix `Z` and an assignment `p` to the auxiliary variables, as one input of `m * n + 2 ^ m`
bits: the matrix bits in `BitString.block` order, then `p_c` at `m * n + BitString.equivFin c`. -/
@[expose] def auxInput (Z : Fin m → BitString n) (p : BitString m → Bool) :
    BitString (m * n + 2 ^ m) :=
  Fin.append (blocksEquiv.symm Z) (p ∘ (equivFin m).symm)

/-- The variable `Z_{i,j}`. -/
@[expose] def matrixVar (i : Fin m) (j : Fin n) : Fin (m * n + 2 ^ m) :=
  Fin.castAdd (2 ^ m) (finProdFinEquiv (i, j))

/-- The auxiliary variable `p_c`. -/
@[expose] def auxVar (c : BitString m) : Fin (m * n + 2 ^ m) :=
  Fin.natAdd (m * n) (equivFin m c)

@[simp] theorem auxInput_matrixVar (Z : Fin m → BitString n) (p : BitString m → Bool) (i : Fin m)
    (j : Fin n) : auxInput Z p (matrixVar i j) = Z i j := by
  simp [auxInput, matrixVar]

@[simp] theorem auxInput_auxVar (Z : Fin m → BitString n) (p : BitString m → Bool)
    (c : BitString m) : auxInput Z p (auxVar (n := n) c) = p c := by
  simp [auxInput, auxVar]

open Classical in
/-- **The formula of a protocol for `R_g(X)`** on the rectangle `A × B`. Alice's nodes become AND
gates and Bob's become OR gates. An answer leaf `(i, j)` becomes the literal of `Z_{i,j}` that is
false on `A` and true on `B`. A reject leaf becomes the auxiliary variable `p_c` for the common
value `c` of `gᵐ` on `A ∪ B`. When a side is empty, a leaf becomes a constant. -/
noncomputable def auxFormula (g : BitString n → Bool) :
    Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)) →
      Set (Fin m → BitString n) → Set (Fin m → BitString n) → Formula signature (m * n + 2 ^ m)
  | .output a, A, B =>
    if hA : A.Nonempty then
      if B.Nonempty then
        match a with
        | some (i, j) =>
          if ∃ Z ∈ A, Z i j = true then (Formula.input (matrixVar i j)).not
          else .input (matrixVar i j)
        | none => .input (auxVar (rowValues g hA.some))
      else .const false
    else .const true
  | .alice send p₀ p₁, A, B =>
    (auxFormula g p₀ {Z ∈ A | send Z = false} B).and (auxFormula g p₁ {Z ∈ A | send Z = true} B)
  | .bob send p₀ p₁, A, B =>
    (auxFormula g p₀ A {Z ∈ B | send Z = false}).or (auxFormula g p₁ A {Z ∈ B | send Z = true})

/-- The formula of a protocol has at most as many AND and OR gates on a path as the protocol
sends bits. -/
theorem depthWith_auxFormula_le (g : BitString n → Bool)
    (p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)))
    (A B : Set (Fin m → BitString n)) : (auxFormula g p A B).depthWith binaryCost ≤ p.depth := by
  induction p generalizing A B with
  | output a =>
    simp only [auxFormula]
    split_ifs <;> [(split <;> [split_ifs <;> simp; simp]); simp; simp]
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [auxFormula, depthWith_and, binaryCost_and, Protocol.depth_alice]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [auxFormula, depthWith_or, binaryCost_or, Protocol.depth_bob]
    exact Nat.add_le_add_right (max_le_max (ih₀ _ _) (ih₁ _ _)) 1

/-- The formula of a protocol is monotone in the auxiliary variables: they occur only
positively. -/
theorem auxFormula_monotone (g : BitString n → Bool)
    (p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)))
    (A B : Set (Fin m → BitString n)) (Z : Fin m → BitString n) :
    Monotone fun q : BitString m → Bool =>
      (auxFormula g p A B).eval interpretation (auxInput Z q) := by
  induction p generalizing A B with
  | output a =>
    intro q q' hqq'
    simp only [auxFormula]
    split_ifs
    · split
      · split_ifs <;> simp
      · simpa using hqq' _
    · simp
    · simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro q q' hqq'
    simp only [auxFormula, eval_and, Bool.le_iff_imp, Bool.and_eq_true]
    exact fun ⟨ha, hb⟩ =>
      ⟨Bool.le_iff_imp.1 (ih₀ _ _ hqq') ha, Bool.le_iff_imp.1 (ih₁ _ _ hqq') hb⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro q q' hqq'
    simp only [auxFormula, eval_or, Bool.le_iff_imp, Bool.or_eq_true]
    exact fun h => h.imp (Bool.le_iff_imp.1 (ih₀ _ _ hqq')) (Bool.le_iff_imp.1 (ih₁ _ _ hqq'))

/-- **The invariant of Lemma 6.1.** If `p` solves `R_g` on `A × B`, then its formula is at most
`q_{gᵐ(Z)}` on `A` and at least `q_{gᵐ(Z)}` on `B`, for every assignment `q`. -/
theorem eval_auxFormula {g : BitString n → Bool}
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    {A B : Set (Fin m → BitString n)} (hp : p.Solves (composeKW g) A B)
    (q : BitString m → Bool) :
    (∀ Z ∈ A, (auxFormula g p A B).eval interpretation (auxInput Z q) ≤ q (rowValues g Z)) ∧
      ∀ Z ∈ B, q (rowValues g Z) ≤ (auxFormula g p A B).eval interpretation (auxInput Z q) := by
  induction p generalizing A B with
  | output a =>
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have ⟨x₀, hx₀⟩ := hA
        have ⟨y₀, hy₀⟩ := hB
        cases a with
        | some c =>
          obtain ⟨i, j⟩ := c
          have hA' : ∀ x ∈ A, x i j = !(y₀ i j) := fun x hx =>
            Bool.eq_not_of_ne (hp x hx y₀ hy₀)
          have hB' : ∀ y ∈ B, y i j = y₀ i j := fun y hy => by
            have := Bool.eq_not_of_ne (hp x₀ hx₀ y hy).symm
            rw [hA' x₀ hx₀, Bool.not_not] at this
            exact this
          cases hy₀v : y₀ i j
          · have hex : ∃ Z ∈ A, Z i j = true := ⟨x₀, hx₀, by rw [hA' x₀ hx₀, hy₀v]; rfl⟩
            simp only [auxFormula, hA, hB, hex, ↓reduceDIte, ↓reduceIte]
            exact ⟨fun Z hZ => by simp [hA' Z hZ, hy₀v], fun Z hZ => by simp [hB' Z hZ, hy₀v]⟩
          · have hex : ¬ ∃ Z ∈ A, Z i j = true := fun ⟨Z, hZ, hZt⟩ => by
              rw [hA' Z hZ, hy₀v] at hZt; exact Bool.noConfusion hZt
            simp only [auxFormula, hA, hB, hex, ↓reduceDIte, ↓reduceIte]
            exact ⟨fun Z hZ => by simp [hA' Z hZ, hy₀v], fun Z hZ => by simp [hB' Z hZ, hy₀v]⟩
        | none =>
          have hrow : ∀ x ∈ A, ∀ y ∈ B, rowValues g x = rowValues g y :=
            fun x hx y hy => funext (hp x hx y hy)
          simp only [auxFormula, hA, hB, ↓reduceDIte, ↓reduceIte, eval_input, auxInput_auxVar]
          exact ⟨fun Z hZ => (congrArg q ((hrow _ hA.some_mem y₀ hy₀).trans
              (hrow Z hZ y₀ hy₀).symm)).le,
            fun Z hZ => (congrArg q (hrow _ hA.some_mem Z hZ)).ge⟩
      · simp only [auxFormula, hA, hB, ↓reduceDIte, ↓reduceIte, eval_const]
        exact ⟨fun _ _ => Bool.false_le _, fun Z hZ => (hB ⟨Z, hZ⟩).elim⟩
    · simp only [auxFormula, hA, ↓reduceDIte, eval_const]
      exact ⟨fun Z hZ => (hA ⟨Z, hZ⟩).elim, fun _ _ => Bool.le_true _⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (A := {Z ∈ A | send Z = false}) (B := B) fun x hx y hy => by
      simpa [hx.2] using hp x hx.1 y hy
    have h₁ := ih₁ (A := {Z ∈ A | send Z = true}) (B := B) fun x hx y hy => by
      simpa [hx.2] using hp x hx.1 y hy
    simp only [auxFormula, eval_and, Bool.le_iff_imp, Bool.and_eq_true]
    refine ⟨fun Z hZ => ?_, fun Z hZ h =>
      ⟨Bool.le_iff_imp.1 (h₀.2 Z hZ) h, Bool.le_iff_imp.1 (h₁.2 Z hZ) h⟩⟩
    cases h : send Z
    · exact fun h' => Bool.le_iff_imp.1 (h₀.1 Z ⟨hZ, h⟩) h'.1
    · exact fun h' => Bool.le_iff_imp.1 (h₁.1 Z ⟨hZ, h⟩) h'.2
  | bob send p₀ p₁ ih₀ ih₁ =>
    have h₀ := ih₀ (A := A) (B := {Z ∈ B | send Z = false}) fun x hx y hy => by
      simpa [hy.2] using hp x hx y hy.1
    have h₁ := ih₁ (A := A) (B := {Z ∈ B | send Z = true}) fun x hx y hy => by
      simpa [hy.2] using hp x hx y hy.1
    simp only [auxFormula, eval_or, Bool.le_iff_imp, Bool.or_eq_true]
    refine ⟨fun Z hZ h =>
      h.elim (Bool.le_iff_imp.1 (h₀.1 Z hZ)) (Bool.le_iff_imp.1 (h₁.1 Z hZ)), fun Z hZ => ?_⟩
    cases h : send Z
    · exact fun h' => Or.inl (Bool.le_iff_imp.1 (h₀.2 Z ⟨hZ, h⟩) h')
    · exact fun h' => Or.inr (Bool.le_iff_imp.1 (h₁.2 Z ⟨hZ, h⟩) h')

/-- **[ChukhinKulikovMihajlinSmal2026], Lemma 6.1.** A protocol of depth `d` solving `R_g(X)`
gives a De Morgan formula `φ(Z, p)` of `binaryCost` depth at most `d`, monotone in the auxiliary
variables, with `φ(Z, p) = p_{gᵐ(Z)}` for every `Z ∈ X` and every assignment `p`. -/
theorem exists_auxFormula {g : BitString n → Bool} {X : Set (Fin m → BitString n)}
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) :
    ∃ φ : Formula signature (m * n + 2 ^ m), φ.depthWith binaryCost ≤ p.depth ∧
      (∀ Z, Monotone fun q : BitString m → Bool => φ.eval interpretation (auxInput Z q)) ∧
      ∀ Z ∈ X, ∀ q : BitString m → Bool,
        φ.eval interpretation (auxInput Z q) = q (rowValues g Z) :=
  ⟨auxFormula g p X X, depthWith_auxFormula_le g p X X, auxFormula_monotone g p X X,
    fun Z hZ q => le_antisymm ((eval_auxFormula hp q).1 Z hZ) ((eval_auxFormula hp q).2 Z hZ)⟩

open Classical in
/-- **The predictor of a formula** ([ChukhinKulikovMihajlinSmal2026], Section 6.3, printed
p. 16): `τ_φ(Z) = some c` when `φ(Z, p) = p_c` for every assignment `p`, and `none` (the
source's `⊥`) otherwise. Distinct `c` give distinct functions of `p` (`predictor_eq_some_iff`),
so the predictor is well defined for every formula, not only for those of Lemma 6.1. -/
noncomputable def predictor (φ : Formula signature (m * n + 2 ^ m)) (Z : Fin m → BitString n) :
    Option (BitString m) :=
  if h : ∃ c : BitString m, ∀ q : BitString m → Bool, φ.eval interpretation (auxInput Z q) = q c
  then some h.choose else none

/-- `τ_φ(Z) = c` exactly when `φ(Z, p) = p_c` for every assignment `p`. -/
theorem predictor_eq_some_iff {φ : Formula signature (m * n + 2 ^ m)} {Z : Fin m → BitString n}
    {c : BitString m} :
    predictor φ Z = some c ↔
      ∀ q : BitString m → Bool, φ.eval interpretation (auxInput Z q) = q c := by
  classical
  have huniq (c c' : BitString m)
      (hc : ∀ q : BitString m → Bool, φ.eval interpretation (auxInput Z q) = q c)
      (hc' : ∀ q : BitString m → Bool, φ.eval interpretation (auxInput Z q) = q c') : c = c' := by
    have := (hc fun x => decide (x = c)).symm.trans (hc' fun x => decide (x = c))
    simpa [eq_comm] using this
  unfold predictor
  split_ifs with h
  · refine ⟨fun hs => ?_, fun hc => ?_⟩
    · rw [← Option.some_injective _ hs]
      exact h.choose_spec
    · rw [huniq _ _ h.choose_spec hc]
  · simp only [false_iff]
    exact fun hc => h ⟨c, hc⟩

/-- The formula of Lemma 6.1 predicts `gᵐ` correctly on `X`: `τ_φ(Z) = gᵐ(Z)` for `Z ∈ X`. -/
theorem predictor_auxFormula {g : BitString n → Bool} {X : Set (Fin m → BitString n)}
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) {Z : Fin m → BitString n} (hZ : Z ∈ X) :
    predictor (auxFormula g p X X) Z = some (rowValues g Z) :=
  predictor_eq_some_iff.2 fun q =>
    le_antisymm ((eval_auxFormula hp q).1 Z hZ) ((eval_auxFormula hp q).2 Z hZ)

/-- `φ` with row `i` of the matrix read from the input, the other rows fixed to those of `Z`, and
the auxiliary variables fixed to `q`. -/
@[expose] def specializeRow (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) : Formula signature n :=
  φ.bind fun v => Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).1 = i then .input (finProdFinEquiv.symm a).2
      else .const (Z (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2))
    (fun c => .const (q ((equivFin m).symm c))) v

/-- Evaluating `specializeRow φ Z i q` at `x` equals evaluating `φ` at `(Z[i ← x], q)`. -/
theorem eval_specializeRow (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) (x : BitString n) :
    (specializeRow φ Z i q).eval interpretation x =
      φ.eval interpretation (auxInput (Function.update Z i x) q) := by
  rw [specializeRow, eval_bind]
  congr 1
  funext v
  refine Fin.addCases (fun a => ?_) (fun c => ?_) v
  · obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    change _ = auxInput _ q (matrixVar k j)
    rw [auxInput_matrixVar]
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  · simp [auxInput]

/-- Row specialization does not increase `binaryCost` depth. -/
theorem depthWith_specializeRow_le (φ : Formula signature (m * n + 2 ^ m))
    (Z : Fin m → BitString n) (i : Fin m) (q : BitString m → Bool) :
    (specializeRow φ Z i q).depthWith binaryCost ≤ φ.depthWith binaryCost := by
  rw [specializeRow]
  simpa using depthWith_bind_le (c := 0) (fun v => by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) v
    · simp only [Fin.addCases_left]
      split_ifs <;> simp
    · simp) φ

/-- Non-vacuity witness for Lemma 6.1 and `predictor_auxFormula` on a one-bit singleton set:
the rejecting protocol gives a depth-0 formula predicting `gᵐ(Z) = (true)`. -/
private example :
    let g : BitString 1 → Bool := fun x => x 0
    let Z : Fin 1 → BitString 1 := fun _ _ => true
    let p : Protocol (Fin 1 → BitString 1) (Fin 1 → BitString 1) (Option (Fin 1 × Fin 1)) :=
      .output none
    (∃ φ : Formula signature (1 * 1 + 2 ^ 1), φ.depthWith binaryCost ≤ 0 ∧
      ∀ q : BitString 1 → Bool, φ.eval interpretation (auxInput Z q) = q (rowValues g Z)) ∧
    predictor (auxFormula g p {Z} {Z}) Z = some (fun _ => true) := by
  intro g Z p
  have hp : p.Solves (composeKW g) {Z} {Z} := by
    intro x hx y hy
    rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
    exact fun _ => rfl
  obtain ⟨φ, hd, -, hφ⟩ := exists_auxFormula hp
  exact ⟨⟨φ, hd, hφ Z rfl⟩, predictor_auxFormula hp rfl⟩

/-- Boundary witness: the constant formula `false` has predictor `none`, since no auxiliary
variable `p_c` is constantly false. -/
private example :
    let Z : Fin 1 → BitString 1 := fun _ _ => true
    predictor (Formula.const false : Formula signature (1 * 1 + 2 ^ 1)) Z = none := by
  intro Z
  cases h : predictor (Formula.const false : Formula signature (1 * 1 + 2 ^ 1)) Z
  · rfl
  · rw [predictor_eq_some_iff] at h
    exact (Bool.false_ne_true (h fun _ => true)).elim

end Cslib.Circuits.Boolean
