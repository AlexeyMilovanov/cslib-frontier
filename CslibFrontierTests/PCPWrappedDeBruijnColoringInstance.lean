/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnVerifier

/-! Checked clients for wrapped de Bruijn coloring instances and their unique walks. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnColoringInstance

open Cslib Polynomial
open Cslib.PCP

-- The two fixed slots precede the asymmetric little-endian correction word 1010.
example : (wrappedDeBruijnQueryIndex (.inr (.inr ![1, 0, 1, 0]))).val = 7 := by
  rw [wrappedDeBruijnQueryIndex_correction]
  decide

-- With one-bit words and one layer, the zero edge at the zero word is a loop, so the
-- predicate "differ from the zero successor" has no coloring.
example : ¬ (⟨0, 0, fun _ c => c 1 ≠ c 0⟩ : WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  rintro ⟨color, hcolor⟩
  have hloop :
      wrappedDeBruijnSuccessor 0 ({ word := 0, layer := 0 } : WrappedDeBruijnVertex 0 0) =
        { word := 0, layer := 0 } := by
    decide
  have h := hcolor { word := 0, layer := 0 }
  simp only [WrappedDeBruijnColoringInstance.Valid, hloop] at h
  exact h rfl

-- With two layers, coloring by the layer parity differs from both successors everywhere.
example : (⟨1, 1, fun _ c => c 1 ≠ c 0 ∧ c 2 ≠ c 0⟩ :
    WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  refine ⟨fun v => decide (v.layer = 0), ?_⟩
  unfold WrappedDeBruijnColoringInstance.Valid
  decide

-- Width three: the walk adds the reversed bits to the word and returns to the same layer
-- of a three-layer clock.
example : wrappedDeBruijnWalk ({ word := ![1, 0, 0], layer := 0 } : WrappedDeBruijnVertex 2 2)
    ![1, 1, 0] = { word := ![1, 1, 1], layer := 0 } := by
  decide

-- Width two: from the zero layer every word is reached by a two-bit walk, and different bit
-- pairs reach different words.
example : ∀ w₀ w₁ u₀ u₁ : ZMod 2, ∃ b₀ b₁ : ZMod 2,
    (wrappedDeBruijnWalk ({ word := ![w₀, w₁], layer := 0 } : WrappedDeBruijnVertex 1 0)
      ![b₀, b₁]).word = ![u₀, u₁] := by
  decide

example : ∀ w₀ w₁ b₀ b₁ c₀ c₁ : ZMod 2,
    (wrappedDeBruijnWalk ({ word := ![w₀, w₁], layer := 0 } : WrappedDeBruijnVertex 1 0)
        ![b₀, b₁]).word =
      (wrappedDeBruijnWalk ({ word := ![w₀, w₁], layer := 0 } : WrappedDeBruijnVertex 1 0)
        ![c₀, c₁]).word →
      b₀ = c₀ ∧ b₁ = c₁ := by
  decide

-- Width three: the same existence and uniqueness for three-bit walks.
example : ∀ w₀ w₁ w₂ u₀ u₁ u₂ : ZMod 2, ∃ b₀ b₁ b₂ : ZMod 2,
    (wrappedDeBruijnWalk ({ word := ![w₀, w₁, w₂], layer := 0 } : WrappedDeBruijnVertex 2 0)
      ![b₀, b₁, b₂]).word = ![u₀, u₁, u₂] := by
  decide

example : ∀ w₀ w₁ w₂ b₀ b₁ b₂ c₀ c₁ c₂ : ZMod 2,
    (wrappedDeBruijnWalk ({ word := ![w₀, w₁, w₂], layer := 0 } : WrappedDeBruijnVertex 2 0)
        ![b₀, b₁, b₂]).word =
      (wrappedDeBruijnWalk ({ word := ![w₀, w₁, w₂], layer := 0 } : WrappedDeBruijnVertex 2 0)
        ![c₀, c₁, c₂]).word →
      b₀ = c₀ ∧ b₁ = c₁ ∧ b₂ = c₂ := by
  decide

-- A two-layer clock and one payload bit give eight distinct points in a degree-three quotient.
example :
    ((BitString.enumList 3).map (AdjoinRoot.mk ((X : (ZMod 2)[X]) ^ 3) ∘ polyOfBits)).Nodup := by
  let p : (ZMod 2)[X] := X - C 1
  let _ : Fact (Irreducible p) := ⟨irreducible_X_sub_C 1⟩
  have hdegree : p.natDegree = 1 := natDegree_X_sub_C 1
  have horder : orderOf (1 : (AdjoinRoot p)ˣ) + 1 = 2 ^ p.natDegree := by simp [hdegree]
  have hwidth : p.natDegree + 0 + 1 < ((X : (ZMod 2)[X]) ^ 3).natDegree := by
    simp [hdegree]
  simpa only [hdegree] using (wrappedDeBruijnEmbedding_evaluationDomain_enumList
    (k := 0) (1 : (AdjoinRoot p)ˣ) horder hwidth).1

private theorem clockIrreducible : Irreducible (polyOfBits ([true] ++ [true])) := by
  change Irreducible (polyOfBits (3 : ℕ).bits)
  rw [polyOfBits_bits]
  exact (isIrreducibleCode_iff 3).mp (by decide)

-- The two-layer clock prepares the full-width verifier input for an address-dependent term.
example :
    let input := wrappedDeBruijnAffineInput [true] 0 1 [⟨[true], [18]⟩] 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    input.slots.length = 18 ∧ input.pointWidth = q.natDegree ∧
      (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).Nodup ∧
      BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail) [false, false, true] =
        AdjoinRoot.root q ^ 2 := by
  let _ : Fact (Irreducible (polyOfBits ([true] ++ [true]))) := ⟨clockIrreducible⟩
  obtain ⟨_, hwidth, hroots, _⟩ := wrappedDeBruijnAffineInput_domain [true] (k := 0) 1
    [⟨[true], [18]⟩] 8 9 (1 : (AdjoinRoot (polyOfBits ([true] ++ [true])))ˣ) (by
      rw [orderOf_one]
      decide)
  refine ⟨by simp only [wrappedDeBruijnAffineInput, List.length_ofFn], hwidth, hroots, ?_⟩
  have hword := wrappedDeBruijnAffineInput_rootWord [true] 0 1 [⟨[true], [18]⟩] 8 9
    [false, false, true] (by simp [wrappedDeBruijnAffineInput])
  rw [hword.2, show polyOfBits [false, false, true] = X ^ 2 from
    polyOfBits_replicate_append_true 2, map_pow, AdjoinRoot.mk_X]

private theorem clockRoot_eq_one :
    AdjoinRoot.root (polyOfBits ([true] ++ [true])) = 1 := by
  let p := polyOfBits ([true] ++ [true])
  have hp : p = (X : (ZMod 2)[X]) + 1 := by
    simp [p, polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_true, add_comm]
  have h := (congrArg (AdjoinRoot.mk p) hp.symm).trans (AdjoinRoot.mk_self (f := p))
  rw [map_add, map_one, AdjoinRoot.mk_X] at h
  have htwo : (1 + 1 : AdjoinRoot p) = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of p) (show (1 + 1 : ZMod 2) = 0 by decide)
  calc
    AdjoinRoot.root p = AdjoinRoot.root p + (1 + 1) := by rw [htwo, add_zero]
    _ = (AdjoinRoot.root p + 1) + 1 := (add_assoc _ _ _).symm
    _ = 1 := by rw [h, zero_add]

-- The same zero labeling passes the alphabet check at the translated vertex and fails the
-- local predicate at the original vertex.
private theorem compiled_affine_rejecting_vertex :
    let clockTail := [true]
    let _ : Fact (Irreducible (polyOfBits (clockTail ++ [true]))) := ⟨clockIrreducible⟩
    let g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ := 1
    let input := wrappedDeBruijnCompiledAffineInput clockTail 0 (orderOf g) [[]]
      (fun _ _ _ => false) 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail 0 (orderOf g) [[]] (fun _ _ _ => false) 8 9⟩
    let layer : Fin (orderOf g + 1) := 0
    let packed := wrappedDeBruijnVertexWord clockTail layer.val
      (List.ofFn fun _ : Fin 1 => BitString.bitEquiv 1)
    let terms := BinaryField.polynomialOfTerms (BinaryField.modulusBasis input.modulusTail)
      input.terms
    let evaluate (tag : Bool) := MvPolynomial.eval
      (fun j => (List.replicate input.slots.length 0 ++
        [AdjoinRoot.mk q (polyOfBits (packed ++ [tag]))]).getD j 0) terms
    evaluate true = 0 ∧ evaluate false = 1 := by
  intro clockTail clockIrred g input q hq layer packed terms evaluate
  have laws := eval_wrappedDeBruijnCompiledAffineInput_vertex g clockRoot_eq_one.symm
    [[]] (fun _ _ _ => false) 8 9 (k := 0) (fun _ => 1) layer (fun _ => 0)
  refine ⟨?_, ?_⟩
  · simpa only [List.map_const', evaluate, packed, terms] using laws.1.mpr
      (by simp : (0 : AdjoinRoot q) ∈ [[]].map _)
  · have hinj : Function.Injective (fun j : Fin ([[]] : List (List Bool)).length =>
        BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail)
          (([[]] : List (List Bool)).getD j [])) := by
      intro a b _
      change Fin 1 at a b
      exact Subsingleton.elim a b
    have heval := laws.2 hinj (fun _ => 0) (by
      intro j
      simp)
    simpa only [List.map_const', evaluate, packed, terms, Bool.false_eq_true, ite_false] using heval

-- With a legal zero label at every vertex, simultaneous vanishing follows the predicate.
private theorem compiled_affine_vanishing_iff_constant_predicate (accept : Bool) :
    let clockTail := [true]
    let _ : Fact (Irreducible (polyOfBits (clockTail ++ [true]))) := ⟨clockIrreducible⟩
    let g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ := 1
    let input := wrappedDeBruijnCompiledAffineInput clockTail 0 (orderOf g) [[]]
      (fun _ _ _ => accept) 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail 0 (orderOf g) [[]] (fun _ _ _ => accept) 8 9⟩
    let terms := BinaryField.polynomialOfTerms (BinaryField.modulusBasis input.modulusTail)
      input.terms
    (∀ word ∈ input.roots,
      MvPolynomial.eval (fun j => (List.replicate input.slots.length 0 ++
        [AdjoinRoot.mk q (polyOfBits word)]).getD j 0) terms = 0) ↔ accept = true := by
  intro clockTail clockIrred g input q hq terms
  have horder : orderOf g + 1 = 2 ^ clockTail.length := by
    rw [show g = 1 from rfl, orderOf_one]
    decide
  have hinj : Function.Injective (fun j : Fin ([[]] : List (List Bool)).length =>
      BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail)
        (([[]] : List (List Bool)).getD j [])) := by
    intro a b _
    exact @Subsingleton.elim (Fin 1) _ a b
  have h := eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff g
    clockRoot_eq_one.symm horder (k := 0) [[]] (fun _ _ _ => accept) 8 9 hinj (fun _ => 0)
  simp only [List.map_const'] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨color, hcolor⟩
    exact (hcolor ⟨fun _ => 0, 0⟩).2
  · intro haccept
    exact ⟨fun _ => 0, fun _ => ⟨by simp, haccept⟩⟩

-- The two-layer, one-bit graph with a single nonzero color admits a witness below degree four.
private theorem compiled_affine_nonzero_color_witness :
    let clockTail := [true]
    let _ : Fact (Irreducible (polyOfBits (clockTail ++ [true]))) := ⟨clockIrreducible⟩
    let g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ := 1
    let alphabet := [[true]]
    let input := wrappedDeBruijnCompiledAffineInput clockTail 0 (orderOf g) alphabet
      (fun _ _ _ => true) 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail 0 (orderOf g) alphabet (fun _ _ _ => true) 8 9⟩
    let terms := BinaryField.polynomialOfTerms (BinaryField.modulusBasis input.modulusTail)
      input.terms
    ∃ witness : (AdjoinRoot q)[X], witness.degree < 4 ∧ ∀ word ∈ input.roots,
      let point := AdjoinRoot.mk q (polyOfBits word)
      let labels := input.slots.map fun slot =>
        witness.eval (AdjoinRoot.mk q (polyOfBits (slot.address input.modulusTail word)))
      MvPolynomial.eval (fun j => (labels ++ [point]).getD j 0) terms = 0 := by
  intro clockTail clockIrred g alphabet input q hq terms
  have horder : orderOf g = 1 := orderOf_one
  have hclock : orderOf g + 1 = 2 ^ clockTail.length := by
    rw [horder]
    decide
  have hinj : Function.Injective (fun j : Fin alphabet.length =>
      BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail) (alphabet.getD j [])) :=
    fun a b _ => @Subsingleton.elim (Fin 1) _ a b
  have h := exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff g clockRoot_eq_one.symm
    hclock (k := 0) alphabet (fun _ _ _ => true) 8 9 hinj
  obtain ⟨witness, hdegree, hvanishes⟩ := h.mpr ⟨fun _ => 0, fun _ => rfl⟩
  refine ⟨witness, ?_, hvanishes⟩
  have hcard : Fintype.card (WrappedDeBruijnVertex 0 (orderOf g)) = 4 := by
    rw [WrappedDeBruijnVertex.card, horder]
    decide
  rw [hcard] at hdegree
  exact hdegree

-- Eight root words give address degree at most seven. A singleton alphabet bounds every answer
-- degree by one, including answers outside the three local slots.
private theorem compiled_affine_typed_constraint_degrees :
    let input := wrappedDeBruijnCompiledAffineInput [true] 0 1 [[true]]
      (fun _ _ _ => true) 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      [true] 0 1 [[true]] (fun _ _ _ => true) 8 9⟩
    ∃ constraint : MvPolynomial (Fin (input.slots.length + 1)) (AdjoinRoot q),
      BinaryField.polynomialOfTerms (BinaryField.modulusBasis input.modulusTail) input.terms =
        MvPolynomial.rename Fin.val constraint ∧
      constraint.degreeOf (Fin.last input.slots.length) ≤ 7 ∧
      ∀ i : Fin input.slots.length, constraint.degreeOf i.castSucc ≤ 1 := by
  intro input q hq
  obtain ⟨constraint, hrename, haddress, hanswer⟩ :=
    exists_wrappedDeBruijnCompiledAffineInput_constraint [true] 0 1 [[true]]
      (fun _ _ _ => true) 8 9
  have hroots : input.roots.length = 8 := by
    simp only [input, wrappedDeBruijnCompiledAffineInput_eq_affineInput,
      wrappedDeBruijnAffineInput, BitString.length_enumList]
    decide
  change constraint.degreeOf (Fin.last input.slots.length) ≤ input.roots.length - 1 at haddress
  rw [hroots] at haddress
  exact ⟨constraint, hrename, haddress, hanswer⟩

-- The eight-root, eighteen-slot setup gives distinct labeling and quotient cutoffs.
example :
    let p := wrappedDeBruijnAffineInput [true] 0 1 [] 8 9
    let fieldSize := Nat.card (AdjoinRoot (polyOfBits (p.modulusTail ++ [true])))
    p.modulusTail ++ [true] = BinaryField.modulusBits p.modulusTail.length ∧
      13300 < fieldSize ∧ 8 ≤ fieldSize / 8 ∧ 126 ≤ fieldSize / 8 := by
  simpa only [wrappedDeBruijnAffineInput, List.length_ofFn, BitString.length_enumList,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub,
    Nat.reduceMul] using
    (wrappedDeBruijnAffineInput_verifierField [true] 0 1 [] 8 9).2

-- The slopes still have nonzero residues modulo the reducible polynomial X².
example (i : Fin 18) :
    AdjoinRoot.mk (polyOfBits [false, false, true])
      (polyOfBits (wrappedDeBruijnAffineSlot [true] 0 i).scale) ≠ 0 :=
  mk_polyOfBits_wrappedDeBruijnAffineSlot_scale_ne_zero [true] [false, false] 0 i (by decide)

private def threeLayerRequestInput (accept : Bool) : BinaryAffineVerifierInput :=
  wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail 3) 0 (wrappedDeBruijnClockOrder 3)
    [[true]] (fun _ _ _ => accept) 8 9

private noncomputable def threeLayerRequestVerifier :=
  binaryAffineCanonicalPairedReedSolomonRandomCheck threeLayerRequestInput (fun _ => 1)

-- The four-layer instance uses a rank-fifteen field and one shared 31-bit tape.
private theorem threeLayerRequestVerifier_cost (accept : Bool) (coinCost : ℕ → ℕ)
    (queryCost : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (threeLayerRequestVerifier accept) (31 * coinCost 1 + 277 * queryCost) := by
  have hclock : (wrappedDeBruijnClockTail 3).length = 2 :=
    (wrappedDeBruijnClockTail_spec 3).1.trans (by decide)
  have hrank : (threeLayerRequestInput accept).modulusTail.length = 15 := by
    simp only [threeLayerRequestInput, wrappedDeBruijnCompiledAffineInput_eq_affineInput,
      wrappedDeBruijnAffineInput, List.length_ofFn, BitString.length_enumList, hclock]
    rw [length_wrappedDeBruijnVerifierModulusTail (by decide)]
    decide
  have h := isCostBounded_wrappedDeBruijnCompiledAffineVerifier
    (fun _ : Bool => wrappedDeBruijnClockTail 3) (fun _ => 0) (fun _ => wrappedDeBruijnClockOrder 3)
    (fun _ => [[true]]) (fun b _ _ _ => b) accept 8 9 coinCost queryCost
  change OracleComp.IsCostBounded _ (threeLayerRequestVerifier accept)
    (reedSolomonTapeBudget (threeLayerRequestInput accept).modulusTail.length * coinCost 1 +
      277 * queryCost) at h
  rw [hrank, show reedSolomonTapeBudget 15 = 31 by decide] at h
  exact h

-- A zero-layer request still uses the two-layer minimum in the logarithmic tape bound.
example (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineCanonicalPairedReedSolomonRandomCheck
        (fun _ : Unit => wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail 0) 0
          (wrappedDeBruijnClockOrder 0) [[true]] (fun _ _ _ => true) 8 9)
        (fun _ => 1) ())
      (75 * coinCost 1 + 277 * queryCost) :=
  isCostBounded_wrappedDeBruijnCompiledAffineVerifier_selectedClock (fun _ => 0)
    (fun _ => 0) (fun _ => [[true]]) (fun _ _ _ _ => true) () 8 9 coinCost queryCost

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Probability in
private theorem threeLayerRequestVerifier_oraclePPT :
    IsOraclePPTOn encBool encBool threeLayerRequestVerifier := by
  unfold threeLayerRequestVerifier threeLayerRequestInput
  apply isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier_selectedClock
    (layers := fun _ => 3) (const _) (const _) (const _) (PolyBounded.const 6)
  exact ((fst encBool encUnary).comp (fst (encProd encBool encUnary) encBits)).comp
    (fst (encProd (encProd encBool encUnary) encBits) (encPi encUnary))

open Cslib.Probability in
open scoped ENNReal in
-- Three requested layers use a four-layer clock. The same indexed verifier has an
-- accepting oracle for the true input and a rejection bound for the false input.
private theorem compiled_affine_verifier_constant_predicate (accept : Bool) :
    let verifier := threeLayerRequestVerifier accept
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    wrappedDeBruijnClockOrder 3 + 1 = 4 ∧
      (accept = true → ∃ reply : Reply,
        ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
      (accept = false → ∀ reply : Reply,
        (1 : ℝ≥0∞) / (380 * 32 ^ 10) ≤
          (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  intro verifier Reply
  let alphabet := [[true]]
  let input := threeLayerRequestInput accept
  have hinj : Function.Injective (fun j : Fin alphabet.length =>
      BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail) (alphabet.getD j [])) :=
    fun a b _ => @Subsingleton.elim (Fin 1) _ a b
  obtain ⟨hcomplete, hreject⟩ := wrappedDeBruijnCompiledAffineVerifier_selectedClock_correct
    (fun _ : Bool => 3) (fun _ => 0) (fun _ => alphabet) (fun b _ _ _ => b) accept 8 9 hinj
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hlen, _, _, _, hfull, horder, _, _⟩ := wrappedDeBruijnClockTail_spec 3
    rw [← horder, hfull, hlen]
    decide
  · intro haccept
    exact hcomplete ⟨fun _ => 0, fun _ => haccept⟩
  · intro hfalse reply
    have hbound := hreject (by
      rintro ⟨color, hcolor⟩
      have haccept : accept = true := hcolor ⟨fun _ => 0, 0⟩
      rw [hfalse] at haccept
      contradiction) reply
    let threshold := 100 * (18 * alphabet.length + 1) * (2 ^ (Nat.clog 2 3 + 0 + 2) - 1)
    change (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤ _ at hbound
    have hlog : Nat.log 2 threshold + 2 = 16 := by decide
    rw [hlog, show (2 : ℝ≥0∞) * (16 : ℕ) = 32 by norm_num] at hbound
    exact hbound

/-- External `module` runtime checks (without `import all`) for the exposed wrapped de Bruijn
clock/target/shift words, the `p = polyOfCode (wrappedDeBruijnClockCode layers)` link in
`wrappedDeBruijnClockTail_spec`, `polyOfCode_wrappedDeBruijnTargetCode`, and the coefficient and
coordinate lemmas for `wrappedDeBruijnPolynomial` and `wrappedDeBruijnShiftIndex`. -/
example :
    wrappedDeBruijnClockOrder 3 = 3 ∧
    wrappedDeBruijnVertexWord [true, true] 3 [false, true] = [true, true, false, true] ∧
    wrappedDeBruijnLayerIndex? [true, true] 3 [true, true, false, true] = some 3 ∧
    wrappedDeBruijnShiftWord [true, true] 2 [false, true, false, false] =
      [true, true, true, false, false, false] ∧
    wrappedDeBruijnCorrectionBits 2 3 2 [false, true, true, false] true =
      [false, true, true, false] ∧
    wrappedDeBruijnNeighborWord [true, true] 3 2 [false, true, true, false] true =
      [true, true, true, true] := by
  decide

open Cslib.BinaryField Polynomial in
/-- Boundary, coefficient, and coordinate checks on `wrappedDeBruijnTargetCode`,
`wrappedDeBruijnVerifierFieldCode`, `wrappedDeBruijnVerifierModulusTail`,
`wrappedDeBruijnPolynomial`, and `wrappedDeBruijnShiftIndex`, together with
`wrappedDeBruijnClockTail_spec`'s polynomial equality and `polyOfCode_wrappedDeBruijnTargetCode`. -/
example :
    wrappedDeBruijnTargetCode 0 = 0 ∧
    (∀ queries degree points : ℕ, points ≤ 1 →
      wrappedDeBruijnVerifierFieldCode queries degree points = 0 ∧
      wrappedDeBruijnVerifierModulusTail queries degree points = []) ∧
    (wrappedDeBruijnVerifierFieldCode 1 1 2 =
      wrappedDeBruijnTargetCode (100 * (1 * 1 + 1) * (2 - 1))) ∧
    (wrappedDeBruijnVerifierModulusTail 1 1 2 =
      (wrappedDeBruijnVerifierFieldCode 1 1 2).bits.dropLast) ∧
    (wrappedDeBruijnClockTail 3 = (wrappedDeBruijnClockCode 3).bits.dropLast) ∧
    let tail := wrappedDeBruijnClockTail 3
    let p := polyOfBits (tail ++ [true])
    p = polyOfCode (wrappedDeBruijnClockCode 3) ∧
    polyOfCode (wrappedDeBruijnTargetCode 4) = leastIrreducible (Nat.log 2 4 + 1) ∧
    ∃ _ : Fact (Irreducible p), ∃ g : (AdjoinRoot p)ˣ,
      (g : AdjoinRoot p) = AdjoinRoot.root p ∧
      let w : Fin 2 → ZMod 2 := ![1, 0]
      (wrappedDeBruijnPolynomial g ⟨w, 0⟩).coeff (p.natDegree + 0) = 1 ∧
      (wrappedDeBruijnPolynomial g ⟨w, 0⟩).coeff (p.natDegree + 1) = 0 ∧
      (wrappedDeBruijnPolynomial g ⟨w, 0⟩).coeff 0 = (layerPolynomial g 0).coeff 0 ∧
      (wrappedDeBruijnPolynomial g ⟨w, 0⟩).coeff (p.natDegree + 2) = 0 ∧
      wrappedDeBruijnShiftIndex g w 0 1 0 = 1 ∧
      wrappedDeBruijnShiftIndex g w 0 1 1 =
        (wrappedDeBruijnPolynomial g ⟨w, 0⟩).coeff (p.natDegree - 1) ∧
      wrappedDeBruijnShiftIndex g w 0 1 2 = 1 ∧
      wrappedDeBruijnShiftIndex g w 0 1 3 = 0 := by
  refine ⟨wrappedDeBruijnTargetCode_zero, fun _ _ _ hp =>
    ⟨wrappedDeBruijnVerifierFieldCode_of_le_one hp,
      wrappedDeBruijnVerifierModulusTail_of_le_one hp⟩, rfl, rfl, rfl, ?_⟩
  intro tail p
  obtain ⟨_, hirr, g, hg, _, _, _, _, hpoly⟩ := wrappedDeBruijnClockTail_spec 3
  let _ : Fact (Irreducible p) := ⟨hirr⟩
  refine ⟨hpoly, polyOfCode_wrappedDeBruijnTargetCode (by decide), inferInstance, g, hg, ?_⟩
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [w] using coeff_wrappedDeBruijnPolynomial_payload g w 0 0
  · simpa [w] using coeff_wrappedDeBruijnPolynomial_payload g w 0 1
  · exact coeff_wrappedDeBruijnPolynomial_layer g w 0 hirr.natDegree_pos
  · exact coeff_wrappedDeBruijnPolynomial_of_ge g w 0 (le_refl _)
  · simp [wrappedDeBruijnShiftIndex_zero]
  · exact wrappedDeBruijnShiftIndex_one g w 0 1
  · simp [wrappedDeBruijnShiftIndex_two, w]
  · simp [wrappedDeBruijnShiftIndex_three, w]

end CslibFrontierTests.PCPWrappedDeBruijnColoringInstance
