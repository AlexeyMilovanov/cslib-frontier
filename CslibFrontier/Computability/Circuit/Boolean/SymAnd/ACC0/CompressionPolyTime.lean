/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compression
import CslibFrontier.Logics.Propositional.CNF.PolyTimeWithInput
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial time for the checked decoders

The words and circuits of `Cslib.Circuits.Boolean.SymAnd.Compression` are computed in polynomial
time from `x` (and the guessed word `e`): the lengths `wordLength`, `steps`, `width`, the output
variable `outVar`, the check formula `checkFormula` (the run tableau of every copy, renumbered into
its block by a renaming computed from the copy), the prefixes of the copies of `G`, and the codes of
the circuits `guessed`, `checkCircuit` and `decoderCircuit`. This is the uniformity of the
compression step of [Williams2014], Lemma 3.1.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.Compression.computableInPolyTime_checkFormula`: the check formula.
* `Cslib.Circuits.Boolean.SymAnd.Compression.computableInPolyTime_checkCircuit_code`: the code of
  the check circuit.
* `Cslib.Circuits.Boolean.SymAnd.Compression.computableInPolyTime_decoderCircuit_code`: the code of
  the decoder.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Lemma 3.1]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.CookLevin Cslib.Logic.PL

namespace Compression

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} {encIn : α ↪ List Bool}

/-- The word `unaryWord n j` is polynomial-time from `n` and `j` in unary. -/
theorem computableInPolyTime_unaryWord {n j : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => unaryWord (n a) (j a)) encIn encBits := by
  realize_ppt [unaryWord]

end PolyTime

attribute [local fun_prop] computableInPolyTime_unaryWord

/-- **The query bit is polynomial-time** when the function `F` and the width `J` of the
unary index are. -/
theorem computableInPolyTime_queryBit {J : List Bool → ℕ}
    {F : List Bool × List Bool → List Bool}
    (hJ : ComputableInPolyTime J encBits encUnary)
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits) :
    ComputableInPolyTime (queryBit J F) encBits encBool := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [queryBit]

/-- **The run bit is polynomial-time** when the widths `J` and `V` are. -/
theorem computableInPolyTime_runBit {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (cT dT : ℕ) {J V : List Bool → ℕ}
    (hJ : ComputableInPolyTime J encBits encUnary)
    (hV : ComputableInPolyTime V encBits encUnary) :
    ComputableInPolyTime (runBit tm cT dT J V) encBits encBool := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  have := ComputableInPolyTime.delimit
  have := computableInPolyTime_trueVars tm
  have hidx : ComputableInPolyTime (Var.index (k := k) (State := State)) encVar encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [runBit, queryWord]

section PolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] {a J : List Bool → ℕ}

/-- The length of the query words is polynomial-time. -/
theorem computableInPolyTime_wordLength
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (wordLength a J) encBits encUnary := by
  have := ComputableInPolyTime.delimit
  realize_ppt [wordLength]

/-- The number of steps of the run on the query words is polynomial-time. -/
theorem computableInPolyTime_steps (cT dT : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (steps cT dT a J) encBits encUnary := by
  have := computableInPolyTime_wordLength ha hJ
  realize_ppt [steps]

/-- The width of variable numbers is polynomial-time. -/
theorem computableInPolyTime_width (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (width cT dT cI a J) encBits encUnary := by
  have := computableInPolyTime_wordLength ha hJ
  have := computableInPolyTime_steps cT dT ha hJ
  realize_ppt [width]

/-- The number of the output variable is polynomial-time. -/
theorem computableInPolyTime_outVar (k : ℕ) (State : Type) [Fintype State]
    (cT dT : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (outVar (k := k) (State := State) cT dT a J) encBits encUnary := by
  have := computableInPolyTime_steps cT dT ha hJ
  have := computableInPolyTime_holds (k := k) (State := State)
  have hidx : ComputableInPolyTime (Var.index (k := k) (State := State)) encVar encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [outVar]

/-- The prefixes of the copies of `G` in the check circuit are polynomial-time. -/
theorem computableInPolyTime_checkPrefixes (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (checkPrefixes cT dT cI a J) encBits (encList encBits) := by
  have := computableInPolyTime_width cT dT cI ha hJ
  realize_ppt [checkPrefixes]

/-- The prefixes of the copies of `G` in the decoder are polynomial-time. -/
theorem computableInPolyTime_decoderPrefixes (k : ℕ) (State : Type) [Fintype State]
    (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (decoderPrefixes (k := k) (State := State) cT dT cI a J) encBits
      (encList encBits) := by
  have := computableInPolyTime_width cT dT cI ha hJ
  have := computableInPolyTime_outVar k State cT dT ha hJ
  realize_ppt [decoderPrefixes]

end PolyTime

section PolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  {tm : MultiTapeTM k Bool State} {cT dT cI : ℕ} {a J : List Bool → ℕ}

/-- The clauses of copy `j`, with the run tableau relabelled in one step. -/
theorem blockClauses_eq (x : List Bool) (j : ℕ) :
    blockClauses tm cT dT cI a J x j =
      (runTableau tm [] (wordLength a J x) (steps cT dT a J x)).relabel
          (fun v => j * width cT dT cI a J x + Var.index v) ++
        (List.range (wordLength a J x)).flatMap (certClauses cT dT cI a J x j) := by
  simp only [blockClauses, tableauOf, CNF.relabel, List.map_map]
  congr 2
  funext c
  simp only [Function.comp_apply, Clause.relabel, List.map_map, Prod.map_comp_map]
  rfl

open ComputableInPolyTime in
/-- The input clauses of copy `j` are polynomial-time. -/
theorem computableInPolyTime_certClauses
    (hJ : ComputableInPolyTime J encBits encUnary) (hW : ComputableInPolyTime
      (width cT dT cI a J) encBits encUnary) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => certClauses cT dT cI a J q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encCNF := by
  have _ := ComputableInPolyTime.delimit
  polytime [certClauses]

end PolyTime

section PolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] {a J : List Bool → ℕ}

/-- **The check formula is polynomial-time**: the run tableaux of the copies are renumbered into
their blocks by a renaming computed from the copy and the width. -/
theorem computableInPolyTime_checkFormula (tm : MultiTapeTM k Bool State) (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) :
    ComputableInPolyTime (checkFormula tm cT dT cI a J) encBits encCNF := by
  have hW := computableInPolyTime_width cT dT cI ha hJ
  have hL := computableInPolyTime_wordLength ha hJ
  have hS := computableInPolyTime_steps cT dT ha hJ
  have hblock : ComputableInPolyTime
      (fun p : List Bool × ℕ => blockClauses tm cT dT cI a J p.1 p.2)
      (encProd encBits encUnary) encCNF := by
    simp only [blockClauses_eq]
    have hrt : ComputableInPolyTime (fun p : List Bool × ℕ =>
        runTableau tm [] (wordLength a J p.1) (steps cT dT a J p.1))
        (encProd encBits encUnary) (encCNFOver encVar) := by
      have := computableInPolyTime_runTableau tm
      realize_ppt
    have hidx : ComputableInPolyTime (Var.index (k := k) (State := State)) encVar encUnary :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hrel := CNF.computableInPolyTime_relabelWithInput (encW := encNat)
      (f := fun (p : List Bool × ℕ) (v : Var k State) =>
        p.2 * width cT dT cI a J p.1 + Var.index v) hrt (by realize_ppt)
    have := computableInPolyTime_certClauses hJ hW
    realize_ppt
  realize_ppt [checkFormula]

/-- **The circuit `G` decoded from the guessed word has a polynomial-time code.** -/
theorem computableInPolyTime_guessed_code (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) (dG : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      (guessed cT dT cI a J dG p.1 p.2).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) := by
  have hW := computableInPolyTime_width cT dT cI ha hJ
  have hopt := Unbounded.computableInPolyTime_decodeExtCircuitCode
    (enc := encProd encBits encBits)
    (q := fun p : List Bool × List Bool => J p.1 + width cT dT cI a J p.1 + a p.1)
    (m := fun _ => 1)
    (w := fun p : List Bool × List Bool => p.2) (by realize_ppt) (.const 1) (by realize_ppt) dG
  have hcode : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((Unbounded.decodeExtCircuit dG (J p.1 + width cT dT cI a J p.1 + a p.1) 1 p.2).map
        Circuit.code).elim
        ([(Unbounded.ExtOp.ac (.or 0), ([] : List ℕ))],
          [J p.1 + width cT dT cI a J p.1 + a p.1])
        id)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) := by
    realize_ppt
  refine hcode.of_enc_eq fun p => congrArg _ ?_
  unfold guessed
  cases Unbounded.decodeExtCircuit dG (J p.1 + width cT dT cI a J p.1 + a p.1) 1 p.2 with
  | none => rfl
  | some W => simp

end PolyTime

section PolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] {a J : List Bool → ℕ}

/-- **The code of the check circuit is polynomial-time** from `x` and the guessed word `e`. -/
theorem computableInPolyTime_checkCircuit_code (tm : MultiTapeTM k Bool State) (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) (dG : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      (checkCircuit tm cT dT cI a J dG p.1 p.2).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) := by
  simp only [code_checkCircuit]
  have hW := computableInPolyTime_width cT dT cI ha hJ
  have ha' := ha.comp (fst encBits encBits)
  exact Circuit.computableInPolyTime_compCode (unary_to_binary.comp ha')
    (Unbounded.computableInPolyTime_cnfCheckCode (by realize_ppt)
      ((computableInPolyTime_checkFormula tm cT dT cI ha hJ).comp (fst encBits encBits)))
    (Unbounded.computableInPolyTime_withInputsCode ha'
      (Unbounded.computableInPolyTime_evalTableCode ha'
        (computableInPolyTime_guessed_code cT dT cI ha hJ dG)
        ((computableInPolyTime_checkPrefixes cT dT cI ha hJ).comp (fst encBits encBits))))

/-- **The code of the decoder is polynomial-time** from `x` and the guessed word `e`, when the
output variable is within the width. -/
theorem computableInPolyTime_decoderCircuit_code (k : ℕ) (State : Type) [Fintype State]
    (cT dT cI : ℕ)
    (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary) (dG : ℕ)
    (hv : ∀ x, outVar (k := k) (State := State) cT dT a J x ≤ width cT dT cI a J x) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      (decoderCircuit (k := k) (State := State) cT dT cI a J dG p.1 p.2).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) := by
  simp only [fun p : List Bool × List Bool => code_decoderCircuit (k := k) (State := State)
    (cT := cT) (dT := dT) (cI := cI) (a := a) (J := J) dG p.1 p.2 (hv p.1)]
  exact Unbounded.computableInPolyTime_evalTableCode (ha.comp (fst encBits encBits))
    (computableInPolyTime_guessed_code cT dT cI ha hJ dG)
    ((computableInPolyTime_decoderPrefixes k State cT dT cI ha hJ).comp (fst encBits encBits))

end PolyTime

end Compression

end Cslib.Circuits.Boolean.SymAnd
