/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp

/-!
# The Kabanets–Impagliazzo derandomization-implies-circuit-lower-bounds theorem

This module proves the Kabanets–Impagliazzo theorem (#16469, #891) [KabanetsImpagliazzo2004],
[AroraBarak09], combining the complexity-theoretic collapse engine with permanent circuit
verification (`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`):

1. Combining `NEXP ⊆ P/poly ⇒ NEXP = MA` (`Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly`),
   `MA ⊆ Σ₂ᵖ ⊆ PH` (`Cslib.Complexity.MA_subset_SigmaP_two`,
   `Cslib.Complexity.SigmaP_subset_PH`), and Toda + Valiant
   (`Cslib.Complexity.PH_subset_PWithOracle_bitGraph_zeroOnePermanent`) yields
   `NEXP ⊆ P^{bitGraph encBoolTable ZeroOnePermanent}` under `NEXP ⊆ P/poly`.
2. Combining this oracle collapse with `Cslib.Complexity.PWithOracle_subset_NP` and
   `Cslib.Complexity.not_NEXP_subset_NP` gives
   `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`; combining it
   with `Cslib.Complexity.PWithOracle_subset_NSUBEXP` and `Cslib.Complexity.not_NEXP_subset_NSUBEXP`
   gives `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`.
3. Plugging in the permanent verification theorems for `IntPIT` and rational `PIT` gives:
   * under `IntPIT ∈ NSUBEXP` (in particular `PIT ∈ NSUBEXP`), either `NEXP ⊄ P/poly` or
     `(permFamily ℤ)` has no integer arithmetic circuits of polynomial bit size
     (`kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP`, `kabanets_impagliazzo_of_PIT_mem_NSUBEXP`);
   * under `IntPIT ∈ NP` or `IntPIT ∈ P` (in particular `PIT ∈ NP` or `PITInP`), either
     `NEXP ⊄ P/poly` or `(permFamily ℤ)` has no integer arithmetic circuits of subexponential
     bit size (`kabanets_impagliazzo_of_IntPIT_mem_NP`, `kabanets_impagliazzo_of_PIT_mem_NP`,
     `kabanets_impagliazzo_of_IntPIT_mem_P`, `kabanets_impagliazzo_of_PITInP`), and in particular
     none of polynomial bit size (`HasPolyBitSizeIntCircuits.subexp`, equivalently polynomial size
     with constants `{0, 1, -1}` via `hasPolyBitSizeIntCircuits_iff_signType`).

This module does not import any `Circuit/Arithmetic/Separation/*` module.

## Main results

* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`:
  collapse step from `bitGraph ZeroOnePermanent ∈ NP ∩ coNP` to `NEXP \ P/poly ≠ ∅`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`:
  collapse step from `bitGraph ZeroOnePermanent ∈ NSUBEXP ∩ coNSUBEXP` to `NEXP \ P/poly ≠ ∅`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP` and
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NSUBEXP`: `IntPIT ∈ NSUBEXP` (resp.
  `PIT ∈ NSUBEXP`) implies `NEXP ⊄ P/poly` or `¬ (permFamily ℤ).HasPolyBitSizeIntCircuits`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_P`, and
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PITInP`: `IntPIT ∈ NP`, `PIT ∈ NP`,
  `IntPIT ∈ P`, or `PITInP` implies `NEXP ⊄ P/poly` or
  `¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Under `NEXP ⊆ P/poly`, every language in `NEXP` is polynomial-time Turing reducible to the
bit graph of the 0/1 permanent, combining `NEXP ⊆ P/poly ⇒ NEXP = MA`, `MA ⊆ Σ₂ᵖ ⊆ PH`, and
Toda + Valiant (`PH ⊆ P^{bitGraph ZeroOnePermanent}`). -/
private theorem NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    NEXP encBits ⊆ PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  rw [NEXP_eq_MA_of_NEXP_subset_PPoly hN encBits]
  exact (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2)).trans
    PH_subset_PWithOracle_bitGraph_zeroOnePermanent

/-- **Complexity-theoretic collapse step (`NP ∩ coNP` case)**: if the bit graph of the 0/1
permanent lies in `NP ∩ coNP`, then `NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NP hperm.1 hperm.2)
  exact not_NEXP_subset_NP hsub

/-- **Complexity-theoretic collapse step (`NSUBEXP ∩ coNSUBEXP` case)**: if both the bit graph of
the 0/1 permanent and its complement lie in `NSUBEXP`, then `NEXP ⊄ P/poly`. Combined with permanent
verification below to prove the full Kabanets–Impagliazzo theorems. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits)
    (hperm_c : (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NSUBEXP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NSUBEXP hperm hperm_c)
  exact not_NEXP_subset_NSUBEXP hsub

/-- **Kabanets–Impagliazzo theorem (`IntPIT ∈ NSUBEXP` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if integer polynomial identity testing lies in `NSUBEXP`, then either `NEXP` is not
contained in `P/poly` or the generic integer permanent family has no integer arithmetic circuits of
polynomial bit size (equivalently, polynomial-size circuits over `arithSignature SignType`). -/
theorem kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits := by
  by_cases hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- **Kabanets–Impagliazzo theorem (`PIT ∈ NSUBEXP` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if rational polynomial identity testing lies in `NSUBEXP`, then either `NEXP` is
not contained in `P/poly` or the generic integer permanent family has no integer arithmetic circuits
of polynomial bit size. -/
theorem kabanets_impagliazzo_of_PIT_mem_NSUBEXP
    (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP (polyTimeReducible_IntPIT_PIT.mem_NSUBEXP hPIT)

/-- **Kabanets–Impagliazzo theorem (`IntPIT ∈ NP` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if integer polynomial identity testing lies in `NP`, then either `NEXP` is not
contained in `P/poly` or the generic integer permanent family has no integer arithmetic circuits of
subexponential bit size. -/
theorem kabanets_impagliazzo_of_IntPIT_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits := by
  by_cases hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm))
  · exact Or.inr hperm

/-- **Kabanets–Impagliazzo theorem (`PIT ∈ NP` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if rational polynomial identity testing lies in `NP`, then either `NEXP` is not
contained in `P/poly` or the generic integer permanent family has no integer arithmetic circuits of
subexponential bit size. -/
theorem kabanets_impagliazzo_of_PIT_mem_NP
    (hPIT : PIT ∈ NP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NP (polyTimeReducible_IntPIT_PIT.mem_NP hPIT)

/-- **Kabanets–Impagliazzo theorem (`IntPIT ∈ P` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if deterministic polynomial time decides integer polynomial identity testing, then
either `NEXP` is not contained in `P/poly` or the generic integer permanent family has no integer
arithmetic circuits of subexponential bit size. -/
theorem kabanets_impagliazzo_of_IntPIT_mem_P
    (hPIT : IntPIT ∈ P (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_IntPIT_mem_NP (P_subset_NP hPIT)

/-- **Kabanets–Impagliazzo theorem (`PITInP` regime)** [KabanetsImpagliazzo2004],
[AroraBarak09]: if rational polynomial identity testing lies in `P`, then either `NEXP` is not
contained in `P/poly` or the generic integer permanent family has no integer arithmetic circuits of
subexponential bit size (and hence none of polynomial bit size). -/
theorem kabanets_impagliazzo_of_PITInP (hPIT : PITInP) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  kabanets_impagliazzo_of_PIT_mem_NP (P_subset_NP hPIT)

end Cslib.Circuits.Arithmetic
