/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness

/-!
# Complexity-theoretic collapse step toward Kabanets–Impagliazzo

This module formalizes the complexity-theoretic collapse engine for the Kabanets–Impagliazzo
derandomization-to-lower-bounds program (#16469, #891) [KabanetsImpagliazzo2004], [AroraBarak09],
conditional on bit-graph verification membership for `ZeroOnePermanent`:

1. Combining `NEXP ⊆ P/poly ⇒ NEXP = MA` (`Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly`),
   `MA ⊆ Σ₂ᵖ ⊆ PH` (`Cslib.Complexity.MA_subset_SigmaP_two`,
   `Cslib.Complexity.SigmaP_subset_PH`), and Toda + Valiant
   (`Cslib.Complexity.PH_subset_PWithOracle_bitGraph_zeroOnePermanent`) yields
   `NEXP ⊆ P^{bitGraph encBoolTable ZeroOnePermanent}` under `NEXP ⊆ P/poly`.
2. Combining this oracle collapse with `Cslib.Complexity.PWithOracle_subset_NP` and
   `Cslib.Complexity.not_NEXP_subset_NP` gives
   `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`.
3. Combining it with `Cslib.Complexity.PWithOracle_subset_NSUBEXP` and
   `Cslib.Complexity.not_NEXP_subset_NSUBEXP` gives
   `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`.

This module intentionally does not formalize or import the algebraic `PIT`-to-permanent circuit
verification step (tracked separately in #16468 and downstream milestones of #16469 / #891), so the
full PIT-to-circuit-lower-bounds implication remains open until those lemmas are connected.

## Main results

* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`:
  complexity-theoretic collapse step from `bitGraph ZeroOnePermanent ∈ NP ∩ coNP` to
  `NEXP \ P/poly ≠ ∅`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`:
  complexity-theoretic collapse step from `bitGraph ZeroOnePermanent ∈ NSUBEXP ∩ coNSUBEXP` to
  `NEXP \ P/poly ≠ ∅`.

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

/-- **Complexity-theoretic collapse step toward Kabanets–Impagliazzo (`NP ∩ coNP` case)**:
for #16469 / #891, if the bit graph of the 0/1 permanent lies in `NP ∩ coNP`, then
`NEXP ⊄ P/poly`. Deriving that permanent bit-graph membership from `PIT` remains open in #16468 /
#16469. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NP hperm.1 hperm.2)
  exact not_NEXP_subset_NP hsub

/-- **Complexity-theoretic collapse step toward Kabanets–Impagliazzo (`NSUBEXP ∩ coNSUBEXP` case)**:
for #16469 / #891, if both the bit graph of the 0/1 permanent and its complement lie in `NSUBEXP`,
then `NEXP ⊄ P/poly`. Deriving that permanent bit-graph membership from `PIT` remains open in
#16468 / #16469. -/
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

end Cslib.Circuits.Arithmetic
