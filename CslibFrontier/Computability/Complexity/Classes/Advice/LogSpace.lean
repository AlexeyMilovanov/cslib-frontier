/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Logarithmic and nondeterministic logarithmic space with advice (`L/poly` and `NL/poly`)

Instantiates the general encoding-indexed advice operators `Cslib.Complexity.WithAdvice` and
`Cslib.Complexity.WithPolyAdvice` (`Advice.lean`) at deterministic (`L`) and nondeterministic
(`NL`) logarithmic space, together with the bit-language specializations `LWithAdvice`,
`NLWithAdvice`, `coNLWithAdvice`, `LPoly`, `NLPoly`, and `coNLPoly`.

As in `Advice.lean`, advice and instance are encoded as `encProd encBits enc (advice |enc a|, a)`
(space is logarithmic in the complete encoded pair length, which is `O(log |enc a|)` whenever the
advice length is polynomially bounded).

## Main definitions

* `Cslib.Complexity.LWithAdvice`, `Cslib.Complexity.NLWithAdvice`,
  `Cslib.Complexity.coNLWithAdvice`: deterministic, nondeterministic, and co-nondeterministic
  logarithmic space on bit languages with exact advice length `length n`.
* `Cslib.Complexity.LPoly`, `Cslib.Complexity.NLPoly`, `Cslib.Complexity.coNLPoly`: **`L/poly`**,
  **`NL/poly`**, and **`coNL/poly`** on bit languages.

## Main results

* `Cslib.Complexity.L_subset_WithAdvice`, `Cslib.Complexity.WithAdvice_L_zero_eq`,
  `Cslib.Complexity.L_subset_WithPolyAdvice`, `Cslib.Complexity.NL_subset_WithAdvice`,
  `Cslib.Complexity.WithAdvice_NL_zero_eq`, `Cslib.Complexity.NL_subset_WithPolyAdvice`:
  general encoding-indexed API.
* `Cslib.Complexity.L_subset_LWithAdvice`, `Cslib.Complexity.LWithAdvice_zero_eq_L`,
  `Cslib.Complexity.L_subset_LPoly`.
* `Cslib.Complexity.NL_subset_NLWithAdvice`, `Cslib.Complexity.NLWithAdvice_zero_eq_NL`,
  `Cslib.Complexity.NL_subset_NLPoly`.
* `Cslib.Complexity.LWithAdvice_subset_NLWithAdvice`, `Cslib.Complexity.LPoly_subset_NLPoly`,
  `Cslib.Complexity.NLWithAdvice_subset_PWithAdvice`.
* `Cslib.Complexity.compl_mem_LWithAdvice`, `Cslib.Complexity.compl_mem_LPoly`,
  `Cslib.Complexity.compl_mem_NLWithAdvice`, `Cslib.Complexity.compl_mem_NLPoly`,
  `Cslib.Complexity.NLWithAdvice_eq_coNLWithAdvice`, `Cslib.Complexity.NLPoly_eq_coNLPoly`:
  closure under complement and **`NL/poly = coNL/poly`** via Immerman–Szelepcsényi
  (`compl_mem_NL`) [Immerman1988], [Szelepcsenyi1987].

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.3][AroraBarak09]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [M. Sipser, *Introduction to the Theory of Computation*, Sections 8.4 & 8.6][Sipser2013]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

section GeneralEncoding

variable {α : Type}

/-- Deterministic logspace on any encoding `enc` ignores advice of any specified length. -/
theorem L_subset_WithAdvice (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    L enc ⊆ WithAdvice L enc length :=
  subset_WithAdvice length fun _ hA =>
    LogSpaceReducible.mem_L ⟨Prod.snd, ComputableInLogSpace.snd encBits enc, fun _ => Iff.rfl⟩ hA

/-- Zero advice recovers ordinary deterministic logarithmic space `L enc`. -/
@[simp, scoped grind =] theorem WithAdvice_L_zero_eq (enc : α ↪ List Bool) :
    WithAdvice L enc (fun _ => 0) = L enc :=
  WithAdvice_zero_eq
    (fun _ hA =>
      LogSpaceReducible.mem_L ⟨Prod.snd, ComputableInLogSpace.snd encBits enc, fun _ => Iff.rfl⟩ hA)
    (fun _ hB =>
      LogSpaceReducible.mem_L
        ⟨fun a => ([], a), ComputableInLogSpace.pair
          (ComputableInLogSpace.const ([] : List Bool)) ComputableInLogSpace.id,
          fun _ => Iff.rfl⟩ hB)

/-- **`L ⊆ L/poly`** for any encoding `enc`. -/
theorem L_subset_WithPolyAdvice (enc : α ↪ List Bool) : L enc ⊆ WithPolyAdvice L enc :=
  (L_subset_WithAdvice enc (fun _ => 0)).trans
    (WithAdvice_subset_WithPolyAdvice (PolynomiallyBounded.const 0))

/-- Nondeterministic logspace on any encoding `enc` ignores advice of any specified length. -/
theorem NL_subset_WithAdvice (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    NL enc ⊆ WithAdvice NL enc length :=
  subset_WithAdvice length fun _ hA =>
    LogSpaceReducible.mem_NL ⟨Prod.snd, ComputableInLogSpace.snd encBits enc, fun _ => Iff.rfl⟩ hA

/-- Zero advice recovers ordinary nondeterministic logarithmic space `NL enc`. -/
@[simp, scoped grind =] theorem WithAdvice_NL_zero_eq (enc : α ↪ List Bool) :
    WithAdvice NL enc (fun _ => 0) = NL enc :=
  WithAdvice_zero_eq
    (fun _ hA =>
      LogSpaceReducible.mem_NL ⟨Prod.snd, ComputableInLogSpace.snd encBits enc,
        fun _ => Iff.rfl⟩ hA)
    (fun _ hB =>
      LogSpaceReducible.mem_NL
        ⟨fun a => ([], a), ComputableInLogSpace.pair
          (ComputableInLogSpace.const ([] : List Bool)) ComputableInLogSpace.id,
          fun _ => Iff.rfl⟩ hB)

/-- **`NL ⊆ NL/poly`** for any encoding `enc`. -/
theorem NL_subset_WithPolyAdvice (enc : α ↪ List Bool) : NL enc ⊆ WithPolyAdvice NL enc :=
  (NL_subset_WithAdvice enc (fun _ => 0)).trans
    (WithAdvice_subset_WithPolyAdvice (PolynomiallyBounded.const 0))

end GeneralEncoding

/-- Deterministic logarithmic space with an arbitrary advice family of exact length `length n` at
input length `n` (`WithAdvice L encBits length`). The machine reads
`encProd encBits encBits (advice x.length, x)` (space is logarithmic in the complete encoded pair
length). -/
@[expose] def LWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  WithAdvice L encBits length

/-- **`L/poly`**: bit languages decidable in deterministic logarithmic space with polynomially
bounded advice (`WithPolyAdvice L encBits`). -/
@[expose] def LPoly : Set (Set (List Bool)) :=
  WithPolyAdvice L encBits

/-- Nondeterministic logarithmic space with an arbitrary advice family of exact length `length n`
at input length `n` (`WithAdvice NL encBits length`). The machine reads
`encProd encBits encBits (advice x.length, x)` (space is logarithmic in the complete encoded pair
length). -/
@[expose] def NLWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  WithAdvice NL encBits length

/-- **`NL/poly`**: bit languages decidable in nondeterministic logarithmic space with polynomially
bounded advice (`WithPolyAdvice NL encBits`). -/
@[expose] def NLPoly : Set (Set (List Bool)) :=
  WithPolyAdvice NL encBits

/-- Complements of bit languages in `NLWithAdvice length` (`coNL/length`), mirroring `coNL`. -/
@[expose] def coNLWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {S | Sᶜ ∈ NLWithAdvice length}

/-- **`coNL/poly`**: complements of bit languages in `NLPoly`. -/
@[expose] def coNLPoly : Set (Set (List Bool)) :=
  {S | Sᶜ ∈ NLPoly}

/-- Deterministic logspace ignores advice of any specified length. -/
theorem L_subset_LWithAdvice (length : ℕ → ℕ) : L encBits ⊆ LWithAdvice length :=
  L_subset_WithAdvice encBits length

/-- Zero advice recovers ordinary deterministic logarithmic space `L`. -/
@[simp, scoped grind =] theorem LWithAdvice_zero_eq_L : LWithAdvice (fun _ => 0) = L encBits :=
  WithAdvice_L_zero_eq encBits

/-- **`L ⊆ L/poly`**. -/
theorem L_subset_LPoly : L encBits ⊆ LPoly :=
  L_subset_WithPolyAdvice encBits

/-- **`L/length ⊆ NL/length`**. -/
theorem LWithAdvice_subset_NLWithAdvice (length : ℕ → ℕ) :
    LWithAdvice length ⊆ NLWithAdvice length :=
  WithAdvice.mono_class L_subset_NL

/-- **`L/poly ⊆ NL/poly`**. -/
theorem LPoly_subset_NLPoly : LPoly ⊆ NLPoly :=
  WithPolyAdvice.mono_class L_subset_NL

/-- Nondeterministic logspace ignores advice of any specified length. -/
theorem NL_subset_NLWithAdvice (length : ℕ → ℕ) : NL encBits ⊆ NLWithAdvice length :=
  NL_subset_WithAdvice encBits length

/-- Zero advice recovers ordinary nondeterministic logarithmic space `NL`. -/
@[simp, scoped grind =] theorem NLWithAdvice_zero_eq_NL : NLWithAdvice (fun _ => 0) = NL encBits :=
  WithAdvice_NL_zero_eq encBits

/-- **`NL ⊆ NL/poly`**. -/
theorem NL_subset_NLPoly : NL encBits ⊆ NLPoly :=
  NL_subset_WithPolyAdvice encBits

/-- **`NL/length ⊆ P/length`**. -/
theorem NLWithAdvice_subset_PWithAdvice (length : ℕ → ℕ) :
    NLWithAdvice length ⊆ PWithAdvice length :=
  WithAdvice.mono_class NL_subset_P

/-- **`L/length` is closed under complement.** -/
theorem compl_mem_LWithAdvice {length : ℕ → ℕ} {S : Set (List Bool)}
    (h : S ∈ LWithAdvice length) : Sᶜ ∈ LWithAdvice length :=
  compl_mem_WithAdvice (fun _ hA => compl_mem_L hA) h

/-- **`L/poly` is closed under complement.** -/
theorem compl_mem_LPoly {S : Set (List Bool)} (h : S ∈ LPoly) : Sᶜ ∈ LPoly :=
  compl_mem_WithPolyAdvice (fun _ hA => compl_mem_L hA) h

/-- **`NL/length` is closed under complement** (Immerman–Szelepcsényi) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem compl_mem_NLWithAdvice {length : ℕ → ℕ} {S : Set (List Bool)}
    (h : S ∈ NLWithAdvice length) : Sᶜ ∈ NLWithAdvice length :=
  compl_mem_WithAdvice (fun _ hA => compl_mem_NL hA) h

/-- **`NL/poly` is closed under complement** (Immerman–Szelepcsényi) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem compl_mem_NLPoly {S : Set (List Bool)} (h : S ∈ NLPoly) : Sᶜ ∈ NLPoly :=
  compl_mem_WithPolyAdvice (fun _ hA => compl_mem_NL hA) h

/-- **`NL/length = coNL/length`** via Immerman–Szelepcsényi (`compl_mem_NLWithAdvice`)
[Immerman1988], [Szelepcsenyi1987]. -/
theorem NLWithAdvice_eq_coNLWithAdvice (length : ℕ → ℕ) :
    NLWithAdvice length = coNLWithAdvice length := by
  ext S
  exact ⟨fun h => compl_mem_NLWithAdvice h, fun h => compl_compl S ▸ compl_mem_NLWithAdvice h⟩

/-- **`NL/poly = coNL/poly`** via Immerman–Szelepcsényi (`compl_mem_NLPoly`) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem NLPoly_eq_coNLPoly : NLPoly = coNLPoly := by
  ext S
  exact ⟨fun h => compl_mem_NLPoly h, fun h => compl_compl S ▸ compl_mem_NLPoly h⟩

end Cslib.Complexity
