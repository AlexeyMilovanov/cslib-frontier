/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.LocalHamiltonian
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CSS quantum error-correcting codes, coset clusters, and energy-syndrome bounds

A binary **Calderbank-Shor-Steane (CSS) code** ([CalderbankShor1996], [Steane1996]) on `n` qubits
is specified by a pair of binary parity-check matrices `hx : Matrix (Fin mX) (Fin n) Bool` and
`hz : Matrix (Fin mZ) (Fin n) Bool` whose rows are pairwise orthogonal over `𝔽₂`
(`Cslib.Quantum.CSSCode`). Its `X`- and `Z`-codes `codeX = ker hx` and `codeZ = ker hz` contain
the dual stabilizer row spaces `stabZ = codeZ⊥ ≤ codeX` and `stabX = codeX⊥ ≤ codeZ`, yielding
logical dimension `logicalDim = dim codeZ - dim stabX = dim codeX - dim stabZ ≥ n - mX - mZ` and
stabilizer cardinality identity `|stabX| · |stabZ| · 2^k = 2^n`.

To connect CSS codes with low-energy quantum states and clustering arguments
([EldarHarrow2017, §4, Cor. 43]; [AnshuBreuckmannNirkhe2023, §2]), this module develops four
tightly linked layers:

1. **CSS subspaces, distances, locality, and soundness** (`CSSCode.codeX`, `CSSCode.codeZ`,
   `CSSCode.stabX`, `CSSCode.stabZ`, `CSSCode.logicalDim`, `CSSCode.HasDistanceZ`,
   `CSSCode.HasDistanceX`, `CSSCode.IsLocal`, `codeDist`, `CSSCode.HasSoundnessZ`,
   `CSSCode.HasSoundnessX`): algebraic duality via `Cslib.Code.parityCheckCode` and
   `Cslib.BitString.orthogonal`, minimum Hamming distance to a binary subspace, and linear
   soundness (local testability) bounds relating syndrome weight to code distance.
2. **Coset clusters** (`CSSCode.clusterZ`, `CSSCode.clusterX`): `r`-fattened stabilizer cosets
   `{z | ∃ u ∈ stabX, d(z, c + u) ≤ r}`. Each cluster has cardinality at most
   `|stabX| · |B_H(n, r)|`; distinct logical cosets stay separated by at least `dZ - 2r` when
   `2r < dZ`; and a complete family of `2^k` logical coset representatives partitions the
   `r`-neighborhood `{z | codeDist codeZ z ≤ r}` into pairwise disjoint clusters.
3. **Computational/`X`-basis marginals** (`diagProbZ`, `diagProbX`): reusing the canonical
   `n`-qubit Hadamard matrix `Cslib.Quantum.hadamardN` from `HadamardTransform`, defines the
   probability distributions `p_Z(z) = ρ_{z,z}` and `p_X(x) = (H^{⊗n} ρ H^{⊗n})_{x,x}` of a
   density matrix `ρ`.
4. **CSS check Hamiltonians and Markov clustering** (`CSSCode.toCheckHamiltonian`,
   `CSSCode.energy_eq_expected_syndrome`, `CSSCode.markov_codeDistZ_gt_le`,
   `CSSCode.markov_codeDistX_gt_le`, `CSSCode.markov_notMem_codeZ_le`,
   `CSSCode.markov_notMem_codeX_le`): every CSS code defines a commuting, frustration-free
   `CheckHamiltonian` whose unnormalized energy equals the sum of expected `X`- and `Z`-syndrome
   weights; combined with soundness, Markov's inequality concentrates `p_Z` and `p_X` on the
   `r`-neighborhoods of `codeZ` and `codeX`.

## Main definitions

* `Cslib.Quantum.CSSCode`: a binary CSS code `(hx, hz)` with pairwise orthogonal rows.
* `Cslib.Quantum.CSSCode.dual`: the `X ↔ Z` dual CSS code.
* `Cslib.Quantum.CSSCode.codeX`, `Cslib.Quantum.CSSCode.codeZ`,
  `Cslib.Quantum.CSSCode.stabX`, `Cslib.Quantum.CSSCode.stabZ`,
  `Cslib.Quantum.CSSCode.logicalDim`: CSS subspaces and number of logical qubits.
* `Cslib.Quantum.CSSCode.HasDistanceZ`, `Cslib.Quantum.CSSCode.HasDistanceX`,
  `Cslib.Quantum.CSSCode.IsLocal`, `Cslib.Quantum.codeDist`,
  `Cslib.Quantum.CSSCode.HasSoundnessZ`, `Cslib.Quantum.CSSCode.HasSoundnessX`:
  quantum distances, check locality, Hamming distance to a subspace, and soundness.
* `Cslib.Quantum.CSSCode.clusterZ`, `Cslib.Quantum.CSSCode.clusterX`:
  `r`-fattened stabilizer cosets in the `Z`- and `X`-bases.
* `Cslib.Quantum.diagProbZ`, `Cslib.Quantum.diagProbX`:
  `Z`- and `X`-basis diagonal measurement distributions of a state.
* `Cslib.Quantum.CSSCode.toCheckHamiltonian`: the CSS stabilizer check Hamiltonian.

## Main results

* `Cslib.Quantum.CSSCode.stabX_le_codeZ`, `Cslib.Quantum.CSSCode.stabZ_le_codeX`,
  `Cslib.Quantum.CSSCode.logicalDim_eq_X`, `Cslib.Quantum.CSSCode.n_sub_mX_sub_mZ_le_logicalDim`,
  `Cslib.Quantum.CSSCode.card_stabX_mul_card_stabZ`: CSS duality and dimension/cardinality laws.
* `Cslib.Quantum.CSSCode.card_clusterZ_le`, `Cslib.Quantum.CSSCode.clusterZ_separated`,
  `Cslib.Quantum.CSSCode.exists_cosetRepsZ`, `Cslib.Quantum.CSSCode.biUnion_clusterZ_eq` (and
  their `X`-duals): size, separation, and covering properties of `r`-fattened coset clusters.
* `Cslib.Quantum.CSSCode.toCheckHamiltonian_commuting`,
  `Cslib.Quantum.CSSCode.toCheckHamiltonian_frustrationFree`,
  `Cslib.Quantum.CSSCode.energy_eq_expected_syndrome`: commutativity, frustration-freeness, and
  the exact energy-syndrome identity.
* `Cslib.Quantum.CSSCode.markov_codeDistZ_gt_le`, `Cslib.Quantum.CSSCode.markov_codeDistX_gt_le`,
  `Cslib.Quantum.CSSCode.markov_notMem_codeZ_le`, `Cslib.Quantum.CSSCode.markov_notMem_codeX_le`:
  Markov concentration of `Z`- and `X`-basis distributions onto low-distance code neighborhoods.

## References

* [A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
* [L. Eldar and A. W. Harrow, *Local Hamiltonians Whose Ground States Are Hard to Approximate*]
  [EldarHarrow2017], §4, Cor. 43
* [A. Anshu, N. P. Breuckmann, and C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*]
  [AnshuBreuckmannNirkhe2023], §2
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-! ### 1. CSS codes, subspaces, distances, locality, and soundness -/

/-- A binary **CSS quantum error-correcting code** ([CalderbankShor1996], [Steane1996]) on `n`
qubits with `mX` `X`-checks and `mZ` `Z`-checks whose binary parity-check rows are pairwise
orthogonal over `𝔽₂`. -/
structure CSSCode (n mX mZ : ℕ) where
  /-- Parity-check matrix whose rows define the `X`-stabilizer checks. -/
  hx : Matrix (Fin mX) (Fin n) Bool
  /-- Parity-check matrix whose rows define the `Z`-stabilizer checks. -/
  hz : Matrix (Fin mZ) (Fin n) Bool
  /-- Every `X`-check row is orthogonal over `𝔽₂` to every `Z`-check row. -/
  orth : ∀ (i : Fin mX) (j : Fin mZ), hx i ⬝ᵥ hz j = false

namespace CSSCode

variable {n mX mZ : ℕ}

/-- Swapping the `X`- and `Z`-check matrices yields the dual CSS code. -/
@[expose] def dual (C : CSSCode n mX mZ) : CSSCode n mZ mX where
  hx := C.hz
  hz := C.hx
  orth j i := by
    rw [dotProduct_comm]
    exact C.orth i j

/-- The classical binary code `ker hx` of strings commuting with all `X`-checks. -/
@[expose] def codeX (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.Code.parityCheckCode C.hx

/-- The classical binary code `ker hz` of strings commuting with all `Z`-checks. -/
@[expose] def codeZ (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.Code.parityCheckCode C.hz

/-- The `X`-stabilizer subspace `codeX⊥` (the row space of `hx`). -/
@[expose] def stabX (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.BitString.orthogonal C.codeX

/-- The `Z`-stabilizer subspace `codeZ⊥` (the row space of `hz`). -/
@[expose] def stabZ (C : CSSCode n mX mZ) : Submodule Bool (Fin n → Bool) :=
  Cslib.BitString.orthogonal C.codeZ

instance instDecidableMemCodeX (C : CSSCode n mX mZ) : DecidablePred (· ∈ C.codeX) :=
  Cslib.Code.instDecidableMemParityCheckCode C.hx

instance instDecidableMemCodeZ (C : CSSCode n mX mZ) : DecidablePred (· ∈ C.codeZ) :=
  Cslib.Code.instDecidableMemParityCheckCode C.hz

/-- Every `X`-check row lies in `stabX`. -/
theorem hx_row_mem_stabX (C : CSSCode n mX mZ) (i : Fin mX) : C.hx i ∈ C.stabX := by
  rw [stabX, Cslib.BitString.mem_orthogonal]
  intro x hx
  rw [dotProduct_comm]
  exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hx i

/-- Every `Z`-check row lies in `stabZ`. -/
theorem hz_row_mem_stabZ (C : CSSCode n mX mZ) (j : Fin mZ) : C.hz j ∈ C.stabZ :=
  C.dual.hx_row_mem_stabX j

/-- Every `Z`-check row lies in `codeX`. -/
theorem hz_row_mem_codeX (C : CSSCode n mX mZ) (j : Fin mZ) : C.hz j ∈ C.codeX := by
  rw [codeX, Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct]
  intro i
  exact C.orth i j

/-- Every `X`-check row lies in `codeZ`. -/
theorem hx_row_mem_codeZ (C : CSSCode n mX mZ) (i : Fin mX) : C.hx i ∈ C.codeZ :=
  C.dual.hz_row_mem_codeX i

/-- Orthogonality of `hx` and `hz` implies `stabX ≤ codeZ`. -/
theorem stabX_le_codeZ (C : CSSCode n mX mZ) : C.stabX ≤ C.codeZ := by
  intro z hz
  rw [codeZ, Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct]
  intro j
  exact (Cslib.BitString.mem_orthogonal.mp hz) (C.hz j) (C.hz_row_mem_codeX j)

/-- Orthogonality of `hx` and `hz` implies `stabZ ≤ codeX`. -/
theorem stabZ_le_codeX (C : CSSCode n mX mZ) : C.stabZ ≤ C.codeX :=
  C.dual.stabX_le_codeZ

/-- Dimension duality for the `X` sector: `dim stabX + dim codeX = n`. -/
theorem finrank_stabX_add_codeX (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabX + Module.finrank Bool C.codeX = n := by
  rw [stabX]
  simpa only [Fintype.card_fin] using
    Cslib.BitString.finrank_orthogonal_add_finrank_bool C.codeX

/-- Dimension duality for the `Z` sector: `dim stabZ + dim codeZ = n`. -/
theorem finrank_stabZ_add_codeZ (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabZ + Module.finrank Bool C.codeZ = n :=
  C.dual.finrank_stabX_add_codeX

private theorem finrank_mono_bool {U V : Submodule Bool (Fin n → Bool)} (hUV : U ≤ V) :
    Module.finrank Bool U ≤ Module.finrank Bool V := by
  rw [← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) U,
    ← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) V]
  exact Submodule.finrank_mono ((Cslib.BitString.submoduleZModIso (Fin n)).monotone hUV)

/-- `dim stabX ≤ dim codeZ`. -/
theorem finrank_stabX_le_codeZ (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabX ≤ Module.finrank Bool C.codeZ :=
  finrank_mono_bool C.stabX_le_codeZ

/-- `dim stabZ ≤ dim codeX`. -/
theorem finrank_stabZ_le_codeX (C : CSSCode n mX mZ) :
    Module.finrank Bool C.stabZ ≤ Module.finrank Bool C.codeX :=
  C.dual.finrank_stabX_le_codeZ

/-- The number of logical qubits `k = dim codeZ - dim stabX` encoded by `C`. -/
@[expose] noncomputable def logicalDim (C : CSSCode n mX mZ) : ℕ :=
  Module.finrank Bool C.codeZ - Module.finrank Bool C.stabX

/-- The logical dimension is symmetric between `X` and `Z`: `k = dim codeX - dim stabZ`. -/
theorem logicalDim_eq_X (C : CSSCode n mX mZ) :
    C.logicalDim = Module.finrank Bool C.codeX - Module.finrank Bool C.stabZ := by
  have hX := C.finrank_stabX_add_codeX
  have hZ := C.finrank_stabZ_add_codeZ
  have hleZ := C.finrank_stabX_le_codeZ
  have hleX := C.finrank_stabZ_le_codeX
  rw [logicalDim]
  omega

/-- The dual CSS code has the same logical dimension. -/
theorem logicalDim_dual (C : CSSCode n mX mZ) : C.dual.logicalDim = C.logicalDim := by
  exact C.logicalDim_eq_X.symm

/-- The `X`-stabilizer dimension is at most `mX`. -/
theorem finrank_stabX_le_mX (C : CSSCode n mX mZ) : Module.finrank Bool C.stabX ≤ mX := by
  have h1 := C.finrank_stabX_add_codeX
  have h2 := Cslib.Code.finrank_parityCheckCode_bool_add_rank C.hx
  rw [Fintype.card_fin] at h2
  have h3 := Matrix.rank_le_card_height (C.hx.map Cslib.BitString.bitEquiv.symm)
  rw [Fintype.card_fin] at h3
  change (C.hx.map Cslib.BitString.bitEquiv.symm).rank + Module.finrank Bool C.codeX = n at h2
  omega

/-- The `Z`-stabilizer dimension is at most `mZ`. -/
theorem finrank_stabZ_le_mZ (C : CSSCode n mX mZ) : Module.finrank Bool C.stabZ ≤ mZ :=
  C.dual.finrank_stabX_le_mX

/-- Singleton-style lower bound on logical qubits: `n - mX - mZ ≤ logicalDim`. -/
theorem n_sub_mX_sub_mZ_le_logicalDim (C : CSSCode n mX mZ) :
    n - mX - mZ ≤ C.logicalDim := by
  have hZ := C.finrank_stabZ_add_codeZ
  have hmX := C.finrank_stabX_le_mX
  have hmZ := C.finrank_stabZ_le_mZ
  rw [logicalDim]
  omega

/-- Cardinality of `stabX` is `2 ^ dim stabX`. -/
theorem card_stabX_eq (C : CSSCode n mX mZ) :
    Nat.card C.stabX = 2 ^ Module.finrank Bool C.stabX :=
  Cslib.BitString.natCard_submodule_bool C.stabX

/-- Cardinality of `stabZ` is `2 ^ dim stabZ`. -/
theorem card_stabZ_eq (C : CSSCode n mX mZ) :
    Nat.card C.stabZ = 2 ^ Module.finrank Bool C.stabZ :=
  Cslib.BitString.natCard_submodule_bool C.stabZ

/-- Exact CSS cardinality identity: `|stabX| · |stabZ| · 2^k = 2^n`. -/
theorem card_stabX_mul_card_stabZ (C : CSSCode n mX mZ) :
    Nat.card C.stabX * Nat.card C.stabZ * 2 ^ C.logicalDim = 2 ^ n := by
  rw [C.card_stabX_eq, C.card_stabZ_eq, ← pow_add, ← pow_add]
  congr 1
  have hZ := C.finrank_stabZ_add_codeZ
  have hle := C.finrank_stabX_le_codeZ
  rw [logicalDim]
  omega

/-- `C` has `Z`-basis coset separation (quantum `X`-operator distance) at least `dZ` if every
nontrivial `Z`-basis coset difference `z ∈ codeZ \ stabX` (corresponding to a nontrivial logical
`X`-operator `X^z`) has Hamming weight at least `dZ`. -/
@[expose] def HasDistanceZ (C : CSSCode n mX mZ) (dZ : ℕ) : Prop :=
  ∀ z ∈ C.codeZ, z ∉ C.stabX → dZ ≤ hammingNorm z

/-- `C` has `X`-basis coset separation (quantum `Z`-operator distance) at least `dX` if every
nontrivial `X`-basis coset difference `x ∈ codeX \ stabZ` (corresponding to a nontrivial logical
`Z`-operator `Z^x`) has Hamming weight at least `dX`. -/
@[expose] def HasDistanceX (C : CSSCode n mX mZ) (dX : ℕ) : Prop :=
  ∀ x ∈ C.codeX, x ∉ C.stabZ → dX ≤ hammingNorm x

/-- `C` is `w`-local if every `X`-check and every `Z`-check acts on at most `w` qubits. -/
@[expose] def IsLocal (C : CSSCode n mX mZ) (w : ℕ) : Prop :=
  (∀ i, hammingNorm (C.hx i) ≤ w) ∧ (∀ j, hammingNorm (C.hz j) ≤ w)

end CSSCode

/-! ### Hamming distance to a binary subspace -/

/-- The minimum Hamming distance from `x : Fin n → Bool` to a binary linear subspace `S`. -/
@[expose] noncomputable def codeDist {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    (x : Fin n → Bool) : ℕ :=
  letI := Classical.decPred (· ∈ S)
  ((Finset.univ.filter (· ∈ S)).image (hammingDist x)).min'
    ⟨hammingDist x 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.zero_mem⟩, rfl⟩⟩

/-- `codeDist S x` is at most the Hamming distance to any codeword `c ∈ S`. -/
theorem codeDist_le {n : ℕ} (S : Submodule Bool (Fin n → Bool)) {x c : Fin n → Bool}
    (hc : c ∈ S) : codeDist S x ≤ hammingDist x c := by
  let _ := Classical.decPred (· ∈ S)
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

/-- Every word `x` has a closest codeword `c ∈ S` achieving `codeDist S x`. -/
theorem exists_mem_hammingDist_eq_codeDist {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    (x : Fin n → Bool) : ∃ c ∈ S, hammingDist x c = codeDist S x := by
  let _ := Classical.decPred (· ∈ S)
  have hne : ((Finset.univ.filter (· ∈ S)).image (hammingDist x)).Nonempty :=
    ⟨hammingDist x 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.zero_mem⟩, rfl⟩⟩
  have hmem := Finset.min'_mem ((Finset.univ.filter (· ∈ S)).image (hammingDist x)) hne
  rcases Finset.mem_image.mp hmem with ⟨c, hc, hdist⟩
  exact ⟨c, (Finset.mem_filter.mp hc).2, hdist⟩

/-- `codeDist S x ≤ n`. -/
theorem codeDist_le_n {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) :
    codeDist S x ≤ n := by
  calc codeDist S x ≤ hammingDist x 0 := codeDist_le S S.zero_mem
    _ = hammingNorm x := hammingDist_zero_right x
    _ = Cslib.BitString.weight x := (Cslib.BitString.weight_eq_hammingNorm x).symm
    _ ≤ n := Cslib.BitString.weight_le_length x

/-- `codeDist S x = 0` iff `x ∈ S`. -/
theorem codeDist_eq_zero_iff {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) :
    codeDist S x = 0 ↔ x ∈ S := by
  constructor
  · intro h0
    rcases exists_mem_hammingDist_eq_codeDist S x with ⟨c, hc, hdist⟩
    rw [h0] at hdist
    have hxc : x = c := hammingDist_eq_zero.mp hdist
    rwa [hxc]
  · intro hx
    have hle : codeDist S x ≤ hammingDist x x := codeDist_le S hx
    rw [hammingDist_self] at hle
    omega

/-- `codeDist S x ≤ r` iff some codeword `c ∈ S` lies within Hamming distance `r` of `x`. -/
theorem codeDist_le_iff {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x : Fin n → Bool) (r : ℕ) :
    codeDist S x ≤ r ↔ ∃ c ∈ S, hammingDist x c ≤ r := by
  constructor
  · intro hle
    rcases exists_mem_hammingDist_eq_codeDist S x with ⟨c, hc, hdist⟩
    exact ⟨c, hc, hdist.le.trans hle⟩
  · rintro ⟨c, hc, hle⟩
    exact (codeDist_le S hc).trans hle

namespace CSSCode

variable {n mX mZ : ℕ}

/-- `Z`-sector local-testability soundness with parameter `sZ`:
`sZ · d(z, codeZ) / n ≤ |hz *ᵥ z| / mZ`, written in denominator-free form. -/
@[expose] def HasSoundnessZ (C : CSSCode n mX mZ) (sZ : ℝ) : Prop :=
  ∀ z : Fin n → Bool,
    sZ * (codeDist C.codeZ z : ℝ) * (mZ : ℝ) ≤ (hammingNorm (C.hz *ᵥ z) : ℝ) * (n : ℝ)

/-- `X`-sector local-testability soundness with parameter `sX`:
`sX · d(x, codeX) / n ≤ |hx *ᵥ x| / mX`, written in denominator-free form. -/
@[expose] def HasSoundnessX (C : CSSCode n mX mZ) (sX : ℝ) : Prop :=
  ∀ x : Fin n → Bool,
    sX * (codeDist C.codeX x : ℝ) * (mX : ℝ) ≤ (hammingNorm (C.hx *ᵥ x) : ℝ) * (n : ℝ)

/-! ### 2. Coset clusters (`r`-fattened stabilizer cosets) -/

/-- The `r`-fattened `X`-stabilizer coset around `c`: strings within Hamming distance `r` of
`c + stabX`. -/
@[expose] noncomputable def clusterZ (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r
  Finset.univ.filter fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r

/-- The `r`-fattened `Z`-stabilizer coset around `c`: strings within Hamming distance `r` of
`c + stabZ`. -/
@[expose] noncomputable def clusterX (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun x => ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r
  Finset.univ.filter fun x => ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r

/-- Membership characterization for `clusterZ`. -/
theorem mem_clusterZ (C : CSSCode n mX mZ) (r : ℕ) (c z : Fin n → Bool) :
    z ∈ C.clusterZ r c ↔ ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r := by
  let _ := Classical.decPred fun z => ∃ u ∈ C.stabX, hammingDist z (c + u) ≤ r
  simp only [clusterZ, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `clusterX`. -/
theorem mem_clusterX (C : CSSCode n mX mZ) (r : ℕ) (c x : Fin n → Bool) :
    x ∈ C.clusterX r c ↔ ∃ v ∈ C.stabZ, hammingDist x (c + v) ≤ r :=
  C.dual.mem_clusterZ r c x

/-- Every `r`-fattened `Z`-cluster has cardinality at most `|stabX| · |B_H(n, r)|`. -/
theorem card_clusterZ_le (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    #(C.clusterZ r c) ≤ Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r} := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ C.stabX)
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun e => hammingNorm e ≤ r
  let f : (Fin n → Bool) × (Fin n → Bool) → Fin n → Bool := fun p => c + p.1 + p.2
  have hsub : C.clusterZ r c ⊆ (S ×ˢ B).image f := by
    intro z hz
    rcases (C.mem_clusterZ r c z).mp hz with ⟨u, hu, hdist⟩
    refine Finset.mem_image.mpr ⟨(u, z + (c + u)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← hammingDist_eq_hammingNorm_add]
    · dsimp only [f]
      rw [add_comm z (c + u), BitString.add_cancel_left]
  have hScard : #S = Nat.card C.stabX := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(C.clusterZ r c)
      ≤ #((S ×ˢ B).image f) := Finset.card_le_card hsub
    _ ≤ #(S ×ˢ B) := Finset.card_image_le
    _ = #S * #B := Finset.card_product S B
    _ = Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r} := by rw [hScard]

/-- Every `r`-fattened `X`-cluster has cardinality at most `|stabZ| · |B_H(n, r)|`. -/
theorem card_clusterX_le (C : CSSCode n mX mZ) (r : ℕ) (c : Fin n → Bool) :
    #(C.clusterX r c) ≤ Nat.card C.stabZ * #{e : Fin n → Bool | hammingNorm e ≤ r} :=
  C.dual.card_clusterZ_le r c

/-- Distinct `Z`-basis cosets remain separated by at least `dZ - 2r` after `r`-fattening. -/
theorem clusterZ_separated (C : CSSCode n mX mZ) {dZ r : ℕ}
    (hD : C.HasDistanceZ dZ)
    {c₁ c₂ z₁ z₂ : Fin n → Bool}
    (hc₁ : c₁ ∈ C.codeZ) (hc₂ : c₂ ∈ C.codeZ) (hne : c₁ + c₂ ∉ C.stabX)
    (hz₁ : z₁ ∈ C.clusterZ r c₁) (hz₂ : z₂ ∈ C.clusterZ r c₂) :
    dZ - 2 * r ≤ hammingDist z₁ z₂ := by
  rcases (C.mem_clusterZ r c₁ z₁).mp hz₁ with ⟨u₁, hu₁, hd₁⟩
  rcases (C.mem_clusterZ r c₂ z₂).mp hz₂ with ⟨u₂, hu₂, hd₂⟩
  have hw_code : (c₁ + u₁) + (c₂ + u₂) ∈ C.codeZ :=
    C.codeZ.add_mem (C.codeZ.add_mem hc₁ (C.stabX_le_codeZ hu₁))
      (C.codeZ.add_mem hc₂ (C.stabX_le_codeZ hu₂))
  have hw_notStab : (c₁ + u₁) + (c₂ + u₂) ∉ C.stabX := by
    intro hmem
    have hsum : c₁ + c₂ = ((c₁ + u₁) + (c₂ + u₂)) + (u₁ + u₂) := by
      have h1 : (c₁ + u₁) + (c₂ + u₂) + (u₁ + u₂) = (c₁ + c₂) + ((u₁ + u₂) + (u₁ + u₂)) := by
        abel
      rw [h1, BitString.add_self, add_zero]
    rw [hsum] at hne
    exact hne (C.stabX.add_mem hmem (C.stabX.add_mem hu₁ hu₂))
  have hnorm : dZ ≤ hammingDist (c₁ + u₁) (c₂ + u₂) := by
    rw [hammingDist_eq_hammingNorm_add]
    exact hD _ hw_code hw_notStab
  have htri1 :
      hammingDist (c₁ + u₁) (c₂ + u₂) ≤ hammingDist (c₁ + u₁) z₁ + hammingDist z₁ (c₂ + u₂) :=
    hammingDist_triangle (c₁ + u₁) z₁ (c₂ + u₂)
  have htri2 : hammingDist z₁ (c₂ + u₂) ≤ hammingDist z₁ z₂ + hammingDist z₂ (c₂ + u₂) :=
    hammingDist_triangle z₁ z₂ (c₂ + u₂)
  rw [hammingDist_comm (c₁ + u₁) z₁] at htri1
  omega

/-- Distinct `X`-basis cosets remain separated by at least `dX - 2r` after `r`-fattening. -/
theorem clusterX_separated (C : CSSCode n mX mZ) {dX r : ℕ}
    (hD : C.HasDistanceX dX)
    {c₁ c₂ x₁ x₂ : Fin n → Bool}
    (hc₁ : c₁ ∈ C.codeX) (hc₂ : c₂ ∈ C.codeX) (hne : c₁ + c₂ ∉ C.stabZ)
    (hx₁ : x₁ ∈ C.clusterX r c₁) (hx₂ : x₂ ∈ C.clusterX r c₂) :
    dX - 2 * r ≤ hammingDist x₁ x₂ :=
  C.dual.clusterZ_separated hD hc₁ hc₂ hne hx₁ hx₂

/-- When `2r < dZ`, `r`-fattened clusters of distinct `Z`-basis cosets are disjoint. -/
theorem clusterZ_disjoint (C : CSSCode n mX mZ) {dZ r : ℕ}
    (hD : C.HasDistanceZ dZ) (hr : 2 * r < dZ)
    {c₁ c₂ : Fin n → Bool} (hc₁ : c₁ ∈ C.codeZ) (hc₂ : c₂ ∈ C.codeZ)
    (hne : c₁ + c₂ ∉ C.stabX) :
    Disjoint (C.clusterZ r c₁) (C.clusterZ r c₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hsep := C.clusterZ_separated hD hc₁ hc₂ hne hz₁ hz₂
  rw [hammingDist_self] at hsep
  omega

/-- When `2r < dX`, `r`-fattened clusters of distinct logical `X`-cosets are disjoint. -/
theorem clusterX_disjoint (C : CSSCode n mX mZ) {dX r : ℕ}
    (hD : C.HasDistanceX dX) (hr : 2 * r < dX)
    {c₁ c₂ : Fin n → Bool} (hc₁ : c₁ ∈ C.codeX) (hc₂ : c₂ ∈ C.codeX)
    (hne : c₁ + c₂ ∉ C.stabZ) :
    Disjoint (C.clusterX r c₁) (C.clusterX r c₂) :=
  C.dual.clusterZ_disjoint hD hr hc₁ hc₂ hne

private theorem exists_cosetReps_of_le {S T : Submodule Bool (Fin n → Bool)} (hST : S ≤ T) :
    ∃ reps : Fin (2 ^ (Module.finrank Bool T - Module.finrank Bool S)) → Fin n → Bool,
      (∀ i, reps i ∈ T) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ S) ∧
      (∀ c ∈ T, ∃ i, c + reps i ∈ S) := by
  classical
  obtain ⟨U, hU_le, hU_inf, hU_sup⟩ := Cslib.BitString.exists_isCompl_submodule_bool hST
  have hbot : Module.finrank Bool (⊥ : Submodule Bool (Fin n → Bool)) = 0 := by
    rw [← Cslib.BitString.finrank_submoduleZModIso (ι := Fin n) ⊥, map_bot, finrank_bot]
  have hmod := Cslib.BitString.finrank_sup_add_finrank_inf_bool U S
  rw [hU_sup, hU_inf, hbot, add_zero] at hmod
  have hdimU : Module.finrank Bool U = Module.finrank Bool T - Module.finrank Bool S := by omega
  have hcardU : Fintype.card U = 2 ^ (Module.finrank Bool T - Module.finrank Bool S) := by
    rw [← Nat.card_eq_fintype_card, Cslib.BitString.natCard_submodule_bool, hdimU]
  let e : Fin (2 ^ (Module.finrank Bool T - Module.finrank Bool S)) ≃ U :=
    (Fintype.equivFinOfCardEq hcardU).symm
  refine ⟨fun i => (e i).val, fun i => hU_le (e i).property, fun i j hij hmem => ?_,
    fun c hc => ?_⟩
  · have hinf : (e i).val + (e j).val ∈ U ⊓ S :=
      ⟨U.add_mem (e i).property (e j).property, hmem⟩
    rw [hU_inf, Submodule.mem_bot] at hinf
    have heq : (e i).val = (e j).val := by
      have hadd := congrArg (· + (e j).val) hinf
      simpa only [BitString.add_cancel_right, zero_add] using hadd
    exact hij (e.injective (Subtype.ext heq))
  · rw [← hU_sup] at hc
    rcases Submodule.mem_sup.mp hc with ⟨u, hu, s, hs, rfl⟩
    refine ⟨e.symm ⟨u, hu⟩, ?_⟩
    dsimp only
    have heval : (e (e.symm ⟨u, hu⟩)).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
    rw [heval, add_comm u s, BitString.add_cancel_right]
    exact hs

/-- There exist `2^k` logical `Z`-coset representatives in `codeZ` covering all cosets of
`stabX`. -/
theorem exists_cosetRepsZ (C : CSSCode n mX mZ) :
    ∃ reps : Fin (2 ^ C.logicalDim) → Fin n → Bool,
      (∀ i, reps i ∈ C.codeZ) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ C.stabX) ∧
      (∀ c ∈ C.codeZ, ∃ i, c + reps i ∈ C.stabX) :=
  exists_cosetReps_of_le C.stabX_le_codeZ

/-- There exist `2^k` logical `X`-coset representatives in `codeX` covering all cosets of
`stabZ`. -/
theorem exists_cosetRepsX (C : CSSCode n mX mZ) :
    ∃ reps : Fin (2 ^ C.logicalDim) → Fin n → Bool,
      (∀ i, reps i ∈ C.codeX) ∧
      (∀ i j, i ≠ j → reps i + reps j ∉ C.stabZ) ∧
      (∀ c ∈ C.codeX, ∃ i, c + reps i ∈ C.stabZ) := by
  rw [← C.logicalDim_dual]
  exact C.dual.exists_cosetRepsZ

/-- The union of `r`-fattened clusters over any complete family of logical `Z`-coset
representatives is precisely the `r`-neighborhood `{z | codeDist codeZ z ≤ r}`. -/
theorem biUnion_clusterZ_eq (C : CSSCode n mX mZ) (r : ℕ)
    (reps : Fin (2 ^ C.logicalDim) → Fin n → Bool)
    (hmem : ∀ i, reps i ∈ C.codeZ)
    (hcov : ∀ c ∈ C.codeZ, ∃ i, c + reps i ∈ C.stabX) :
    (Finset.univ.biUnion fun i => C.clusterZ r (reps i)) =
      Finset.univ.filter fun z => codeDist C.codeZ z ≤ r := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_clusterZ, Finset.mem_filter,
    codeDist_le_iff]
  constructor
  · rintro ⟨i, u, hu, hdist⟩
    exact ⟨reps i + u, C.codeZ.add_mem (hmem i) (C.stabX_le_codeZ hu), hdist⟩
  · rintro ⟨c, hc, hdist⟩
    rcases hcov c hc with ⟨i, hi⟩
    refine ⟨i, c + reps i, hi, ?_⟩
    rwa [add_comm c (reps i), BitString.add_cancel_left]

/-- The union of `r`-fattened clusters over any complete family of logical `X`-coset
representatives is precisely the `r`-neighborhood `{x | codeDist codeX x ≤ r}`. -/
theorem biUnion_clusterX_eq (C : CSSCode n mX mZ) (r : ℕ)
    (reps : Fin (2 ^ C.logicalDim) → Fin n → Bool)
    (hmem : ∀ i, reps i ∈ C.codeX)
    (hcov : ∀ c ∈ C.codeX, ∃ i, c + reps i ∈ C.stabZ) :
    (Finset.univ.biUnion fun i => C.clusterX r (reps i)) =
      Finset.univ.filter fun x => codeDist C.codeX x ≤ r := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_clusterX, Finset.mem_filter,
    codeDist_le_iff]
  constructor
  · rintro ⟨i, v, hv, hdist⟩
    exact ⟨reps i + v, C.codeX.add_mem (hmem i) (C.stabZ_le_codeX hv), hdist⟩
  · rintro ⟨c, hc, hdist⟩
    rcases hcov c hc with ⟨i, hi⟩
    refine ⟨i, c + reps i, hi, ?_⟩
    rwa [add_comm c (reps i), BitString.add_cancel_left]

end CSSCode

/-! ### 3. `Z`/`X` diagonal distributions -/

/-- Computational (`Z`-basis) diagonal measurement probability `p_Z(z) = Re(ρ_{z,z})`. -/
@[expose] noncomputable def diagProbZ {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (z : Fin n → Bool) : ℝ :=
  (ρ z z).re

/-- Hadamard (`X`-basis) diagonal measurement probability `p_X(x) = Re((H^{⊗n} ρ H^{⊗n})_{x,x})`.
-/
@[expose] noncomputable def diagProbX {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Bool) : ℝ :=
  ((hadamardN n * ρ * hadamardN n) x x).re

/-- The Hadamard-rotated state `H^{⊗n} ρ H^{⊗n}` of a density matrix is a density matrix. -/
theorem isDensityMatrix_hadamardN_conj {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (hadamardN n * ρ * hadamardN n) := by
  have h := hρ.conj_unitary (hadamardN_mem_unitaryGroup n)
  rwa [(hadamardN_isHermitian n).eq] at h

/-- Computational-basis probabilities of a density matrix are nonnegative. -/
theorem diagProbZ_nonneg {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (z : Fin n → Bool) : 0 ≤ diagProbZ ρ z :=
  (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1

/-- Computational-basis probabilities of a density matrix sum to `1`. -/
theorem sum_diagProbZ_eq_one {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ z : Fin n → Bool, diagProbZ ρ z = 1 := by
  simp only [diagProbZ]
  rw [← Complex.re_sum]
  change ρ.trace.re = 1
  rw [hρ.trace_eq_one, Complex.one_re]

/-- Hadamard-basis probabilities of a density matrix are nonnegative. -/
theorem diagProbX_nonneg {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (x : Fin n → Bool) : 0 ≤ diagProbX ρ x :=
  diagProbZ_nonneg (isDensityMatrix_hadamardN_conj hρ) x

/-- Hadamard-basis probabilities of a density matrix sum to `1`. -/
theorem sum_diagProbX_eq_one {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ x : Fin n → Bool, diagProbX ρ x = 1 :=
  sum_diagProbZ_eq_one (isDensityMatrix_hadamardN_conj hρ)

/-! ### 4. CSS check Hamiltonian, energy-syndrome identity, and Markov clustering -/

/-- The check defect of a `Z`-type Pauli string `Z^b` on a density matrix `ρ` equals the expected
parity violation `∑ z, p_Z(z) · (b · z)`. -/
theorem checkDefect_pauliZPow {n : ℕ} (b : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    checkDefect (pauliZPow b) ρ =
      ∑ z : Fin n → Bool, diagProbZ ρ z * ((b ⬝ᵥ z).toNat : ℝ) := by
  rw [checkDefect_eq hρ]
  have htr : (pauliZPow b * ρ).trace.re =
      ∑ z : Fin n → Bool, signVal (b ⬝ᵥ z) * diagProbZ ρ z := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [pauliZPow_apply, ite_eq_left rfl, Complex.re_ofReal_mul, diagProbZ]
    · intro w _ hw
      rw [pauliZPow_apply, ite_eq_right (Ne.symm hw), zero_mul]
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [htr, ← sum_diagProbZ_eq_one hρ, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases h : b ⬝ᵥ z
  · simp only [signVal_false, one_mul, sub_self, zero_div, Bool.toNat_false, Nat.cast_zero,
      mul_zero]
  · simp only [signVal_true, neg_mul, one_mul, sub_neg_eq_add, Bool.toNat_true, Nat.cast_one,
      mul_one]
    ring

/-- Conjugating an `X`-type Pauli string `pauliXPow a` by the `n`-qubit Hadamard transform
yields the `Z`-type Pauli string `pauliZPow a`. -/
theorem hadamardN_conj_pauliXPow {n : ℕ} (a : Fin n → Bool) :
    hadamardN n * pauliXPow a * hadamardN n = pauliZPow a := by
  have hcomm : pauliXPow a * hadamardN n = hadamardN n * pauliZPow a := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (x + a) (fun w _ hw => by
      simp [pauliXPow_apply, hw]) (by simp), pauliXPow_apply, ite_eq_left rfl, one_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single y (fun w _ hw => by
      simp [pauliZPow_apply, hw]) (by simp), pauliZPow_apply, ite_eq_left rfl]
    rw [hadamardN_apply, hadamardN_apply, add_dotProduct]
    change _ * ((signVal ((x ⬝ᵥ y) ^^ (a ⬝ᵥ y)) : ℝ) : ℂ) = _
    rw [signVal_xor, Complex.ofReal_mul]
    ring
  calc hadamardN n * pauliXPow a * hadamardN n
      = hadamardN n * (pauliXPow a * hadamardN n) := Matrix.mul_assoc _ _ _
    _ = hadamardN n * (hadamardN n * pauliZPow a) := by rw [hcomm]
    _ = (hadamardN n * hadamardN n) * pauliZPow a := (Matrix.mul_assoc _ _ _).symm
    _ = pauliZPow a := by rw [hadamardN_mul_self, Matrix.one_mul]

/-- The check defect of an `X`-type Pauli string `X^a` on a density matrix `ρ` equals the expected
parity violation in the Hadamard basis `∑ x, p_X(x) · (a · x)`. -/
theorem checkDefect_pauliXPow {n : ℕ} (a : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    checkDefect (pauliXPow a) ρ =
      ∑ x : Fin n → Bool, diagProbX ρ x * ((a ⬝ᵥ x).toNat : ℝ) := by
  have htr : (pauliXPow a * ρ).trace =
      (pauliZPow a * (hadamardN n * ρ * hadamardN n)).trace := by
    calc (pauliXPow a * ρ).trace
        = ((hadamardN n * hadamardN n) * pauliXPow a *
            ((hadamardN n * hadamardN n) * ρ)).trace := by
          rw [hadamardN_mul_self, Matrix.one_mul, Matrix.one_mul]
      _ = (hadamardN n * ((hadamardN n * pauliXPow a * hadamardN n) *
            (hadamardN n * ρ))).trace := by
          congr 1; noncomm_ring
      _ = (((hadamardN n * pauliXPow a * hadamardN n) * (hadamardN n * ρ)) *
            hadamardN n).trace :=
          Matrix.trace_mul_comm _ _
      _ = (pauliZPow a * (hadamardN n * ρ * hadamardN n)).trace := by
          rw [hadamardN_conj_pauliXPow]; congr 1; noncomm_ring
  have hdef : checkDefect (pauliXPow a) ρ =
      checkDefect (pauliZPow a) (hadamardN n * ρ * hadamardN n) := by
    rw [checkDefect_eq hρ, checkDefect_eq (isDensityMatrix_hadamardN_conj hρ), htr]
  rw [hdef, checkDefect_pauliZPow a (isDensityMatrix_hadamardN_conj hρ)]
  rfl

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The CSS stabilizer check Hamiltonian on `n` qubits with `mX + mZ` checks: first the `mX`
`X`-checks `pauliXPow (C.hx i)`, followed by the `mZ` `Z`-checks `pauliZPow (C.hz j)`. -/
@[expose] noncomputable def toCheckHamiltonian (C : CSSCode n mX mZ) :
    CheckHamiltonian n (mX + mZ) where
  checks j :=
    if h : j.val < mX then
      pauliXPow (C.hx ⟨j.val, h⟩)
    else
      pauliZPow (C.hz ⟨j.val - mX, by have := j.isLt; omega⟩)
  isHermitian j := by
    split_ifs
    · exact pauliXPow_isHermitian _
    · exact pauliZPow_isHermitian _
  sq_eq_one j := by
    split_ifs
    · exact pauliXPow_mul_self _
    · exact pauliZPow_mul_self _

/-- Evaluation of `toCheckHamiltonian` on an `X`-check index `Fin.castAdd mZ i`. -/
theorem toCheckHamiltonian_checks_X (C : CSSCode n mX mZ) (i : Fin mX) :
    C.toCheckHamiltonian.checks (Fin.castAdd mZ i) = pauliXPow (C.hx i) := by
  have hlt : (Fin.castAdd mZ i).val < mX := i.isLt
  change (if h : (Fin.castAdd mZ i).val < mX then
      pauliXPow (C.hx ⟨(Fin.castAdd mZ i).val, h⟩)
    else
      pauliZPow (C.hz ⟨(Fin.castAdd mZ i).val - mX, by have := (Fin.castAdd mZ i).isLt; omega⟩)) =
    pauliXPow (C.hx i)
  rw [dite_eq_left hlt]
  congr 2

/-- Evaluation of `toCheckHamiltonian` on a `Z`-check index `Fin.natAdd mX j`. -/
theorem toCheckHamiltonian_checks_Z (C : CSSCode n mX mZ) (j : Fin mZ) :
    C.toCheckHamiltonian.checks (Fin.natAdd mX j) = pauliZPow (C.hz j) := by
  have hnot : ¬ ((Fin.natAdd mX j).val < mX) := by simp only [Fin.val_natAdd]; omega
  change (if h : (Fin.natAdd mX j).val < mX then
      pauliXPow (C.hx ⟨(Fin.natAdd mX j).val, h⟩)
    else
      pauliZPow (C.hz ⟨(Fin.natAdd mX j).val - mX, by have := (Fin.natAdd mX j).isLt; omega⟩)) =
    pauliZPow (C.hz j)
  rw [dite_eq_right hnot]
  congr 2
  exact Fin.ext (by simp only [Fin.val_natAdd]; omega)

/-- All checks of a CSS check Hamiltonian pairwise commute. -/
theorem toCheckHamiltonian_commuting (C : CSSCode n mX mZ) :
    C.toCheckHamiltonian.IsCommuting := by
  intro a b
  have hXZ (i : Fin mX) (j : Fin mZ) :
      pauliZPow (C.hz j) * pauliXPow (C.hx i) = pauliXPow (C.hx i) * pauliZPow (C.hz j) := by
    rw [pauliZPow_mul_pauliXPow, C.orth i j, signVal_false, Complex.ofReal_one, one_smul]
  change (if ha : a.val < mX then pauliXPow (C.hx ⟨a.val, ha⟩)
      else pauliZPow (C.hz ⟨a.val - mX, by have := a.isLt; omega⟩)) *
    (if hb : b.val < mX then pauliXPow (C.hx ⟨b.val, hb⟩)
      else pauliZPow (C.hz ⟨b.val - mX, by have := b.isLt; omega⟩)) =
    (if hb : b.val < mX then pauliXPow (C.hx ⟨b.val, hb⟩)
      else pauliZPow (C.hz ⟨b.val - mX, by have := b.isLt; omega⟩)) *
    (if ha : a.val < mX then pauliXPow (C.hx ⟨a.val, ha⟩)
      else pauliZPow (C.hz ⟨a.val - mX, by have := a.isLt; omega⟩))
  split_ifs with ha hb hb
  · exact pauliXPow_comm _ _
  · exact (hXZ _ _).symm
  · exact hXZ _ _
  · rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Every CSS check Hamiltonian is frustration-free, witnessed by the normalized uniform
superposition over `stabX`. -/
theorem toCheckHamiltonian_frustrationFree (C : CSSCode n mX mZ) :
    C.toCheckHamiltonian.IsFrustrationFree := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ C.stabX)
  let φ : Qubits n := ∑ u ∈ S, ket u
  have h0S : (0 : Fin n → Bool) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.stabX.zero_mem⟩
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h0_eval : (φ.ofLp (0 : Fin n → Bool)).re = 0 := by
      rw [h0]
      rfl
    have hre_ge : (1 : ℝ) ≤ (φ.ofLp (0 : Fin n → Bool)).re := by
      dsimp only [φ]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Complex.re_sum]
      have hnn (u : Fin n → Bool) : 0 ≤ ((ket u).ofLp (0 : Fin n → Bool)).re := by
        rw [ket_apply]
        split_ifs <;> norm_num
      simpa only [ket_apply, ↓reduceIte, Complex.one_re] using
        Finset.single_le_sum (fun u _ => hnn u) h0S
    linarith
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let ψ : Qubits n := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hX_fix (i : Fin mX) : pauliXPow (C.hx i) *ᵥ φ.ofLp = φ.ofLp := by
    have hrow : C.hx i ∈ C.stabX := C.hx_row_mem_stabX i
    dsimp only [φ]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum,
      Finset.sum_congr rfl fun u _ => pauliXPow_mulVec_ket (C.hx i) u]
    refine Finset.sum_bij (fun u _ => u + C.hx i)
      (fun u hu => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, C.stabX.add_mem (Finset.mem_filter.mp hu).2 hrow⟩)
      (fun u₁ _ u₂ _ h => by simpa only [BitString.add_cancel_right] using congrArg (· + C.hx i) h)
      (fun v hv => ⟨v + C.hx i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, C.stabX.add_mem (Finset.mem_filter.mp hv).2 hrow⟩,
        BitString.add_cancel_right v (C.hx i)⟩)
      (fun _ _ => rfl)
  have hZ_fix (j : Fin mZ) : pauliZPow (C.hz j) *ᵥ φ.ofLp = φ.ofLp := by
    dsimp only [φ]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hdot : C.hz j ⬝ᵥ u = false :=
      Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp
        (C.stabX_le_codeZ (Finset.mem_filter.mp hu).2) j
    rw [pauliZPow_mulVec_ket, hdot, signVal_false, Complex.ofReal_one, one_smul]
  refine ⟨ψ, hψ_norm, fun k => ?_⟩
  by_cases hk : k.val < mX
  · have hk_eq : k = Fin.castAdd mZ ⟨k.val, hk⟩ := Fin.ext rfl
    rw [hk_eq, C.toCheckHamiltonian_checks_X]
    dsimp only [ψ]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hX_fix ⟨k.val, hk⟩]
  · have hlt : k.val - mX < mZ := by
      have := k.isLt
      omega
    have hk_eq : k = Fin.natAdd mX ⟨k.val - mX, hlt⟩ := Fin.ext (by
      simp only [Fin.val_natAdd]
      omega)
    rw [hk_eq, C.toCheckHamiltonian_checks_Z]
    dsimp only [ψ]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hZ_fix ⟨k.val - mX, hlt⟩]

private lemma sum_dotProduct_toNat_eq_hammingNorm {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (v : Fin n → Bool) :
    (∑ i : Fin m, ((H i ⬝ᵥ v).toNat : ℝ)) = (hammingNorm (H *ᵥ v) : ℝ) := by
  rw [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
  push_cast
  rfl

private theorem sum_expected_parity_eq_expected_hammingNorm {m : ℕ}
    (H : Matrix (Fin m) (Fin n) Bool) (p : (Fin n → Bool) → ℝ) :
    (∑ i : Fin m, ∑ x : Fin n → Bool, p x * ((H i ⬝ᵥ x).toNat : ℝ)) =
      ∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ) := by
  sum_ring [← sum_dotProduct_toNat_eq_hammingNorm]

/-- **Exact CSS energy-syndrome identity**: the unnormalized energy `(mX + mZ) · Tr(H ρ)` of any
density matrix `ρ` equals the sum of the expected `X`-syndrome weight in the Hadamard basis and
the expected `Z`-syndrome weight in the computational basis. -/
theorem energy_eq_expected_syndrome (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ =
      (∑ x : Fin n → Bool, diagProbX ρ x * (hammingNorm (C.hx *ᵥ x) : ℝ)) +
      (∑ z : Fin n → Bool, diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ)) := by
  by_cases hm : mX + mZ = 0
  · have hmX : mX = 0 := by omega
    have hmZ : mZ = 0 := by omega
    subst hmX hmZ
    simp only [add_zero, Nat.cast_zero, zero_mul]
    have h0 {H : Matrix (Fin 0) (Fin n) Bool} (v : Fin n → Bool) : hammingNorm (H *ᵥ v) = 0 := by
      rw [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
      exact Finset.sum_empty
    simp only [h0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
  · have hm_ne : ((mX + mZ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [CheckHamiltonian.energy_eq_avg_checkDefect, mul_div_cancel₀ _ hm_ne, Fin.sum_univ_add]
    simp_rw [C.toCheckHamiltonian_checks_X, C.toCheckHamiltonian_checks_Z,
      checkDefect_pauliXPow _ hρ, checkDefect_pauliZPow _ hρ]
    rw [sum_expected_parity_eq_expected_hammingNorm C.hx (diagProbX ρ),
      sum_expected_parity_eq_expected_hammingNorm C.hz (diagProbZ ρ)]

/-- Passing to the dual CSS code and rotating the state by `H^{⊗n}` preserves the check
Hamiltonian energy. -/
theorem energy_dual_hadamardN_conj (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    C.dual.toCheckHamiltonian.energy (hadamardN n * ρ * hadamardN n) =
      C.toCheckHamiltonian.energy ρ := by
  by_cases hm : mX + mZ = 0
  · have hmX : mX = 0 := by omega
    have hmZ : mZ = 0 := by omega
    subst hmX hmZ
    simp [CheckHamiltonian.energy, CheckHamiltonian.operator]
  · have hm_ne : ((mZ + mX : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hXconj : diagProbX (hadamardN n * ρ * hadamardN n) = diagProbZ ρ := by
      ext z
      have hH : hadamardN n * (hadamardN n * ρ * hadamardN n) * hadamardN n = ρ := by
        calc hadamardN n * (hadamardN n * ρ * hadamardN n) * hadamardN n
            = (hadamardN n * hadamardN n) * ρ * (hadamardN n * hadamardN n) := by noncomm_ring
          _ = ρ := by rw [hadamardN_mul_self, Matrix.one_mul, Matrix.mul_one]
      simp only [diagProbX, diagProbZ, hH]
    have hmul : ((mZ + mX : ℕ) : ℝ) *
        C.dual.toCheckHamiltonian.energy (hadamardN n * ρ * hadamardN n) =
        ((mZ + mX : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
      rw [C.dual.energy_eq_expected_syndrome (isDensityMatrix_hadamardN_conj hρ),
        Nat.add_comm mZ mX, C.energy_eq_expected_syndrome hρ, hXconj, add_comm]
      rfl
    exact mul_left_cancel₀ hm_ne hmul

private theorem markov_codeDist_gt_le_aux {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) {s : ℝ} {r : ℕ}
    (hS : ∀ x, s * (codeDist (Cslib.Code.parityCheckCode H) x : ℝ) * (m : ℝ) ≤
      (hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ))
    (hs : 0 < s) (hr : 0 < r) (hm : 0 < m) :
    ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x), p x ≤
      (n : ℝ) * (∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ)) /
        (s * (r : ℝ) * (m : ℝ)) := by
  have hden : 0 < s * (r : ℝ) * (m : ℝ) := by positivity
  rw [le_div_iff₀ hden, Finset.sum_mul]
  have hstep1 :
      ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x),
          p x * (s * (r : ℝ) * (m : ℝ)) ≤
        ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x),
          p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hr_le : (r : ℝ) ≤ (codeDist (Cslib.Code.parityCheckCode H) x : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hx).2.le
    have hcoeff : s * (r : ℝ) * (m : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hs.le)
        (Nat.cast_nonneg m)).trans (hS x)
    exact mul_le_mul_of_nonneg_left hcoeff (hp x)
  have hstep2 :
      ∑ x ∈ Finset.univ.filter (fun x => r < codeDist (Cslib.Code.parityCheckCode H) x),
          p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) ≤
        ∑ x : Fin n → Bool, p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) :=
    Finset.sum_le_univ_sum_of_nonneg fun x => by
      have hpx := hp x
      positivity
  have hfactor :
      ∑ x : Fin n → Bool, p x * ((hammingNorm (H *ᵥ x) : ℝ) * (n : ℝ)) =
        (n : ℝ) * ∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ) := by
    sum_ring
  exact hstep1.trans (hstep2.trans hfactor.le)

private theorem markov_notMem_code_le_aux {m : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ Cslib.Code.parityCheckCode H), p x ≤
      ∑ x : Fin n → Bool, p x * (hammingNorm (H *ᵥ x) : ℝ) := by
  have hstep1 :
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ Cslib.Code.parityCheckCode H), p x ≤
        ∑ x ∈ Finset.univ.filter (fun x => x ∉ Cslib.Code.parityCheckCode H),
          p x * (hammingNorm (H *ᵥ x) : ℝ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hsyn_ne : H *ᵥ x ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp hx).2 (Cslib.Code.mem_parityCheckCode.mpr h0)
    have h1 : (1 : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ) := by
      exact_mod_cast hammingNorm_pos_iff.mpr hsyn_ne
    calc p x = p x * 1 := (mul_one _).symm
      _ ≤ p x * (hammingNorm (H *ᵥ x) : ℝ) := mul_le_mul_of_nonneg_left h1 (hp x)
  exact hstep1.trans (Finset.sum_le_univ_sum_of_nonneg fun x =>
    mul_nonneg (hp x) (Nat.cast_nonneg _))

/-- **Markov clustering bound (`Z`-basis)**: under `Z`-soundness `sZ > 0`, the computational-basis
weight outside the `r`-neighborhood of `codeZ` is bounded by
`n · (mX + mZ) · Tr(H ρ) / (sZ · r · mZ)`. -/
theorem markov_codeDistZ_gt_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sZ : ℝ} {r : ℕ} (hS : C.HasSoundnessZ sZ) (hsZ : 0 < sZ) (hr : 0 < r) (hmZ : 0 < mZ) :
    ∑ z ∈ Finset.univ.filter (fun z => r < codeDist C.codeZ z), diagProbZ ρ z ≤
      (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sZ * (r : ℝ) * (mZ : ℝ)) := by
  have hden : 0 < sZ * (r : ℝ) * (mZ : ℝ) := by positivity
  have haux := markov_codeDist_gt_le_aux C.hz (diagProbZ ρ) (diagProbZ_nonneg hρ) hS hsZ hr hmZ
  have hXnn : 0 ≤ ∑ x : Fin n → Bool, diagProbX ρ x * (hammingNorm (C.hx *ᵥ x) : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _)
  have hnum :
      (n : ℝ) * (∑ z : Fin n → Bool, diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ)) ≤
        (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
    rw [mul_assoc, C.energy_eq_expected_syndrome hρ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hXnn) (Nat.cast_nonneg n)
  exact haux.trans (div_le_div_of_nonneg_right hnum hden.le)

/-- **Markov clustering bound (`X`-basis)**: under `X`-soundness `sX > 0`, the Hadamard-basis
weight outside the `r`-neighborhood of `codeX` is bounded by
`n · (mX + mZ) · Tr(H ρ) / (sX · r · mX)`. -/
theorem markov_codeDistX_gt_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sX : ℝ} {r : ℕ} (hS : C.HasSoundnessX sX) (hsX : 0 < sX) (hr : 0 < r) (hmX : 0 < mX) :
    ∑ x ∈ Finset.univ.filter (fun x => r < codeDist C.codeX x), diagProbX ρ x ≤
      (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sX * (r : ℝ) * (mX : ℝ)) := by
  have h := C.dual.markov_codeDistZ_gt_le (isDensityMatrix_hadamardN_conj hρ) hS hsX hr hmX
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- **Zero-distance Markov bound (`Z`-basis)**: the computational-basis probability outside `codeZ`
is at most the unnormalized energy `(mX + mZ) · Tr(H ρ)`. -/
theorem markov_notMem_codeZ_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ z ∈ Finset.univ.filter (fun z => z ∉ C.codeZ), diagProbZ ρ z ≤
      ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
  have hXnn : 0 ≤ ∑ x : Fin n → Bool, diagProbX ρ x * (hammingNorm (C.hx *ᵥ x) : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _)
  rw [C.energy_eq_expected_syndrome hρ]
  exact (markov_notMem_code_le_aux C.hz (diagProbZ ρ) (diagProbZ_nonneg hρ)).trans
    (le_add_of_nonneg_left hXnn)

/-- **Zero-distance Markov bound (`X`-basis)**: the Hadamard-basis probability outside `codeX`
is at most the unnormalized energy `(mX + mZ) · Tr(H ρ)`. -/
theorem markov_notMem_codeX_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ C.codeX), diagProbX ρ x ≤
      ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ := by
  have h := C.dual.markov_notMem_codeZ_le (isDensityMatrix_hadamardN_conj hρ)
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- Complementary form of `markov_codeDistZ_gt_le`: lower bound on the computational-basis mass
inside the `r`-neighborhood `{z | codeDist codeZ z ≤ r}`. -/
theorem one_sub_le_sum_diagProbZ_codeDistZ_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sZ : ℝ} {r : ℕ} (hS : C.HasSoundnessZ sZ) (hsZ : 0 < sZ) (hr : 0 < r) (hmZ : 0 < mZ) :
    1 - (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sZ * (r : ℝ) * (mZ : ℝ)) ≤
      ∑ z ∈ Finset.univ.filter (fun z => codeDist C.codeZ z ≤ r), diagProbZ ρ z := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun z => codeDist C.codeZ z ≤ r) (diagProbZ ρ)
  rw [sum_diagProbZ_eq_one hρ] at hsplit
  have hnot : (Finset.univ.filter fun z => ¬ codeDist C.codeZ z ≤ r) =
      Finset.univ.filter fun z => r < codeDist C.codeZ z := by
    refine Finset.filter_congr fun z _ => Nat.not_le
  rw [hnot] at hsplit
  have hmk := C.markov_codeDistZ_gt_le hρ hS hsZ hr hmZ
  linarith

/-- Complementary form of `markov_codeDistX_gt_le`: lower bound on the Hadamard-basis mass
inside the `r`-neighborhood `{x | codeDist codeX x ≤ r}`. -/
theorem one_sub_le_sum_diagProbX_codeDistX_le (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {sX : ℝ} {r : ℕ} (hS : C.HasSoundnessX sX) (hsX : 0 < sX) (hr : 0 < r) (hmX : 0 < mX) :
    1 - (n : ℝ) * ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ /
        (sX * (r : ℝ) * (mX : ℝ)) ≤
      ∑ x ∈ Finset.univ.filter (fun x => codeDist C.codeX x ≤ r), diagProbX ρ x := by
  have h := C.dual.one_sub_le_sum_diagProbZ_codeDistZ_le
    (isDensityMatrix_hadamardN_conj hρ) hS hsX hr hmX
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

end CSSCode

end Cslib.Quantum
