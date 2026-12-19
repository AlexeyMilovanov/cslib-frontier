/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
-- The scheduled proof uses the private parameter formulas, packed seeds, fibre hybrids,
-- step inverter and quantitative error estimates of the base construction.
import all CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Conditional entropy-preserving generators under a seed schedule

The generator reads a core prefix of length `coreSeedLen` and copies the remaining seed.
Its length and computation lemmas allow an arbitrary schedule (polynomial-time for the latter).
Security uses `σ(k) = coreSeedLen imgLen d γ_core k · (k + 1)^D`. For positive `D` the core
occupies at most a `1 / (k + 1)^D` fraction of the seed once the first block fits.

This is a step towards [Liu and Pass, Theorems 5.5–5.6, §5.3, pp. 15–17][LiuPass2020].
It gives polynomial time for each choice of parameters, without the common running-time
polynomial of Theorem 5.5 or the rate-one time bound of Theorem 5.6 (#798).

## Main definitions

* `Cslib.Crypto.LiuPass.CoreArgs`, `Cslib.Crypto.LiuPass.eCoreArgs`,
  `Cslib.Crypto.LiuPass.coreOut`: the encoded input bundle and core extractor-hash block used by
  the scheduled generator.
* `Cslib.Crypto.LiuPass.rawGenS`, `Cslib.Crypto.fullGenS`: the scheduled generator before
  and after output-length adjustment.

## Main results

* `Cslib.Crypto.length_fullGenS`, `Cslib.Crypto.computableInPolyTime_fullGenS`: exact output
  length and polynomial-time computability.
* `Cslib.Crypto.LiuPass.length_coreOut`, `Cslib.Crypto.LiuPass.fullGenS_eq_rawGenS`: core length
  and the raw-generator agreement used by the witness construction.
* `Cslib.Crypto.LiuPass.computableInPolyTime_coreOut`: polynomial-time computability of the core
  block.
* `Cslib.Crypto.LiuPass.computableInPolyTime_coreSeedLen_args`: polynomial-time computability of
  the core seed length on its unary parameters.
* `Cslib.Crypto.LiuPass.eventually_stretchedSchedule_bounds`: polynomial and logarithmic
  bounds at the selected block.
* `Cslib.Crypto.OneWay.condEPPRG_fullGenS`, `Cslib.Crypto.OneWay.exists_condEPPRG`:
  conditional pseudorandomness and entropy preservation for polynomial stretching and its
  unstretched case.

## References

* [Y. Liu, R. Pass, *On One-way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (§5.1–5.3).
-/

public section

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop] computableInPolyTime_regWidth computableInPolyTime_h2Rows
  computableInPolyTime_mActual computableInPolyTime_coreSeedLen

namespace LiuPass

/-! ### Core parameters and the core extractor-hash block -/

/-- The core extractor-hash block: the core seed `zc` is sliced into a regularity index `r`, an
input `x` of length `k` and two hash matrices `h1`, `h2`; the output is
`h1 ++ h1(g x) ++ h2 ++ h2(x)`, the two hashes having output lengths `l1Val d k r` and
`l2Val d k r + mActual d γ k ℓ`. -/
def coreOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ k ℓ : ℕ)
    (zc : List Bool) : List Bool :=
  let w := regWidth k
  let r := Cslib.BitString.boundedBinaryValue k (zc.take w)
  let l1 := l1Val d k r
  let l2 := l2Val d k r
  let x := (zc.drop w).take k
  let h1 := (zc.drop (w + k)).take (k * imgLen k)
  let h2 := (zc.drop (w + k + k * imgLen k)).take (h2Rows d γ_core k * k)
  h1 ++ Cslib.BitString.LinearHash.wordHash l1 h1 (g x) ++
    h2 ++ Cslib.BitString.LinearHash.wordHash (l2 + mActual d γ k ℓ) h2 x

/-- On a core seed of sufficient length, the core block has length
`coreSeedLen imgLen d γ_core k + γ ℓ`. -/
theorem length_coreOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ k ℓ : ℕ)
    (zc : List Bool) (hk : 2 * (d * Nat.log 2 k) ≤ k)
    (hzc : coreSeedLen imgLen d γ_core k ≤ zc.length) :
    (coreOut g imgLen d γ_core γ k ℓ zc).length = coreSeedLen imgLen d γ_core k + γ * ℓ := by
  have := l1Val_add_l2Val d k
    (Cslib.BitString.boundedBinaryValue k (zc.take (regWidth k)))
  simp only [coreOut, coreSeedLen, regWidth, mActual, List.length_append,
    List.length_drop, List.length_take, Cslib.BitString.LinearHash.length_wordHash] at hzc this ⊢
  unfold h2Rows at *
  omega

/-! ### Polynomial-time computability of the core block -/

/-- Input bundle for evaluating the core extractor-hash block `coreOut` with unary numeric
parameters `(d, γCore, γ, k, ℓ)` and bitstring core seed `zc`. -/
structure CoreArgs where
  /-- The hash-gap parameter `d`. -/
  d : ℕ
  /-- The stretch parameter (`γ_core` of `coreOut`) bounding the second hash matrix. -/
  γCore : ℕ
  /-- The stretch parameter `γ`. -/
  γ : ℕ
  /-- The block index `k`. -/
  k : ℕ
  /-- The log-length `ℓ` of the full seed. -/
  ℓ : ℕ
  /-- The core seed. -/
  zc : List Bool

/-- Framed unary `d`, `γCore`, `γ`, `k`, `ℓ`, followed by the raw core seed. -/
enc_structure eCoreArgs : CoreArgs where
  d : encUnary,
  γCore : encUnary,
  γ : encUnary,
  k : encUnary,
  ℓ : encUnary,
  zc : encBits

@[local fun_prop]
private theorem computableInPolyTime_coreIndex :
    ComputableInPolyTime (fun a : CoreArgs =>
      boundedBinaryValue a.k (a.zc.take (regWidth a.k))) eCoreArgs encUnary :=
  ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by fun_prop) (by fun_prop)

/-- The core seed length is polynomial-time computable from its three unary parameters. -/
theorem computableInPolyTime_coreSeedLen_args {imgLen : ℕ → ℕ}
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ComputableInPolyTime
      (fun (d, γ_core, k) => coreSeedLen imgLen d γ_core k)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  change ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ => coreSeedLen imgLen p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encUnary)) encUnary
  fun_prop

/-- The core extractor-hash block is computable in polynomial time when `g` and `imgLen` are. -/
theorem computableInPolyTime_coreOut {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ComputableInPolyTime
      (fun a : CoreArgs => coreOut g imgLen a.d a.γCore a.γ a.k a.ℓ a.zc)
      eCoreArgs encBits := by
  polytime [coreOut, l1Val, l2Val]

/-! ### The generator under an arbitrary schedule -/

/-- The scheduled generator before padding or truncation: the untouched seed suffix followed by the
core block on its scheduled prefix. -/
@[expose]
def rawGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let n := z.length
  let k := GeneratorReindex.parameter σ n
  let L := coreSeedLen imgLen d γ_core k
  z.drop L ++ coreOut g imgLen d γ_core γ k (Nat.log 2 n) (z.take L)

end LiuPass

open LiuPass

/-- The generator under schedule `σ`: `rawGenS` padded with zeros or truncated to the exact length
`n + γ ⌊log₂ n⌋`. -/
def fullGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let targetLen := z.length + γ * Nat.log 2 z.length
  (rawGenS σ g imgLen d γ_core γ z ++ List.replicate targetLen false).take targetLen

/-- `fullGenS` stretches a seed of length `n` to length `n + γ ⌊log₂ n⌋`. -/
theorem length_fullGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (z : List Bool) :
    (fullGenS σ g imgLen d γ_core γ z).length = z.length + γ * Nat.log 2 z.length := by
  simp [fullGenS]

/-- If the scheduled core fits and its hash gap is feasible, `fullGenS` agrees with `rawGenS`. -/
theorem LiuPass.fullGenS_eq_rawGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (z : List Bool)
    (hL : coreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ z.length)) ≤
      GeneratorReindex.parameter σ z.length) :
    fullGenS σ g imgLen d γ_core γ z = rawGenS σ g imgLen d γ_core γ z := by
  refine List.take_left' ?_
  have := length_coreOut g imgLen d γ_core γ (GeneratorReindex.parameter σ z.length)
    (Nat.log 2 z.length) (z.take (coreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter σ z.length))) hk (by simp; omega)
  simp only [rawGenS, List.length_append, List.length_drop] at this ⊢
  omega

/-- `fullGenS σ g imgLen d γ_core γ` is computable in polynomial time when `σ`, `g` and `imgLen`
are. -/
theorem computableInPolyTime_fullGenS {σ : ℕ → ℕ} {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hσ_poly : ComputableInPolyTime σ encUnary encUnary)
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) (d γ_core γ : ℕ) :
    ComputableInPolyTime (fullGenS σ g imgLen d γ_core γ) encBits encBits := by
  have hk : ComputableInPolyTime
      (fun z : List Bool => GeneratorReindex.parameter σ z.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter hσ_poly .length_bits
  have hargs : ComputableInPolyTime
      (fun z : List Bool =>
        let k := GeneratorReindex.parameter σ z.length
        CoreArgs.mk d γ_core γ k (Nat.log 2 z.length) (z.take (coreSeedLen imgLen d γ_core k)))
      encBits eCoreArgs := by fun_prop
  have hcore := (computableInPolyTime_coreOut hg himgLen).comp hargs
  dsimp only [Function.comp_def] at hcore
  polytime [fullGenS, rawGenS]

namespace LiuPass

/-! ### Schedule bounds and the packed-seed identity -/

/-- For a schedule dominating the core seed length, with `k` the block index of `n`, `σ 0 ≤ n`
and `σ (k + 1) ≤ k ^ E`: the core seed fits (`L(k) ≤ n`), `n < σ (k + 1)`, `n ≤ k ^ E`, `k < n`
and `1 ≤ n`. -/
private theorem schedule_parameter_bounds {σ : ℕ → ℕ} {imgLen : ℕ → ℕ} {d γ_core E n k : ℕ}
    (hL_le_σ : ∀ j, coreSeedLen imgLen d γ_core j ≤ σ j)
    (hk : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hσ_pow : σ (k + 1) ≤ k ^ E) :
    coreSeedLen imgLen d γ_core k ≤ n ∧
      n < σ (k + 1) ∧
      n ≤ k ^ E ∧
      k < n ∧
      1 ≤ n := by
  subst k
  have hfits : coreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n :=
    (hL_le_σ _).trans (GeneratorReindex.parameter_fits hn0)
  have hlt_next : n < σ (GeneratorReindex.parameter σ n + 1) :=
    GeneratorReindex.lt_length_succ_parameter
      (fun j => (coreSeedLen_ge_succ imgLen d γ_core j).trans (hL_le_σ j)) n
  have hk_lt_n : GeneratorReindex.parameter σ n < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      ((coreSeedLen_ge_succ imgLen d γ_core _).trans hfits)
  exact ⟨hfits, hlt_next, hlt_next.le.trans hσ_pow, hk_lt_n, by omega⟩

/-- On a packed seed `(x, h1, h2, pad)` with regularity index `r`, the generator outputs
`pad ++ h1 ++ h1(g x) ++ h2 ++ h2(x)` with the hash output lengths of the base construction. -/
private theorem fullGenS_packSeedWords (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ n r : ℕ)
    (hr : r ≤ GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ n)) ≤
      GeneratorReindex.parameter σ n)
    (t : SeedTuple imgLen d γ_core (GeneratorReindex.parameter σ n) n) :
    let k := GeneratorReindex.parameter σ n
    fullGenS σ g imgLen d γ_core γ (packSeedWords r t) =
      let (x, h₁, h₂, pad) := t
      List.ofFn pad ++ List.ofFn h₁ ++
        LinearHash.wordHash (l1Val d k r) (List.ofFn h₁) (g (List.ofFn x)) ++ List.ofFn h₂ ++
        LinearHash.wordHash (l2Val d k r + mActual d γ k (Nat.log 2 n))
          (List.ofFn h₂) (List.ofFn x) := by
  intro k
  obtain ⟨x, h₁, h₂, pad⟩ := t
  have hu := length_binaryWord (lt_two_pow_regWidth hr)
  let corePrefix := binaryWord (regWidth k) r ++ (List.ofFn x ++ (List.ofFn h₁ ++ List.ofFn h₂))
  have hprefix : corePrefix.length = coreSeedLen imgLen d γ_core k := by
    simp only [corePrefix, List.length_append, List.length_ofFn, hu, coreSeedLen, k]
    omega
  have hlen := length_packSeedWords hr hfits (x, h₁, h₂, pad)
  rw [fullGenS_eq_rawGenS _ _ _ _ _ _ _ (by rwa [hlen]) (by rwa [hlen])]
  simp only [rawGenS, hlen]
  have hpack : packSeedWords r (x, h₁, h₂, pad) = corePrefix ++ List.ofFn pad := by
    simp only [packSeedWords, corePrefix, List.append_assoc, k]
  rw [hpack, List.drop_left' hprefix, List.take_left' hprefix]
  simp only [coreOut, corePrefix, ← List.drop_drop, List.drop_left' hu, List.take_left' hu,
    boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right hr,
    List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn,
    List.take_of_length_le (List.length_ofFn (f := h₂)).le, List.append_assoc, k]

/-! ### Conditioning events and conditional entropy -/

/-- At the selected block, condition on the chosen regularity index and its bucket, leaving the
hash matrices and padding uniform. Use all seeds when the block does not fit. -/
private noncomputable def condSeedSet (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core : ℕ) (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    Finset (BitString n) :=
  let k := GeneratorReindex.parameter σ n
  if hfits : coreSeedLen imgLen d γ_core k ≤ n then
    (regularityBucket (finiteFn g imgLen k) (r k) ×ˢ
      (Finset.univ : Finset (RestTuple imgLen d γ_core k n))).map
        (packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits)
  else Finset.univ

/-- The conditioning events are nonempty when the buckets are. -/
private theorem condSeedSet_nonempty (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core : ℕ) (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty) (n : ℕ) :
    (condSeedSet σ g imgLen d γ_core r n).Nonempty := by
  unfold condSeedSet
  dsimp only
  split_ifs
  · exact Finset.map_nonempty.mpr ((hS _).product Finset.univ_nonempty)
  · exact Finset.univ_nonempty

/-- A uniform sample of the conditioning event is a packed seed of a uniform bucket element `x`
and independent uniform `h1`, `h2` and pad. -/
private theorem uniformOfFinset_condSeedSet_map_ofFn (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core : ℕ) (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty)
    {n k : ℕ} (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) :
    (PMF.uniformOfFinset (condSeedSet σ g imgLen d γ_core r n)
      (condSeedSet_nonempty σ g imgLen d γ_core r hS n)).map List.ofFn =
      (PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) (r k)) (hS k)).bind fun x =>
        (PMF.uniformOfFintype (Cslib.BitString (k * imgLen k))).bind fun h1 =>
          (PMF.uniformOfFintype (Cslib.BitString (h2Rows d γ_core k * k))).bind fun h2 =>
            (PMF.uniformOfFintype (Cslib.BitString (n - coreSeedLen imgLen d γ_core k))).map
              fun pad => packSeedWords (r k).val (x, h1, h2, pad) := by
  classical
  subst hk
  let k0 := GeneratorReindex.parameter σ n
  let S := regularityBucket (finiteFn g imgLen k0) (r k0)
  have hpmf : PMF.uniformOfFinset (condSeedSet σ g imgLen d γ_core r n)
      (condSeedSet_nonempty σ g imgLen d γ_core r hS n) =
      (PMF.uniformOfFinset (S ×ˢ (Finset.univ : Finset (RestTuple imgLen d γ_core k0 n)))
        ((hS k0).product Finset.univ_nonempty)).map
          (packSeedEmb (Nat.le_of_lt_succ (r k0).isLt) hfits) := by
    rw [PMF.map_uniformOfFinset_of_injOn _ _
      (Function.Injective.injOn (packSeedEmb _ _).injective)]
    congr 1
    unfold condSeedSet
    rw [← Finset.map_eq_image]
    exact dite_eq_left hfits
  rw [hpmf, PMF.map_comp, uniformOfFinset_product_univ (hs := hS k0)]
  simp only [pmf_norm, RestTuple, ← PMF.uniformOfFintype_prod, ofFn_packSeedEmb]
  rfl

/-- If the leftover-hash distribution of the core is `1 / m²`-close to uniform, where
`m = lhlPrefixLen d k n`, then the conditional output of `fullGenS` has entropy at least
`m - 2`. -/
private theorem entropy_fullGenS_ge_of_dist_le (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hg_len : ∀ x : Cslib.BitString k, (g (List.ofFn x)).length = imgLen k)
    (hpos : 1 ≤ lhlPrefixLen d k n)
    (hdist : dist
      (coreLHLDist (finiteFn g imgLen k) (r k) (hS k)
        (l1Val_le d k (r k).val) (l2Val_le_h2Rows d γ_core k (r k).val))
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)) ≤ 1 / (lhlPrefixLen d k n : ℝ) ^ 2) :
    ((lhlPrefixLen d k n : ℝ) - 2) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSet σ g imgLen d γ_core r n)
        (condSeedSet_nonempty σ g imgLen d γ_core r hS n)).map fun x =>
          Cslib.BitString.ofList (n + γ * Nat.log 2 n)
            (fullGenS σ g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  let f := finiteFn g imgLen k
  let m_lhl := lhlPrefixLen d k n
  let padLen := n - coreSeedLen imgLen d γ_core k
  let m1 := l1Val d k (r k).val
  let m2 := l2Val d k (r k).val
  let c2 := h2Rows d γ_core k
  have hlen := lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
  let pack (c : (BitString (k * imgLen k) × BitString m1) ×
      (BitString (c2 * k) × BitString m2)) :=
    (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
      List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++ List.ofFn c.2.1 ++ List.ofFn c.2.2
  -- Append the independent padding to both laws and read the leftover-hash prefix.
  have hp := (PMF.dist_bind_le _ _ (fun c => (pack c).map (BitString.ofList m_lhl))).trans hdist
  unfold pack at hp
  rw [← PMF.map_bind, ← PMF.map_bind, unifCoreDist_bind_pad_append, hlen,
    BitString.uniformList_ofList] at hp
  refine le_trans ?_ (PMF.entropy_map_le _ (fun y => BitString.ofList m_lhl (List.ofFn y)))
  apply entropy_ge_of_dist_uniform_le hpos
  refine le_trans (le_of_eq ?_) hp
  congr 1
  have hreal := uniformOfFinset_condSeedSet_map_ofFn σ g imgLen d γ_core r hS rfl hfits
  have hmap := PMF.map_comp List.ofFn (PMF.uniformOfFinset _
    (condSeedSet_nonempty σ g imgLen d γ_core r hS n))
    (fun z => BitString.ofList (n + γ * Nat.log 2 n) (fullGenS σ g imgLen d γ_core γ z))
  simp only [Function.comp_def] at hmap
  rw [← hmap, hreal]
  unfold coreLHLDist
  pmf_swap with x h1 h2 pad
  rw [ofFn_ofList (by rw [length_fullGenS, length_packSeedWords
    (Nat.le_of_lt_succ (r k).isLt) hfits]), ← BitString.ofList_take,
    fullGenS_packSeedWords σ g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad)]
  dsimp only
  set u := List.ofFn pad ++ List.ofFn h1 ++
    LinearHash.wordHash m1 (List.ofFn h1) (g (List.ofFn x)) ++ List.ofFn h2
  have hu : m_lhl = u.length + m2 := by
    simp only [u, List.length_append, List.length_ofFn, LinearHash.length_wordHash]
    exact hlen.symm
  rw [hu, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, wordHash_take (Nat.le_add_right m2 _),
    wordHash_ofFn_prefix (l2Val_le_h2Rows d γ_core k (r k).val)]
  dsimp only [u]
  rw [show g (List.ofFn x) = List.ofFn (f x) from (ofFn_ofList (hg_len x)).symm,
    wordHash_ofFn_prefix (l1Val_le d k (r k).val)]

/-- Conditional entropy preservation: with `d = 2 (E (2δ + 4) + 4)`, dense regularity buckets and
the schedule bounds at the block index `k ≥ 8` of `n`, the output of `fullGenS` on a uniform
element of the conditioning event has Shannon entropy at least `n - (2 d + 4) ⌊log₂ n⌋`. -/
private theorem entropy_fullGenS_ge {σ : ℕ → ℕ} {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core : ℕ) (hd : d = 2 * (E * (2 * δ + 4) + 4))
    (hL_le_σ : ∀ j, coreSeedLen imgLen d γ_core j ≤ σ j)
    (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty)
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) (r k)).card)
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hk8 : 8 ≤ k) (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hσ_pow : σ (k + 1) ≤ k ^ E) :
    (n : ℝ) - ((2 * d + 4 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSet σ g imgLen d γ_core r n)
        (condSeedSet_nonempty σ g imgLen d γ_core r hS n)).map fun x =>
          Cslib.BitString.ofList (n + γ * Nat.log 2 n)
            (fullGenS σ g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk_eq
  set k := GeneratorReindex.parameter σ n
  obtain ⟨hfits, -, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    schedule_parameter_bounds (k := k) hL_le_σ rfl hn0 hσ_pow
  have hlog_n1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two (by rw [pow_one]; omega)
  have hsub_le_n : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 < n := by
    have hh2 : 0 < h2Rows d γ_core k * k := by
      unfold h2Rows
      exact Nat.mul_pos (by omega) (by omega)
    unfold coreSeedLen regWidth at hfits
    omega
  have hlhl_pos : 1 ≤ lhlPrefixLen d k n := Nat.sub_pos_of_lt hsub_le_n
  have hlhl_le_n : lhlPrefixLen d k n ≤ n := Nat.sub_le _ _
  refine le_trans ?_ (entropy_fullGenS_ge_of_dist_le σ g imgLen d γ_core γ r hS rfl hfits
    hk_2d (fun x => by simp only [himgLen, List.length_ofFn]) hlhl_pos ?hdist)
  case hdist =>
    refine (dist_coreLHLDist_unifCoreDist_le_of_gap _ _ _ (hdense k) hgap).trans ?_
    refine (hd ▸ sqrt_lhl_err_le (δ := δ) hk8 hn_pos hn_le_pow).trans
      (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast ((Nat.pow_le_pow_left hlhl_le_n 2).trans
      (Nat.pow_le_pow_right hn_pos (Nat.le_add_left 2 δ))).trans (by omega :
        n ^ (δ + 2) ≤ 4 * n ^ (δ + 2))
  unfold lhlPrefixLen
  rw [Nat.cast_sub hsub_le_n.le]
  have hlog := Nat.log_mono_right (b := 2) hk_lt_n.le
  cast_linarith [Nat.mul_le_mul_left d hlog]

/-! ### The inverter and the hybrid telescopes -/

/-- The uniform inverter for `g` under schedule `σ`: at block index `k`, sample dyadic indices
for the regularity index, seed-length offset and hybrid step using bounds `k + 1`, `σ (k + 1)`
and the corresponding hybrid length, then run the step inverter with these guesses. -/
private noncomputable def condInverter (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg : ℕ) : Inverter := fun k image => do
  let r_val ← Cslib.ProbComp.sampleDyadicIndex (k + 1)
  let n_offset ← Cslib.ProbComp.sampleDyadicIndex (σ (k + 1))
  let j ← Cslib.ProbComp.sampleDyadicIndex
    (mActual d γ k (Nat.log 2 (coreSeedLen imgLen d γ_core k + n_offset)))
  stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset j image

/-- Fibre telescope: twice the `m`-step hybrid difference on the fibre of `x₀` is at most the
Goldreich–Levin and fibre errors plus `2^{m+1}` times the dyadic guessing loss times the success
probability of `condInverter` on `g x₀`. -/
private theorem fiberHybrid_total_le (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ)
    {k : ℕ} (f : Cslib.BitString k → Cslib.BitString (imgLen k))
    (hf : ∀ x : Cslib.BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : Cslib.BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg r_val n_offset : ℕ)
    (hr_le : r_val ≤ k + 1)
    (hn_off_le : n_offset ≤ σ (k + 1))
    (hm_le : l2Val d k r_val +
      mActual d γ k (Nat.log 2 (coreSeedLen imgLen d γ_core k + n_offset)) ≤
      h2Rows d γ_core k) :
    let n := coreSeedLen imgLen d γ_core k + n_offset
    let m := mActual d γ k (Nat.log 2 n)
    let coinLen := condCoinBudget c_eval d_eval γ n
    2 * ((fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen m
          hm_le true).toReal -
        (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen 0
          (by omega) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        (if l2Val d k r_val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r_val) /
            Nat.card {x : Cslib.BitString k // f x = f x₀}))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize (σ (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) *
        (((Cslib.ProbComp.eval (condInverter σ g imgLen evaluate d γ_core γ c_eval d_eval deg
          k (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n m coinLen
  let F (j : ℕ) : ℝ :=
    if hj : l2Val d k r_val + j ≤ h2Rows d γ_core k then
      (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen j hj true).toReal
    else 0
  let C : ℝ := fiberErr deg k (l2Val d k r_val)
    (Nat.card {x : BitString k // f x = f x₀})
  let stepInv (j : ℕ) : ℝ :=
    (((Cslib.ProbComp.eval (stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
      k r_val n_offset j (List.ofFn (f x₀)))).map
        (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  have hsum_step : 2 * (F m - F 0) ≤
      (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j := by
    have hm_sum : (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j =
        ∑ j ∈ Finset.range m, (C + (2 : ℝ) ^ (m + 1) * stepInv j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [← Finset.sum_range_sub, Finset.mul_sum, hm_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_lt' : j < mActual d γ k (Nat.log 2 (coreSeedLen imgLen d γ_core k + n_offset)) := hj_lt
    have hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k := by omega
    rw [show F (j + 1) = _ from dite_eq_left (Nat.succ_le_of_lt hidx_lt),
      show F j = _ from dite_eq_left hidx_lt.le]
    have h1 := fiberHybrid_step_le g imgLen f hf x₀ evaluate pol d γ_core γ c_eval d_eval deg
      r_val n_offset j hj_lt' hidx_lt
    have hmul : (2 : ℝ) ^ (j + 2) * stepInv j ≤ (2 : ℝ) ^ (m + 1) * stepInv j :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by dsimp [m] at hj_lt; omega)) ENNReal.toReal_nonneg
    refine (h1.trans (add_le_add le_rfl hmul))
  let E (w : List Bool) := decide (g w = List.ofFn (f x₀))
  let runOff r_v n_off := do
    let j ← Cslib.ProbComp.sampleDyadicIndex
      (mActual d γ k (Nat.log 2 (coreSeedLen imgLen d γ_core k + n_off)))
    stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_v n_off j
      (List.ofFn (f x₀))
  have hdyadic := (sum_range_le_mul_sampleDyadicIndex m
    (stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset ·
      (List.ofFn (f x₀))) E).trans <|
    mul_le_mul_of_nonneg_left
      ((single_le_mul_sampleDyadicIndex (σ (k + 1)) n_offset hn_off_le
        (runOff r_val) E).trans <|
        mul_le_mul_of_nonneg_left (single_le_mul_sampleDyadicIndex (k + 1) r_val hr_le
          (fun r_v => do
            let n_off ← Cslib.ProbComp.sampleDyadicIndex (σ (k + 1))
            runOff r_v n_off) E) (by positivity))
      (by positivity)
  rw [show F m = _ from dite_eq_left hm_le,
    show F 0 = _ from dite_eq_left (by omega)] at hsum_step
  have hmul_inv := mul_le_mul_of_nonneg_left hdyadic (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
  dsimp only [C, stepInv, condInverter, E, runOff, fiberErr] at hsum_step hmul_inv ⊢
  linarith

/-! ### Distinguishing advantage -/

private theorem bind_fiberHybridAcceptDist_top_eq
    (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ)
    (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    {n k coinLen : ℕ} (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hf : ∀ x : Cslib.BitString k,
      g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (hm_le : l2Val d k (r k).val + mActual d γ k (Nat.log 2 n) ≤ h2Rows d γ_core k) :
    let f (x : Cslib.BitString k) : Cslib.BitString (imgLen k) :=
      finiteFn g imgLen k x
    ((PMF.uniformOfFinset (regularityBucket f (r k)) (hS k)).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val
        (n - coreSeedLen imgLen d γ_core k) (mActual d γ k (Nat.log 2 n)) coinLen
        (mActual d γ k (Nat.log 2 n)) hm_le) =
    ((PMF.uniformOfFinset (condSeedSet σ g imgLen d γ_core r n)
      (condSeedSet_nonempty σ g imgLen d γ_core r hS n)).map List.ofFn).bind fun seed =>
        (Cslib.BitString.uniformList coinLen).map fun coins =>
          evaluate (n, fullGenS σ g imgLen d γ_core γ seed) coins ^^ pol := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  intro f
  rw [bind_fiberHybridAcceptDist_eq,
    uniformOfFinset_condSeedSet_map_ofFn σ g imgLen d γ_core r hS rfl hfits]
  rw [Nat.sub_self, Cslib.BitString.uniformList_zero]
  simp only [pmf_norm, Cslib.BitString.uniformList]
  congr 1
  funext x
  pmf_swap with h1 h2 pad coins
  rw [List.append_nil,
    fullGenS_packSeedWords σ g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad)]
  dsimp only
  rw [hf x, wordHash_ofFn_prefix hm_le h2 x]
  rfl

private theorem bucketHybrid_le
    {σ : ℕ → ℕ} {g : List Bool → List Bool} {imgLen : ℕ → ℕ} {k n : ℕ}
    (hf : ∀ x : Cslib.BitString k,
      g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg : ℕ) (r : Fin (k + 1))
    (hS : (regularityBucket (finiteFn g imgLen k) r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) r).card)
    (hgap : r.val + d * Nat.log 2 k ≤ k)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) (hlt_next : n < σ (k + 1))
    (hm_le : l2Val d k r.val + mActual d γ k (Nat.log 2 n) ≤ h2Rows d γ_core k) :
    (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k (Nat.log 2 n))
          (condCoinBudget c_eval d_eval γ n) (mActual d γ k (Nat.log 2 n)) hm_le) true).toReal -
      (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k (Nat.log 2 n))
          (condCoinBudget c_eval d_eval γ n) 0 (l2Val_le_h2Rows d γ_core k r.val)) true).toReal ≤
      (mActual d γ k (Nat.log 2 n) : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (mActual d γ k (Nat.log 2 n) : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (mActual d γ k (Nat.log 2 n) + 1) *
        (dyadicSize (mActual d γ k (Nat.log 2 n)) : ℝ) * (dyadicSize (σ (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverter σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
  classical
  let f := finiteFn g imgLen k
  let n_offset := n - coreSeedLen imgLen d γ_core k
  have hn_eq : coreSeedLen imgLen d γ_core k + n_offset = n := Nat.add_sub_of_le hfits
  have hn_off_le : n_offset ≤ σ (k + 1) := (Nat.sub_le _ _).trans hlt_next.le
  let m := mActual d γ k (Nat.log 2 n)
  let coinLen := condCoinBudget c_eval d_eval γ n
  let side := PMF.uniformOfFinset (regularityBucket f r) hS
  let invX (x₀ : BitString k) : ℝ :=
    (((Cslib.ProbComp.eval
      (condInverter σ g imgLen evaluate d γ_core γ c_eval d_eval deg k
        (List.ofFn (f x₀)))).map
      (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ)
  let hybrid (j : ℕ) (hj : l2Val d k r.val + j ≤ h2Rows d γ_core k) (x : BitString k) :=
    fiberHybridAcceptDist f x evaluate pol n d γ_core r.val n_offset m coinLen j hj
  have htwice := two_mul_bind_sub_toReal_le side (hybrid m hm_le)
    (hybrid 0 (l2Val_le_h2Rows d γ_core k r.val))
    ((m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)))) W invX (by
      intro x hx
      have hmem := (PMF.mem_support_uniformOfFinset_iff hS x).mp hx
      have htot := fiberHybrid_total_le σ g imgLen f hf x evaluate pol
        d γ_core γ c_eval d_eval deg r.val n_offset r.isLt.le hn_off_le (by rwa [hn_eq])
      simp only [hn_eq] at htot
      have hcard := (card_fiber_of_mem_regularityBucket f r hmem).1
      have herr := sqrt_l2Val_fiber_le (c := 2)
        (D := Nat.card {y : BitString k // f y = f x}) (by norm_num) hgap (by exact_mod_cast hcard)
      exact htot.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (add_le_add_right herr _) (Nat.cast_nonneg _)) _))
  have havg := sum_uniformOfFinset_le_mul_uniformOfFintype
    (regularityBucket f r) hS hdense invX (fun _ => ENNReal.toReal_nonneg)
  rw [← inversionGame_succProbability_eq g f hf
    (condInverter σ g imgLen evaluate d γ_core γ c_eval d_eval deg)] at havg
  have h := htwice.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ W)) _)
  dsimp only [hybrid, W, side, f, m, coinLen] at h
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  linarith only [h]

/-- Pointwise advantage bound: the advantage of a distinguisher with evaluator `evaluate` between
`fullGenS` on the conditioning event and the uniform distribution is at most the leftover-hash
error, the Goldreich–Levin error, the hash error and the inversion term of `condInverter`. -/
private theorem advantage_fullGenS_le_of_hybrid (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ c_eval d_eval deg : ℕ)
    (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encProd encUnary encBits a).length + 1) ^ d_eval ≤ length →
      Cslib.ProbComp.eval (adversary a.1 a.2) =
        (Cslib.BitString.uniformList length).map (evaluate a))
    {n k : ℕ} (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) (hlt_next : n < σ (k + 1))
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k) (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hm_le : l2Val d k (r k).val + mActual d γ k (Nat.log 2 n) ≤ h2Rows d γ_core k)
    (hf : ∀ x : Cslib.BitString k, g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) (r k)).card) :
    (Game.advantage
      (condEPPRGRealGame (fullGenS σ g imgLen d γ_core γ)
        (condSeedSet σ g imgLen d γ_core r) (condSeedSet_nonempty σ g imgLen d γ_core r hS)
        adversary n)
      (condEPPRGIdealGame γ adversary n) : ℝ) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (mActual d γ k (Nat.log 2 n) : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (mActual d γ k (Nat.log 2 n) : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (mActual d γ k (Nat.log 2 n) + 1) *
        (dyadicSize (mActual d γ k (Nat.log 2 n)) : ℝ) *
        (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverter σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  let f := finiteFn g imgLen k
  let n_offset := n - coreSeedLen imgLen d γ_core k
  let coinLen := condCoinBudget c_eval d_eval γ n
  let P₁ := condEPPRGRealGame (fullGenS σ g imgLen d γ_core γ)
    (condSeedSet σ g imgLen d γ_core r) (condSeedSet_nonempty σ g imgLen d γ_core r hS)
    adversary n
  let P₂ := condEPPRGIdealGame γ adversary n
  have heval {y : List Bool} (hy : y.length = n + γ * Nat.log 2 n) :
      ProbComp.eval (adversary n y) = (BitString.uniformList coinLen).map (evaluate (n, y)) :=
    hlaw _ coinLen (length_encProd_le_condCoinBudget c_eval d_eval γ n hy)
  rw [Game.advantage_eq_nnDist, coe_nnDist]
  refine dist_bool_le_of_xor_sub_le P₁ P₂ _ fun pol => ?_
  have hP₁ : P₁.map (· ^^ pol) =
      (PMF.uniformOfFinset (regularityBucket f (r k)) (hS k)).bind fun x₀ =>
        fiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val n_offset
          (mActual d γ k (Nat.log 2 n)) coinLen (mActual d γ k (Nat.log 2 n)) hm_le := by
    rw [bind_fiberHybridAcceptDist_top_eq
      σ g imgLen d γ_core γ r hS evaluate pol rfl hfits hk_2d hf hm_le]
    have hreal (x : BitString n) := heval
      ((length_fullGenS σ g imgLen d γ_core γ (List.ofFn x)).trans (by rw [List.length_ofFn]))
    simp only [P₁, condEPPRGRealGame, distinguishingGame_eq_bind, pmf_norm, hreal]
  have hL := congrArg (· + mActual d γ k (Nat.log 2 n))
    (lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d)
  rw [lhlPrefixLen_add_mActual (by
    unfold coreSeedLen regWidth at hfits
    omega)] at hL
  have hP₂ : P₂.map (· ^^ pol) =
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)).bind
          (evalCore evaluate pol n n_offset (mActual d γ k (Nat.log 2 n)) coinLen) := by
    rw [unifCoreDist_bind_evalCore_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
    have hideal (x : BitString (n + γ * Nat.log 2 n)) := heval (List.length_ofFn (f := x))
    simp only [P₂, condEPPRGIdealGame, distinguishingGame_eq_bind, pmf_norm,
      BitString.uniformList, hideal]
  have hlen0 := l2Val_le_h2Rows d γ_core k (r k).val
  have hdist := (dist_bind_le _ _ (evalCore evaluate pol n n_offset
    (mActual d γ k (Nat.log 2 n)) coinLen)).trans
      (dist_coreLHLDist_unifCoreDist_le_of_gap (γ_core := γ_core) f (r k) (hS k) hdense hgap)
  rw [← bind_fiberHybridAcceptDist_zero_eq (hlen0 := hlen0), ← hP₂, dist_bool] at hdist
  have hbucket := bucketHybrid_le
    (σ := σ) (g := g) (imgLen := imgLen) (k := k) (n := n) hf evaluate pol
    d γ_core γ c_eval d_eval deg (r k) (hS k) hdense hgap hfits hlt_next hm_le
  rw [hP₁]
  linarith only [(le_abs_self _).trans hdist, hbucket]

/-- Asymptotic advantage bound: with `d = 2 (E (2δ + 4) + 4)`, `γ_core = 2 γ E`, the schedule
bounds at the block index `k` of `n`, and the inversion probability of `condInverter` at most
`(k + 1)^{-D_inv}`, the distinguishing advantage against `fullGenS` on the conditioning event is at
most `1 / n^δ`. -/
private theorem advantage_fullGenS_le {σ : ℕ → ℕ} {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core c_eval d_eval : ℕ)
    (hd : d = 2 * (E * (2 * δ + 4) + 4)) (hγ_core : γ_core = γ * (2 * E))
    (hL_le_σ : ∀ j, coreSeedLen imgLen d γ_core j ≤ σ j)
    (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (regularityBucket (finiteFn g imgLen k) (r k)).Nonempty)
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) (r k)).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encProd encUnary encBits a).length + 1) ^ d_eval ≤ length →
      Cslib.ProbComp.eval (adversary a.1 a.2) =
        (Cslib.BitString.uniformList length).map (evaluate a))
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hk_min : 2 * d + γ_core + γ + 8 ≤ k)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k) (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hσ_pow : σ (k + 1) ≤ k ^ E)
    (hinv_le : (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
      (inversionGame g (condInverter σ g imgLen evaluate d γ_core γ c_eval d_eval
        (E * (δ + 2) + 2)) k)) : ℝ) ≤
      1 / ((k + 1 : ℝ) ^ ((2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ))) :
    (Game.advantage
      (condEPPRGRealGame (fullGenS σ g imgLen d γ_core γ)
        (condSeedSet σ g imgLen d γ_core r) (condSeedSet_nonempty σ g imgLen d γ_core r hS)
        adversary n)
      (condEPPRGIdealGame γ adversary n) : ℝ) ≤ 1 / (n : ℝ) ^ δ := by
  subst hk_eq
  set k := GeneratorReindex.parameter σ n
  obtain ⟨hfits, hlt_next, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    schedule_parameter_bounds (k := k) hL_le_σ rfl hn0 hσ_pow
  change k < n at hk_lt_n
  have hlog_le := log_le_two_mul_log_of_le_pow (by omega : 2 ≤ k) hn_le_pow
  have hm_le_mMax : mActual d γ k (Nat.log 2 n) ≤ mMax d γ_core k := mActual_le_mMax (by
    rw [hγ_core, Nat.mul_assoc]
    exact Nat.mul_le_mul_left γ hlog_le)
  have hm_le := Nat.add_le_add (l2Val_le d k (r k).val) hm_le_mMax
  have hm_le_n2 : mActual d γ k (Nat.log 2 n) ≤ n ^ 2 := by
    have hγ_log := Nat.mul_le_mul_left γ (Nat.log_le_self 2 n)
    unfold mActual
    unfold coreSeedLen regWidth at hfits
    rw [sq]
    exact le_trans (by omega : _ ≤ γ * n + n) (by rw [← Nat.succ_mul]; gcongr; omega)
  have hdist := advantage_fullGenS_le_of_hybrid σ g imgLen d γ_core γ c_eval d_eval
    (E * (δ + 2) + 2) r hS evaluate adversary hlaw rfl hfits hlt_next hk_2d hgap hm_le
    (fun x => (finiteFn_ofFn himgLen x).symm) (hdense k)
  have hlhl_err : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
    rw [hd]
    exact sqrt_lhl_err_le (δ := δ) (by omega) hn_pos hn_le_pow
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm1 : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := hlhl_err.trans <| one_div_le_one_div_of_le (by positivity) <|
    mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hn_pos (Nat.le_add_right δ 2)) (by norm_num)
  have hterm2 := gl_err_le (δ := δ) (by omega) hn_pos hn_le_pow hm_le_n2
  have hterm3 : (mActual d γ k (Nat.log 2 n) : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (k + 1 : ℝ)) (by positivity))).trans hlhl_err
    have hm_r : (mActual d γ k (Nat.log 2 n) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le_n2
    refine (mul_le_mul hm_r hs (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add (n : ℝ) δ 2]
    field_simp
  have hterm4 := inv_term_le (by omega) hn_pos hn_le_pow hσ_pow hm_le_mMax hinv_le
  dsimp only [k] at hdist hterm1 hterm2 hterm3 hterm4
  linarith only [hdist, hterm1, hterm2, hterm3, hterm4,
    show 4 * (1 / (4 * (n : ℝ) ^ δ)) = 1 / (n : ℝ) ^ δ by ring]

/-! ### The generator theorem -/

/-- At the selected block `k`, the next scheduled length is eventually polynomial in `k`,
and the log seed length is at most `k`. -/
theorem eventually_stretchedSchedule_bounds {imgLen : ℕ → ℕ} {c_i d_i : ℕ}
    (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i) (d γ_core D : ℕ) :
    let σ := fun k => coreSeedLen imgLen d γ_core k * (k + 1) ^ D
    ∀ᶠ n : ℕ in atTop,
      let k := GeneratorReindex.parameter σ n
      σ (k + 1) ≤ k ^ (d_i + D + 5) ∧ Nat.log 2 n ≤ k := by
  intro σ
  let E := d_i + D + 5
  have hσ_pow : ∀ᶠ k : ℕ in atTop, σ (k + 1) ≤ k ^ E := by
    filter_upwards [eventually_coreSeedLen_succ_le_pow himg_le d γ_core,
      eventually_ge_atTop (2 ^ D + 2)] with k hcore hk2
    have hk : 2 ≤ k := (Nat.le_add_left _ _).trans hk2
    have hstretch : (k + 2) ^ D ≤ k ^ (D + 1) := calc
      (k + 2) ^ D ≤ (2 * k) ^ D := Nat.pow_le_pow_left (by omega) D
      _ = 2 ^ D * k ^ D := by rw [mul_pow]
      _ ≤ k * k ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ (D + 1) := (pow_succ' k D).symm
    calc σ (k + 1) = coreSeedLen imgLen d γ_core (k + 1) * (k + 2) ^ D := rfl
      _ ≤ k ^ (d_i + 4) * k ^ (D + 1) := Nat.mul_le_mul hcore hstretch
      _ = k ^ ((d_i + 4) + (D + 1)) := by rw [← pow_add]
      _ = k ^ E := by congr 1; dsimp [E]; omega
  have hσ_ge (k : ℕ) : k + 1 ≤ σ k :=
    (coreSeedLen_ge_succ imgLen d γ_core k).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos k) D))
  have ht := GeneratorReindex.parameter_tendsto σ
  filter_upwards [ht.eventually hσ_pow, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (Nat.eventually_mul_log_le (2 * E) Nat.one_lt_two)] with n hn hk hlog
  have hnext := GeneratorReindex.lt_length_succ_parameter hσ_ge n
  exact ⟨hn, (log_le_two_mul_log_of_le_pow hk (hnext.le.trans hn)).trans hlog⟩

end LiuPass

attribute [local fun_prop] isPPTOn_stepAuxInverter

/-- **Scheduled conditional entropy-preserving generator.** If `g` is a one-way function with
output length `imgLen |x|`, where `imgLen` is bounded by `c_i (k + 1)^{d_i}`, then for
all `δ γ D`, with `E = d_i + D + 5`, `γ_core = 2 γ E`, `d = 2 (E (2δ + 4) + 4)` and the schedule
`σ(k) = coreSeedLen imgLen d γ_core k · (k + 1)^D`, the generator `fullGenS σ g imgLen d γ_core γ`
is a `(1 / n^δ, γ)`-conditional entropy-preserving generator with entropy loss `2 d + 4`. -/
theorem OneWay.condEPPRG_fullGenS {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : OneWay g) (himgLen : ∀ x, (g x).length = imgLen x.length)
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i) (δ γ D : ℕ) :
    let E := d_i + D + 5
    let γ_core := γ * (2 * E)
    let d := 2 * (E * (2 * δ + 4) + 4)
    CondEPPRG (fullGenS (fun k => coreSeedLen imgLen d γ_core k * (k + 1) ^ D)
      g imgLen d γ_core γ) (fun n => 1 / (n : ℝ) ^ δ) γ (2 * d + 4) := by
  intro E γ_core d
  -- `imgLen k` is the length of `g` on `k` zeros, so it is polynomial-time with `g`.
  have himgLen_poly : ComputableInPolyTime imgLen encUnary encUnary := by
    have hg_poly := hg.polyTime
    rw [show imgLen = fun k => (g (List.replicate k false)).length from
      funext fun k => by rw [himgLen, List.length_replicate]]
    fun_prop
  let σ := fun k => coreSeedLen imgLen d γ_core k * (k + 1) ^ D
  have hL_le_σ : ∀ k, coreSeedLen imgLen d γ_core k ≤ σ k := by
    intro k
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos k) D)
  have hσ_poly : ComputableInPolyTime σ encUnary encUnary := by
    polytime [σ]
  have hbucket (k : ℕ) := exists_regularity_bucket (finiteFn g imgLen k)
  let r (k : ℕ) : Fin (k + 1) := (hbucket k).choose
  let S (k : ℕ) : Finset (Cslib.BitString k) := regularityBucket (finiteFn g imgLen k) (r k)
  have hS (k : ℕ) : (S k).Nonempty := (hbucket k).choose_spec.1
  have hdense (k : ℕ) : 2 ^ k ≤ (k + 1) * (S k).card := (hbucket k).choose_spec.2.1
  have hparam_tendsto := GeneratorReindex.parameter_tendsto σ
  have hev_k_base : ∀ᶠ k : ℕ in atTop,
      (2 * d + γ_core + γ + 8 ≤ k) ∧
      (2 * (d * Nat.log 2 k) ≤ k) ∧
      ((r k).val + d * Nat.log 2 k ≤ k) := by
    filter_upwards [eventually_ge_atTop (2 * d + γ_core + γ + 8),
      Nat.eventually_mul_log_le (2 * d) Nat.one_lt_two,
      eventually_regularity_gap hg himgLen r hdense d] with k hk1 hk2 hk3
    exact ⟨hk1, by rwa [← Nat.mul_assoc], hk3⟩
  have hσ := eventually_stretchedSchedule_bounds himg_le d γ_core D
  refine ⟨computableInPolyTime_fullGenS hσ_poly hg.polyTime himgLen_poly d γ_core γ,
    length_fullGenS σ g imgLen d γ_core γ,
    condSeedSet σ g imgLen d γ_core r,
    condSeedSet_nonempty σ g imgLen d γ_core r hS, ?_, ?_⟩
  · intro adversary hadv
    obtain ⟨c_eval, d_eval, evaluate, hevaluate, -, hlaw⟩ :=
      hadv.exists_total_seeded_evaluator
    let deg := E * (δ + 2) + 2
    let D_inv := (2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ
    have hinv_ppt : Cslib.Probability.IsPPT encBits
        (condInverter σ g imgLen evaluate d γ_core γ c_eval d_eval deg) := by
      have := hg.polyTime
      realize_ppt [condInverter]
    have hinv_neg :=
      (hg.inversion_negligible _ hinv_ppt).eventually_le_inv_polynomial
        (p := fun k => (k + 1) ^ D_inv) (by fun_prop) (fun k => by positivity)
    filter_upwards [eventually_ge_atTop (σ 0), hσ,
      hparam_tendsto.eventually (hev_k_base.and hinv_neg)] with
      n hn0 ⟨hσ_pow', _⟩ ⟨⟨hk_min, hk_2d, hgap⟩, hinv_le⟩
    exact advantage_fullGenS_le himgLen E δ γ d γ_core c_eval d_eval rfl rfl
      hL_le_σ r hS hdense evaluate adversary hlaw rfl hn0 hk_min hk_2d hgap
      hσ_pow' (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hinv_le)
  · filter_upwards [eventually_ge_atTop (σ 0), hσ, hparam_tendsto.eventually hev_k_base] with
      n hn0 ⟨hσ_pow', _⟩ ⟨hk_min, hk_2d, hgap⟩
    exact entropy_fullGenS_ge himgLen E δ γ d γ_core rfl hL_le_σ r hS
      hdense rfl hn0 (by omega) hk_2d hgap hσ_pow'

/-- A step towards [Liu and Pass, Theorem 5.5, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020].
Each pair of natural parameters has its own polynomial time bound. A single polynomial
valid for all pairs remains open (#798). -/
theorem OneWay.exists_condEPPRG {f : List Bool → List Bool} (hf : OneWay f) (δ γ : ℕ) :
    ∃ (G : List Bool → List Bool) (α : ℕ),
      CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ α := by
  obtain ⟨g, imgLen, hg, himgLen, -⟩ := hf.exists_fixedOutputLength
  obtain ⟨c_i, d_i, himg_raw⟩ := hg.polyTime.polyBounded_length.exists_le
  have himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i := fun k => by
    simpa only [encBits_apply, himgLen, List.length_replicate] using
      himg_raw (List.replicate k false)
  exact ⟨_, _, hg.condEPPRG_fullGenS himgLen himg_le δ γ 0⟩

end Cslib.Crypto
