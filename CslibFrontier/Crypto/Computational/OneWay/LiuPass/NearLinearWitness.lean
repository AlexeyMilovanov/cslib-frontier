/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Schedule
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputSuffix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsWordsAt
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# A witness printer for truncated Liu–Pass generator outputs

This is a description-length argument for the reduction of [Liu and Pass, §5.2][LiuPass2020].
For the polynomially stretched schedule in
`CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Schedule`, the theorem
`timeBoundedAt_fullGenS_take_le` applies eventually in seed length `n`, uniformly to every
truncation count `c ≤ γ + 1` and every seed `z` of length `n`. It gives the length of
`y = (G z).take (|G z| - c)` as `n + γ ⌊log₂ n⌋ - c` and gives
`K^t(y) ≤ n + 2 ⌊log₂ n⌋ + b` once `t ≥ T_wit`, where `T_wit ≤ |y| + |y|^β` for `β > 0`.
The printer receives the encoded pair `(H, z)`: its header contains the generator parameters, block
index, log-seed-length and truncation count. In the general identity, the core seed must fit in the
seed, the selected block index must satisfy `2 d ⌊log₂ k⌋ ≤ k`, and `c` must not exceed the
core length `L + γ ⌊log₂ |z|⌋`; the stretched-schedule theorem ensures these conditions eventually
for every `c ≤ γ + 1`. The time bound includes this header-assisted witness machine; it does not
assert a rate-one algorithm whose only input is the seed `z`.

## Main result

* `Cslib.Crypto.LiuPass.timeBoundedAt_fullGenS_take_le`: the description bound for every
  positive overhead exponent, with a choice of padding independent of the hash parameters.

## References

* [Y. Liu, R. Pass, *On One-way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Section 5 and Appendix A).
-/

public section

open Turing.MultiTapeTM

/-! ### The witness header and the witness output -/

namespace Cslib.Crypto.LiuPass

open Filter

/-- Header carried by the witness program for a truncated `fullGenS` output: fixed numeric
parameters `(d, γ_core, γ, c)` are encoded in unary (`encUnary`), while the block index `k` and
log-seed-length `ℓ` are encoded in binary (`Cslib.Encoding.encNat`). -/
private structure WitnessHeader where
  /-- The hash-gap parameter `d`. -/
  d : ℕ
  /-- The stretch parameter `γ_core`. -/
  γ_core : ℕ
  /-- The stretch parameter `γ`. -/
  γ : ℕ
  /-- The block index `k`. -/
  k : ℕ
  /-- The log-length `ℓ` of the seed. -/
  ℓ : ℕ
  /-- The number `c` of truncated output bits. -/
  c : ℕ

/-- Framed unary `d`, `γ_core`, `γ`, then framed binary `k`, `ℓ`, then unframed unary `c`. -/
private enc_structure eWitnessHeader : WitnessHeader where
  d : encUnary,
  γ_core : encUnary,
  γ : encUnary,
  k : Cslib.Encoding.encNat,
  ℓ : Cslib.Encoding.encNat,
  c : encUnary

/-- Size budget for the encoded header, the two decoded binary fields and the core prefix. -/
private def WitnessHeader.hsize (imgLen : ℕ → ℕ) (H : WitnessHeader) : ℕ :=
  (eWitnessHeader H).length + H.k + H.ℓ + coreSeedLen imgLen H.d H.γ_core H.k

/-- The truncated core: the core block on the first `L = coreSeedLen imgLen H.d H.γ_core H.k`
seed bits, with its last `H.c` bits removed. -/
private def witnessCore (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (H : WitnessHeader) (z : List Bool) : List Bool :=
  let L := coreSeedLen imgLen H.d H.γ_core H.k
  let core := coreOut g imgLen H.d H.γ_core H.γ H.k H.ℓ (z.take L)
  core.take (core.length - H.c)

/-- The output printed from the witness program `(H, z)`: the seed without its core prefix,
followed by the truncated core. -/
private def witnessOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (H : WitnessHeader) (z : List Bool) : List Bool :=
  z.drop (coreSeedLen imgLen H.d H.γ_core H.k) ++ witnessCore g imgLen H z

/-- Exact length of the witness program:
`|(H, z)| = |z| + 4 d + 4 γ_core + 4 γ + 4 size k + 4 size ℓ + 2 c + 11`. -/
private theorem length_encProd_eWitnessHeader (H : WitnessHeader) (z : List Bool) :
    (encProd eWitnessHeader encBits (H, z)).length =
      z.length + 4 * H.d + 4 * H.γ_core + 4 * H.γ + 4 * H.k.size + 4 * H.ℓ.size + 2 * H.c +
        11 := by
  simp [eWitnessHeader_apply, eWitnessHeaderFields, Nat.size_eq_bits_len]
  omega

/-- If the core seed length `L = coreSeedLen imgLen d γ_core k` fits in `z`, the selected block
index satisfies `2 d ⌊log₂ k⌋ ≤ k`, and `c ≤ L + γ ⌊log₂ |z|⌋`, removing `c` bits from
`fullGenS σ g imgLen d γ_core γ z` gives the witness output of header
`⟨d, γ_core, γ, k, ⌊log₂ |z|⌋, c⟩`. -/
private theorem fullGenS_take_eq_witnessOut (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ c : ℕ) (z : List Bool)
    (hL : coreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ z.length)) ≤
      GeneratorReindex.parameter σ z.length)
    (hc : c ≤ coreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) +
      γ * Nat.log 2 z.length) :
    let Gz := fullGenS σ g imgLen d γ_core γ z
    Gz.take (Gz.length - c) =
      witnessOut g imgLen
        ⟨d, γ_core, γ, GeneratorReindex.parameter σ z.length, Nat.log 2 z.length, c⟩ z := by
  let k := GeneratorReindex.parameter σ z.length
  let L := coreSeedLen imgLen d γ_core k
  let core := coreOut g imgLen d γ_core γ k (Nat.log 2 z.length) (z.take L)
  have hcore : c ≤ core.length := by
    rw [show core.length = L + γ * Nat.log 2 z.length from
      length_coreOut _ _ _ _ _ _ _ _ hk (by rw [List.length_take, min_eq_left hL])]
    exact hc
  change (fullGenS σ g imgLen d γ_core γ z).take
      ((fullGenS σ g imgLen d γ_core γ z).length - c) =
    z.drop L ++ core.take (core.length - c)
  rw [fullGenS_eq_rawGenS σ g imgLen d γ_core γ z hL hk]
  change (z.drop L ++ core).take ((z.drop L ++ core).length - c) = _
  rw [List.length_append, Nat.add_sub_assoc hcore, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-! ### The witness machine -/

/-- The two words needed before streaming the suffix cost only a polynomial in the header
budget. Both computations read the framed header, and the second also reads the core prefix. -/
private theorem exists_computableInO_witnessCore {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ e : ℕ, 1 ≤ e ∧
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => coreSeedLen imgLen p.1.d p.1.γ_core p.1.k)
        (encProd eWitnessHeader encBits) encUnary
        (fun p => (p.1.hsize imgLen + 1) ^ e) (fun p => (p.1.hsize imgLen + 1) ^ e) ∧
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => witnessCore g imgLen p.1 p.2)
        (encProd eWitnessHeader encBits) encBits
        (fun p => (p.1.hsize imgLen + 1) ^ e) (fun p => (p.1.hsize imgLen + 1) ^ e) := by
  let post : CoreArgs × ℕ → List Bool := fun q =>
    let core := coreOut g imgLen q.1.d q.1.γ_core q.1.γ q.1.k q.1.ℓ q.1.zc
    core.take (core.length - q.2)
  have hPostPoly : ComputableInPolyTime post (encProd eCoreArgs encUnary) encBits := by
    have hEval := (computableInPolyTime_coreOut hg himgLen).comp
      (ComputableInPolyTime.fst eCoreArgs encUnary)
    dsimp [post]
    fun_prop
  obtain ⟨a, hseed⟩ := (computableInPolyTime_coreSeedLen_args himgLen).exists_computableInO_pow
  obtain ⟨b, hpost⟩ := hPostPoly.exists_computableInO_pow
  let e := max a b + 1
  let size := WitnessHeader.hsize imgLen
  have he : 0 < e := Nat.succ_pos _
  -- Decode k before evaluating the seed length. Its unary cost is included in size.
  have hk := ComputableInOWithOutput.natToUnary.comp eWitnessHeader_k_inO
  have hℓ := ComputableInOWithOutput.natToUnary.comp eWitnessHeader_ℓ_inO
  have hTriple : ComputableInOWithOutput (fun H : WitnessHeader => (H.d, H.γ_core, H.k))
      eWitnessHeader (encProd encUnary (encProd encUnary encUnary)) size size := by
    refine (eWitnessHeader_d_inO.prod (eWitnessHeader_γ_core_inO.prod hk)).mono 4 ?_ ?_ <;>
      intro H <;> dsimp only [size, WitnessHeader.hsize] <;> omega
  have hlen : (fun H : WitnessHeader =>
      (encProd encUnary (encProd encUnary encUnary) (H.d, H.γ_core, H.k)).length) ≼ size :=
    hTriple.length_le
  have hcost := (BigOLe.le_pow size he.ne').add
    ((hlen.add (.const 1 _)).pow_le (show a ≤ e by unfold e; omega))
  have hL := (hseed.comp hTriple).weaken hcost hcost
  have hf := ComputableInOWithOutput.fstAfterFrame eWitnessHeader encBits
  refine ⟨e, he, ?_, ?_⟩
  · refine (hL.comp hf).mono 2 ?_ ?_ <;> intro p
    all_goals
      have := Nat.le_self_pow he.ne' (size p.1 + 1)
      change (eWitnessHeader p.1).length + (size p.1 + 1) ^ e ≤ 2 * ((size p.1 + 1) ^ e + 1)
      dsimp only [size, WitnessHeader.hsize] at *
      omega
  -- Postprocessing sees only the decoded fields and the prefix, even for short seeds.
  let args (p : WitnessHeader × List Bool) :=
    (CoreArgs.mk p.1.d p.1.γ_core p.1.γ p.1.k p.1.ℓ
      (p.2.take (coreSeedLen imgLen p.1.d p.1.γ_core p.1.k)), p.1.c)
  let budget (p : WitnessHeader × List Bool) := (size p.1 + 1) ^ e
  have hargs :
      ComputableInOWithOutput args (encProd eWitnessHeader encBits) (encProd eCoreArgs encUnary)
      budget budget := by
    have hu := eCoreArgs_mk_inO (eWitnessHeader_d_inO.comp hf)
      (eWitnessHeader_γ_core_inO.comp hf) (eWitnessHeader_γ_inO.comp hf)
      (hk.comp hf) (hℓ.comp hf) (ComputableInOWithOutput.takeAfterFrame hL)
    refine (hu.prod (eWitnessHeader_c_inO.comp hf)).mono 16 ?_ ?_ <;> intro p
    all_goals
      have := Nat.le_self_pow he.ne' (size p.1 + 1)
      dsimp only [budget, size, WitnessHeader.hsize] at *
      omega
  have hargsLen : (fun p => (encProd eCoreArgs encUnary (args p)).length) ≼ fun p => size p.1 := by
    refine ⟨8, fun p => ?_⟩
    simp [args, size, WitnessHeader.hsize, eCoreArgs_apply, eCoreArgsFields,
      eWitnessHeader_apply, eWitnessHeaderFields]
    omega
  have hbound := (BigOLe.refl budget).add
    ((hargsLen.add (.const 1 _)).pow_le (show b ≤ e by unfold e; omega))
  exact (hpost.comp hargs).weaken hbound hbound

/-- The printer uses time `|z| + C · (hsize(H) + 1)^e` and space `C · (hsize(H) + 1)^e`.
The coefficient of the seed length is one. -/
private theorem exists_computableInTimeAndSpace_witnessOut {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ C e : ℕ, 1 ≤ C ∧ 1 ≤ e ∧
      ComputableInTimeAndSpace
        (fun p : WitnessHeader × List Bool => witnessOut g imgLen p.1 p.2)
        (encProd eWitnessHeader encBits) encBits
        (fun p => p.2.length + C * (p.1.hsize imgLen + 1) ^ e)
        (fun p => C * (p.1.hsize imgLen + 1) ^ e) := by
  obtain ⟨e, he, hL_inO, hCore_inO⟩ := exists_computableInO_witnessCore hg himgLen
  obtain ⟨c₁, ⟨k₁, State₁, hfinite₁, tm₁, htm₁⟩, _⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hL_inO
  obtain ⟨c₂, ⟨k₂, State₂, hfinite₂, tm₂, htm₂⟩, hlen₂⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hCore_inO
  let : Finite State₁ := hfinite₁
  let : Finite State₂ := hfinite₂
  let K := k₁ + k₂ + 4
  let e₁ : Fin (k₁ + 1) ↪ Fin K := Fin.castLEEmb (by omega)
  let e₂ : Fin (k₂ + 1) ↪ Fin K :=
    (Fin.natAddEmb (k₁ + 1)).trans (Fin.castLEEmb (by omega))
  let e₃ : Fin (0 + 2) ↪ Fin K :=
    (Fin.natAddEmb (k₁ + 1 + k₂)).trans (Fin.castLEEmb (by omega))
  -- The second computation preserves the count at T₁. The emitter reuses T₂.
  let T₁ : Fin K := ⟨k₁, by omega⟩
  let T₂ : Fin K := ⟨k₁ + 1 + k₂, by omega⟩
  let T₃ : Fin K := ⟨k₁ + 1 + k₂ + 1, by omega⟩
  let T₄ : Fin K := ⟨k₁ + k₂ + 3, by omega⟩
  have hdisjoint (j) : e₂ j ≠ T₁ := Fin.ne_of_val_ne (by
    change k₁ + 1 + j.val ≠ k₁
    omega)
  obtain ⟨h₁₂, h₃₁, h₃₂, h₄₁, h₄₂, h₃₄⟩ :
      T₁ ≠ T₂ ∧ T₃ ≠ T₁ ∧ T₃ ≠ T₂ ∧ T₄ ≠ T₁ ∧ T₄ ≠ T₂ ∧ T₃ ≠ T₄ := by
    simp only [T₁, T₂, T₃, T₄, ne_eq, Fin.mk.injEq]
    omega
  let tmWrite := (tm₁.outputToWord.extendTapes e₁).seq (tm₂.outputToWord.extendTapes e₂)
  let tmStream := ((appendRead frameValueReader T₄).seq (skipCounted T₁)).seq
    (copyInput.extendTapes (noTapes K))
  let tmWitness := (tmWrite.seq tmStream).seq (emitWord e₃ true).freezeInput
  let C := 100 * (c₁ + c₂ + K + 1)
  refine ⟨C, e, by omega, he, computableInTimeAndSpace_of_transformsWordsAt tmWitness ?_⟩
  intro p
  let x := encProd eWitnessHeader encBits p
  let R := (p.1.hsize imgLen + 1) ^ e
  let L := coreSeedLen imgLen p.1.d p.1.γ_core p.1.k
  let W := witnessCore g imgLen p.1 p.2
  let tmp := Function.update (fun _ => []) T₁ (List.replicate L true)
  let ws := Function.update tmp T₂ W
  let ws' := Function.update ws T₄ (eWitnessHeader p.1)
  have h₁ := ((htm₁ p).outputToWord_onTape (e := e₁) (V := T₁) rfl).transformsTapesAt_eq
  have h₂ := ((htm₂ p).outputToWord_extendTapes e₂).transformsTapesAt.wordsAt
    (x := x) (p := 1) (p' := 1) (ws := tmp) (ws' := ws) (e := [])
    (fun _ h => ⟨Fin.ext h, rfl, fun j => by simp [tmp, hdisjoint]⟩)
    (fun _ _ _ _ _ ⟨hp, hv, he⟩ => ⟨by simp [hp], hv, he⟩)
  have hstream := transformsWordsAt_dropAfterFrame T₁ T₄ h₄₁.symm (eWitnessHeader p.1) p.2 L ws
    (by simp [ws, tmp, h₁₂]) (by simp [ws, tmp, h₄₂, h₄₁])
  have hemit := ((transformsTapes_emitWord e₃ true W).words (ws := ws') (ws' := ws') (e := W)
    (fun _ => by
      change ws' T₂ = W ∧ ws' T₃ = []
      simp [ws', ws, tmp, h₄₂.symm, h₃₄, h₃₂, h₃₁])
    (fun _ _ _ h => h)).freezeInput x (x.length + 1)
  have hrun := ((TransformsWordsAt.seq h₁ h₂).seq hstream).seq hemit
  have hW : W.length ≤ c₂ * (R + 1) := hlen₂ p
  have hB : (eWitnessHeader p.1).length + L + 1 ≤ R := by
    refine le_trans ?_ (Nat.le_self_pow (show e ≠ 0 by omega) (p.1.hsize imgLen + 1))
    dsimp only [L, WitnessHeader.hsize]
    omega
  have hK : K ≤ K * R := Nat.le_mul_of_pos_right _ (by omega)
  have hc₁ : c₁ ≤ c₁ * R := Nat.le_mul_of_pos_right _ (by omega)
  have hc₂ : c₂ ≤ c₂ * R := Nat.le_mul_of_pos_right _ (by omega)
  have hCR : C * R = 100 * (c₁ * R + c₂ * R + K * R + R) := by unfold C; ring
  refine ⟨_, _, hrun.mono ?_ ?_⟩ <;>
    enc_len [R, W, Nat.mul_add, Nat.mul_one] at hW hK hc₁ hc₂ hCR ⊢

/-! ### The witness bound under the stretched schedule -/

/-- For any positive exponent `β` we can choose the padding exponent `D` **before** the hash
and stretch parameters. Eventually, uniformly over seeds and truncations by at most `γ + 1`
bits, the resulting output `y` has a description of length `n + 2 ⌊log₂ n⌋ + O(1)` that
prints it within `|y| + |y|^β` steps. -/
theorem timeBoundedAt_fullGenS_take_le {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    {β : ℝ} (hβ : 0 < β) :
    ∃ D : ℕ, ∀ d γ_core γ : ℕ, ∃ b : ℕ,
      let σ := fun k => coreSeedLen imgLen d γ_core k * (k + 1) ^ D
      ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
        let Gz := fullGenS σ g imgLen d γ_core γ z
        let y := Gz.take (Gz.length - c)
        y.length = n + γ * Nat.log 2 n - c ∧
        ∃ T : ℕ, (T : ℝ) ≤ (y.length : ℝ) + (y.length : ℝ) ^ β ∧
          ∀ {t : ℕ}, T ≤ t →
            Cslib.Kolmogorov.timeBoundedAt t y ≤ ((n + 2 * Nat.log 2 n + b : ℕ) : ℕ∞) := by
  obtain ⟨C, e, _, _, hmachine⟩ := exists_computableInTimeAndSpace_witnessOut hg himgLen
  obtain ⟨c_sim, hsim⟩ :=
    Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInTimeAndSpace_enc hmachine
  let q := d_i + 4
  let D := ⌈((q * e : ℕ) : ℝ) / β⌉₊ + 4
  have hexp : ((q * e : ℕ) : ℝ) < (D : ℝ) * β := by
    have hc := (div_le_iff₀ hβ).mp (Nat.le_ceil (((q * e : ℕ) : ℝ) / β))
    unfold D
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith
  refine ⟨D, fun d γ_core γ => ⟨4 * d + 4 * γ_core + 6 * γ + 21 + c_sim, ?_⟩⟩
  intro σ
  have habs := tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_add_le_rpow hexp (lt_of_le_of_lt (by positivity) hexp)
      ((C : ℝ) * 10 ^ e) ((γ : ℝ) + 1))
  have hparam := GeneratorReindex.parameter_tendsto σ
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_coreSeedLen_succ_le_pow himg_le d γ_core)
  filter_upwards [eventually_ge_atTop (σ 0), eventually_stretchedSchedule_bounds himg_le d γ_core D,
    hparam.eventually habs, hparam.eventually_ge_atTop (K + 4 * d + 4 * γ_core + 6 * γ + 25),
    hparam.eventually (Nat.eventually_mul_log_le (2 * d) Nat.one_lt_two)]
    with n hn hsch htime hk hgap
  intro c hc z hz Gz y
  subst n
  let k := GeneratorReindex.parameter σ z.length
  let L := coreSeedLen imgLen d γ_core k
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 z.length, c⟩
  have hlow : k + 1 ≤ L := coreSeedLen_ge_succ imgLen d γ_core k
  have hL : L ≤ k ^ q := by
    have h := hK (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact h.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hfit : L * (k + 1) ^ D ≤ z.length := GeneratorReindex.parameter_fits hn
  have hcore : L ≤ z.length := (Nat.le_mul_of_pos_right _ (by positivity)).trans hfit
  have hfree : k + (k + 1) ^ D ≤ z.length := by
    have h := Nat.mul_le_mul_right ((k + 1) ^ D) hlow
    rw [Nat.add_mul, Nat.one_mul] at h
    have : k ≤ k * (k + 1) ^ D := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hylen : y.length = z.length + γ * Nat.log 2 z.length - c := by
    simp [y, Gz, length_fullGenS]
  have hywit : y = witnessOut g imgLen H z :=
    fullGenS_take_eq_witnessOut σ g imgLen d γ_core γ c z hcore
      (by rw [← Nat.mul_assoc]; exact hgap) (show c ≤ L + γ * Nat.log 2 z.length by omega)
  -- The fourth power provides room for both binary fields in the description.
  have hkbit : 4 * Nat.log 2 k ≤ Nat.log 2 z.length := by
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    rw [Nat.mul_comm, Nat.pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_add_one 2 k) 4).trans
      ((Nat.pow_le_pow_right (by omega) (show 4 ≤ D by unfold D; omega)).trans (by omega))
  have hsk := Nat.size_le_log_two_add_one k
  have hlog : Nat.log 2 z.length ≤ k := hsch.2
  have hsℓ := Nat.size_le_size hlog
  have hsize : H.hsize imgLen + 1 ≤ 10 * k ^ q := by
    have hlen := length_encProd_eWitnessHeader H z
    rw [length_encProd, encBits_apply] at hlen
    dsimp only [H, WitnessHeader.hsize] at hlen ⊢
    omega
  refine ⟨hylen, z.length + C * (H.hsize imgLen + 1) ^ e, ?_, ?_⟩
  · have hy : k ^ D ≤ y.length := by
      have := Nat.pow_le_pow_left (show k ≤ k + 1 by omega) D
      omega
    have hrun : (C : ℝ) * ((H.hsize imgLen : ℝ) + 1) ^ e + ((γ : ℝ) + 1) ≤
        (y.length : ℝ) ^ β := calc
      _ ≤ C * 10 ^ e * (k : ℝ) ^ ((q * e : ℕ) : ℝ) + ((γ : ℝ) + 1) := by
        rw [Real.rpow_natCast, pow_mul, mul_assoc, ← mul_pow]
        gcongr
        exact_mod_cast hsize
      _ ≤ (k : ℝ) ^ ((D : ℝ) * β) := htime
      _ ≤ _ := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) hβ.le
    cast_linarith only [hrun, show z.length ≤ y.length + (γ + 1) by omega]
  · intro t ht
    rw [hywit]
    refine (hsim (H, z) ht).trans ?_
    rw [length_encProd_eWitnessHeader]
    gcongr 1
    dsimp only [H]
    omega

end Cslib.Crypto.LiuPass
