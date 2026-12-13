/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NoiseFloor

/-!
# Coloured noise through certified transfer functions: envelopes and a band-by-band budget

A noise budget in the frequency domain bounds the density of the noise at an output, a sum of
shaped sources `Σ_k S_k (f) ‖H_k (2 π i f)‖²` (`Cslib.Electrical.portPSD`), against a requirement
stated band by band. The source densities are known only through **envelopes**, such as a
datasheet curve with a margin: flat, `1/f`, `1/f²` and `1/f³` pieces on frequency bands. This
module states those envelopes, carries them through the gain checks of
`Cslib.LinearAlgebra.ParamTF.gainLeBox`, and checks a requirement on each band.

## Conventions

The conventions of `CslibFrontier.Languages.Electrical.NoiseFloor`: a density `S : ℝ → ℝ` is
**one-sided**, in `unit² / Hz` at the frequency `f` in hertz, and a band
(`Cslib.LinearAlgebra.FreqBand`, in hertz here) constrains `|f|`, so a bound stated on a band holds
at `f` and at `-f`. The gain checks run on the band widened to angular frequency,
`FreqBand.ofHertz`, which encloses `2 π` by `3.141592 < π < 3.141593`. A single-sideband phase
noise `L (f)` in `dBc / Hz` is such a one-sided density once converted to a ratio; the factor `2`
of an integrated phase noise `2 ∫ L` is the client's.

That the port density is the density of the output noise (independent sources, wide-sense
stationary, a linear time-invariant circuit) is a modelling hypothesis of the clients, as in
`NoiseFloor`. The statements here are deterministic: they are about the function
`portPSD H S`, not about a random process.

## Envelopes

The coefficients `c = [c₀, c₁, …]` stand for `Σ_k c_k f^{-k}` (`Cslib.Electrical.envVal`), the
polynomial `Σ_k c_k X^k` at `X = 1/f`. On a band `B` with `0 < B.lo`, or for a list `c` of at most
one term, and with every `c_k ≥ 0` (`Cslib.Electrical.envOk`), the envelope decreases in `|f|`, so
its maximum on the band is its value at the lower edge, the rational `Cslib.Electrical.peakOn`
(`Cslib.Electrical.envVal_lo`, `Cslib.Electrical.envVal_le_peakOn`). An envelope
(`Cslib.Electrical.PsdEnvelope`) is a list of pieces (`Cslib.Electrical.EnvPiece`), each such a
combination on a band; a piece bounds a density `S` (`EnvPiece.Bounds`) if
`S f ≤ Σ_k c_k |f|^{-k}` at every frequency `f` of its band, restricted to `f ≠ 0` when
`c.length > 1` so `0⁻¹ = 0` is never used at `f = 0` while constant pieces (`c.length ≤ 1`) still
constrain `f = 0`, and an envelope bounds `S` when every piece does (`PsdEnvelope.Bounds`).

## Pointwise transfer

If `gainLeBox` accepts `‖H_κ (i ω)‖² ≤ γ²` on `B.ofHertz` for every `κ` of a parameter interval,
and `0 ≤ S f ≤ E` at a frequency `f` of `B`, then `S f ‖H_κ (2 π i f)‖² ≤ γ² E`
(`Cslib.Electrical.mul_sq_norm_le_of_gainLeBox`). The lower bound, `γ² s ≤ ‖H_κ‖² S` for a floor
`s ≤ S` and `gainGeBox`, is `NoiseFloor`'s `floorCheck`, which this module reuses.

## The budget

A `Cslib.Electrical.ShapedSource` is a source with its transfer function to the output
(`Cslib.LinearAlgebra.ParamTF`), an upper envelope and a list of floors (`PsdFloor`) of its
density. A `Cslib.Electrical.BudgetRow` is a requirement `portPSD ≤ limit` on a band `B`, with,
for each source, the piece of its envelope and the squared gain bound `γ²` on `B`, and optionally,
for each source, a floor and a lower squared gain bound. The row's **certified upper envelope** is
`Σ_k γ_k² E_k (|f|)` (`Cslib.Electrical.shapedEnvelope`), and its maximum on `B` is the rational
`Σ_k γ_k² E_k (B.lo)` (`Cslib.Electrical.shapedPeak`).

`Cslib.Electrical.rowVerdict` returns a `Cslib.Electrical.BudgetVerdict`:

* `proved`: the gain checks accept and `shapedPeak ≤ limit`; the port density is at most the limit
  on the whole band;
* `violated f`: the **lower** evidence, `floorCheck` with the floors and the lower gain bounds,
  proves a floor above the limit on the band, witnessing that the port density exceeds the limit at
  the rational frequency `f = B.lo` of the band;
* `exceeds f`: the gain checks accept but the certified upper envelope exceeds the limit at the
  rational frequency `f = B.lo` of the band. This is **not** a violation: the envelope is only an
  upper bound. With `H = 1`, a density `S = 0` below the envelope `1`, and the limit `1/2`, the
  density meets the limit everywhere while the envelope exceeds it everywhere;
* `inconclusive`: a gain check or a lookup failed.

`Cslib.Electrical.BudgetVerdict.HoldsWhere` states what each outcome asserts, and
`Cslib.Electrical.rowVerdict_holds` proves it for every parameter value of the interval, every
family of densities admitted by the sources (`ShapedSource.Admits`), and every family of
transfer functions that agree with the sources' `ParamTF`s on the band where their
denominators do not vanish (as the netlist responses of `NoiseFloor` do).
`Cslib.Electrical.budgetCheck` returns `true` when every row of a list has verdict `proved`
(`Cslib.Electrical.portPSD_le_of_budgetCheck`) and `false` otherwise; evaluating `rowVerdict` on
each row alongside `r.band` reports the band and outcome (including its witness frequency) of any
row that is not `proved`.

## Main definitions

* `Cslib.Electrical.envVal`, `Cslib.Electrical.envOk`, `Cslib.Electrical.peakOn`,
  `Cslib.Electrical.EnvPiece`, `EnvPiece.Bounds`, `Cslib.Electrical.PsdEnvelope`,
  `PsdEnvelope.Bounds`.
* `Cslib.Electrical.ShapedSource`, `ShapedSource.Admits`, `Cslib.Electrical.BudgetTerm`,
  `Cslib.Electrical.BudgetRow`, `Cslib.Electrical.shapedEnvelope`, `Cslib.Electrical.shapedPeak`,
  `Cslib.Electrical.BudgetVerdict`, `BudgetVerdict.HoldsWhere`, `Cslib.Electrical.rowVerdict`,
  `Cslib.Electrical.budgetCheck`.

## Main results

* `Cslib.Electrical.envVal_le_peakOn`: the maximum of an envelope on a band is at its lower edge.
* `Cslib.Electrical.mul_sq_norm_le_of_gainLeBox`: the pointwise transfer of an upper bound.
* `Cslib.Electrical.portPSD_le_shapedEnvelope`: the port density is below the certified envelope.
* `Cslib.Electrical.rowVerdict_holds`, `Cslib.Electrical.portPSD_le_of_budgetCheck`.
-/

public section

open Complex Set Polynomial Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

/-! ### Envelopes -/

/-- **The value of an envelope** with coefficients `c = [c₀, c₁, …]` at the frequency `f`:
`Σ_k c_k f^{-k}`, the polynomial `Σ_k c_k X^k` at `X = f⁻¹`. -/
@[expose] noncomputable def envVal (c : List ℚ) (f : ℝ) : ℝ := aeval f⁻¹ (ofCoeffList c)

/-- Whether the coefficients `c` are an envelope that decreases on the band `B`: every
coefficient is nonnegative, and `0 < B.lo` unless `c` has at most the constant term. -/
@[expose] def envOk (c : List ℚ) (B : FreqBand) : Bool :=
  c.all (fun a => decide (0 ≤ a)) && (decide (0 < B.lo) || decide (c.length ≤ 1))

/-- The value of the envelope `c` at the lower edge of the band `B`, `Σ_k c_k B.lo^{-k}`, as a
rational. -/
@[expose] def peakOn (c : List ℚ) (B : FreqBand) : ℚ := evalAt c B.lo⁻¹

/-- A polynomial with nonnegative coefficients is nonnegative and increasing on `[0, ∞)`. -/
private theorem aeval_mono {c : List ℚ} (hc : ∀ a ∈ c, 0 ≤ a) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    0 ≤ aeval x (ofCoeffList c) ∧ aeval x (ofCoeffList c) ≤ aeval y (ofCoeffList c) := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hc a List.mem_cons_self
    obtain ⟨h0, h1⟩ := ih fun b hb => hc b (List.mem_cons_of_mem _ hb)
    simp only [ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
    exact ⟨by positivity, by linarith [mul_le_mul hxy h1 h0 (hx.trans hxy)]⟩

/-- A constant envelope, of at most one coefficient, does not depend on the frequency. -/
private theorem envVal_of_length_le_one {c : List ℚ} (h : c.length ≤ 1) (x : ℝ) :
    envVal c x = c.headD 0 := by
  match c, h with
  | [], _ => simp [envVal]
  | [a], _ => simp [envVal, ofCoeffList_cons]

/-- At the lower edge of the band, an envelope that decreases on it takes the value `peakOn`. -/
theorem envVal_lo {c : List ℚ} {B : FreqBand} (h : envOk c B = true) :
    envVal c |(B.lo : ℝ)| = peakOn c B := by
  simp only [envOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨-, hlo | hlen⟩ := h
  · rw [abs_of_pos (by exact_mod_cast hlo), envVal, peakOn, ← aeval_ratCast, Rat.cast_inv]
  · rw [envVal_of_length_le_one hlen, peakOn, ← aeval_ratCast, Rat.cast_inv, ← envVal,
      envVal_of_length_le_one hlen]

/-- **The maximum of an envelope on a band** is its value at the lower edge. -/
theorem envVal_le_peakOn {c : List ℚ} {B : FreqBand} (h : envOk c B = true) {f : ℝ}
    (hf : B.Mem f) : envVal c |f| ≤ peakOn c B := by
  rw [← envVal_lo h]
  simp only [envOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨hc, hlo | hlen⟩ := h
  · have hlo' : (0 : ℝ) < B.lo := by exact_mod_cast hlo
    rw [abs_of_pos hlo', envVal, envVal]
    exact (aeval_mono hc (inv_nonneg.2 (abs_nonneg f)) (inv_anti₀ hlo' hf.1)).2
  · rw [envVal_of_length_le_one hlen, envVal_of_length_le_one hlen]

/-- A **piece of a power spectral density envelope**: a band in hertz and the coefficients
`c = [c₀, c₁, …]` of `Σ_k c_k f^{-k}`, in `unit² / Hz`, `unit²`, `unit² · Hz`, …. -/
structure EnvPiece where
  /-- The band, in hertz. -/
  band : FreqBand
  /-- The coefficients of `f⁰, f⁻¹, f⁻², …`. -/
  coeffs : List ℚ

/-- The piece bounds the density `S`: `S f ≤ Σ_k c_k |f|^{-k}` on the band, restricted to `f ≠ 0`
when `p.coeffs` has more than a constant term (so `0⁻¹ = 0` is never used at `f = 0`, while
constant pieces still constrain `f = 0`). -/
@[expose] def EnvPiece.Bounds (p : EnvPiece) (S : ℝ → ℝ) : Prop :=
  ∀ f, p.band.Mem f → (p.coeffs.length ≤ 1 ∨ f ≠ 0) → S f ≤ envVal p.coeffs |f|

/-- An **envelope of a one-sided power spectral density**: a list of pieces. Where pieces
overlap, each of them bounds the density. -/
structure PsdEnvelope where
  /-- The pieces. -/
  pieces : List EnvPiece

/-- The envelope bounds the density `S` on each of its pieces. -/
@[expose] def PsdEnvelope.Bounds (E : PsdEnvelope) (S : ℝ → ℝ) : Prop :=
  ∀ p ∈ E.pieces, p.Bounds S

/-! ### Pointwise transfer -/

/-- **Pointwise transfer of an upper bound.** If `gainLeBox` accepts `γ²` on the band `B` (in
hertz) widened to angular frequency, then for every parameter value `κ` of the interval, every
frequency `f` of `B`, and `0 ≤ S f ≤ E`, the shaped density is
`S f ‖H_κ (2 π i f)‖² ≤ γ² E`. -/
theorem mul_sq_norm_le_of_gainLeBox {tf : ParamTF} {B : FreqBand} {k₁ k₂ γsq : ℚ}
    {tD tP : BoxTree} (hg : tf.gainLeBox B.ofHertz k₁ k₂ γsq tD tP = true) {κ : ℝ}
    (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {f : ℝ} (hf : B.Mem f) {Sf E : ℝ} (hS0 : 0 ≤ Sf) (hS : Sf ≤ E) :
    Sf * ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 ≤ γsq * E := by
  have hγ := ParamTF.sq_norm_le_of_gainLeBox hg hκ (FreqBand.mem_ofHertz hf)
  have h0 : (0 : ℝ) ≤ γsq := (sq_nonneg _).trans hγ
  calc Sf * ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 ≤ Sf * γsq :=
        mul_le_mul_of_nonneg_left hγ hS0
    _ ≤ E * γsq := mul_le_mul_of_nonneg_right hS h0
    _ = γsq * E := mul_comm _ _

/-! ### Sources and rows -/

/-- A **shaped noise source**: its transfer function to the output, an upper envelope of its
density and a list of floors of its density. -/
structure ShapedSource where
  /-- The transfer function from the source to the output. -/
  tf : ParamTF
  /-- The upper envelope of the source density. -/
  upper : PsdEnvelope
  /-- Floors of the source density. -/
  floors : List PsdFloor

/-- The source admits the density `S`: `S` is nonnegative, below the upper envelope and above
every floor. -/
@[expose] def ShapedSource.Admits (src : ShapedSource) (S : ℝ → ℝ) : Prop :=
  (∀ f, 0 ≤ S f) ∧ src.upper.Bounds S ∧ ∀ F ∈ src.floors, F.Holds S

/-- The data of one source in a row: the index of a piece of its envelope (for an upper bound)
or of one of its floors (for a lower bound), a squared gain bound on the row's band, and the
subdivisions of `ParamTF.gainLeBox` or `ParamTF.gainGeBox` (untrusted). -/
structure BudgetTerm where
  /-- The index of the envelope piece or of the floor. -/
  idx : ℕ
  /-- The squared gain bound on the band. -/
  gainSq : ℚ
  /-- The subdivision for the positivity of the denominator. -/
  tD : BoxTree
  /-- The subdivision for the gain bound. -/
  tP : BoxTree

/-- A **requirement row** for `m` sources: the output density is at most `limit` (in
`unit² / Hz`) on `band` (in hertz). `upper` gives the upper data of each source, and `lower`, if
present, the lower data used to refute the requirement. -/
structure BudgetRow (m : ℕ) where
  /-- The band, in hertz. -/
  band : FreqBand
  /-- The limit of the output density, in `unit² / Hz`. -/
  limit : ℚ
  /-- The upper data of each source. -/
  upper : Fin m → BudgetTerm
  /-- The lower data of each source, if any. -/
  lower : Option (Fin m → BudgetTerm)

/-- The envelope coefficients of the piece `t.idx` of the source, or `[]` if there is none. -/
@[expose] def ShapedSource.coeffs (src : ShapedSource) (t : BudgetTerm) : List ℚ :=
  ((src.upper.pieces[t.idx]?).map EnvPiece.coeffs).getD []

/-- The upper check of one source on the band `B`: the piece `t.idx` exists, contains `B`, and
decreases on `B` (`envOk`), `0 ≤ γ²`, and `gainLeBox` accepts `γ²` on `B.ofHertz` and `[k₁, k₂]`. -/
@[expose] def ShapedSource.upperOk (src : ShapedSource) (B : FreqBand) (k₁ k₂ : ℚ)
    (t : BudgetTerm) : Bool :=
  (src.upper.pieces[t.idx]?).any (fun p => B.within p.band && envOk p.coeffs B) &&
    decide (0 ≤ t.gainSq) && src.tf.gainLeBox B.ofHertz k₁ k₂ t.gainSq t.tD t.tP

/-- The **certified upper envelope** of the upper data `u`, `Σ_k γ_k² E_k (|f|)`. -/
@[expose] noncomputable def shapedEnvelope {m : ℕ} (src : Fin m → ShapedSource)
    (u : Fin m → BudgetTerm) (f : ℝ) : ℝ :=
  ∑ k, ((u k).gainSq : ℝ) * envVal ((src k).coeffs (u k)) |f|

/-- The **maximum of the certified envelope** of the upper data `u` on the band `B`,
`Σ_k γ_k² E_k (B.lo)`. -/
@[expose] def shapedPeak {m : ℕ} (src : Fin m → ShapedSource) (B : FreqBand)
    (u : Fin m → BudgetTerm) : ℚ :=
  (List.ofFn fun k => (u k).gainSq * peakOn ((src k).coeffs (u k)) B).sum

/-- The floor term of one source for `floorCheck`: its transfer function, the level of its floor
`t.idx` (or `0`), and the lower gain data. -/
@[expose] def ShapedSource.lowerTerm (src : ShapedSource) (t : BudgetTerm) : NoiseTerm :=
  ⟨src.tf, ((src.floors[t.idx]?).map PsdFloor.level).getD 0, t.gainSq, t.tD, t.tP⟩

/-- The level that the lower data proves: `Σ_k s_k γ_k²`. -/
@[expose] def lowerLevel {m : ℕ} (src : Fin m → ShapedSource) (lw : Fin m → BudgetTerm) : ℚ :=
  (List.ofFn fun k => ((src k).lowerTerm (lw k)).psd * (lw k).gainSq).sum

/-- The refutation check of a row with the lower data `lw`: every floor `lw k` exists and its
band contains the row's band, `floorCheck` accepts the level `lowerLevel`, which is above the
limit, and the lower edge of the band lies in the band. -/
@[expose] def refutes {m : ℕ} (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (r : BudgetRow m)
    (lw : Fin m → BudgetTerm) : Bool :=
  (List.finRange m).all (fun k => ((src k).floors[(lw k).idx]?).any fun F =>
      r.band.within F.band) &&
    floorCheck (fun k => (src k).lowerTerm (lw k)) r.band k₁ k₂ (lowerLevel src lw) &&
    decide (r.limit < lowerLevel src lw) && r.band.memRat r.band.lo

/-- The outcome of a requirement row. -/
inductive BudgetVerdict
  /-- The output density is at most the limit on the whole band. -/
  | proved
  /-- The output density exceeds the limit at the frequency `f` of the band. -/
  | violated (f : ℚ)
  /-- The certified upper envelope exceeds the limit at the frequency `f` of the band; the
  density itself may not. -/
  | exceeds (f : ℚ)
  /-- A check or a lookup failed. -/
  | inconclusive
  deriving @[expose] DecidableEq, Repr

/-- What a verdict asserts about the output density `P` and the certified upper envelope `E` of
a row with band `B` and limit `limit`: `proved`, `P ≤ limit` on `B`; `violated f`, `f ∈ B` and
`limit < P f`; `exceeds f`, `P ≤ E` on `B`, `f ∈ B` and `limit < E f`, which says nothing about
`P f`; `inconclusive`, nothing. -/
@[expose] def BudgetVerdict.HoldsWhere (v : BudgetVerdict) (B : FreqBand) (limit : ℚ)
    (P E : ℝ → ℝ) : Prop :=
  match v with
  | proved => ∀ f, B.Mem f → P f ≤ limit
  | violated f => B.Mem (f : ℝ) ∧ (limit : ℝ) < P f
  | exceeds f => (∀ f', B.Mem f' → P f' ≤ E f') ∧ B.Mem (f : ℝ) ∧ (limit : ℝ) < E f
  | inconclusive => True

/-- **The verdict of a requirement row** for the sources `src` and the parameter interval
`[k₁, k₂]`: `proved` if every source passes `upperOk` and `shapedPeak ≤ limit`; otherwise
`violated B.lo` if the lower data refutes the row (`refutes`); otherwise `exceeds B.lo` if every
source passes `upperOk` and `B.lo` is in the band; otherwise `inconclusive`. -/
@[expose] def rowVerdict {m : ℕ} (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (r : BudgetRow m) :
    BudgetVerdict :=
  let up := (List.finRange m).all fun k => (src k).upperOk r.band k₁ k₂ (r.upper k)
  if up && decide (shapedPeak src r.band r.upper ≤ r.limit) then .proved
  else if r.lower.any (refutes src k₁ k₂ r) then .violated r.band.lo
  else if up && r.band.memRat r.band.lo then .exceeds r.band.lo
  else .inconclusive

variable {m : ℕ} {src : Fin m → ShapedSource} {k₁ k₂ : ℚ} {r : BudgetRow m}

/-- **What `upperOk` checks**, as facts about one source: `0 ≤ γ²`, and the coefficients of the
term are those of a piece of the envelope that contains `B`, decreases on `B`, and whose gain
check accepts. -/
theorem ShapedSource.upperOk_spec {s : ShapedSource} {B : FreqBand} {t : BudgetTerm}
    (h : s.upperOk B k₁ k₂ t = true) :
    (0 : ℝ) ≤ t.gainSq ∧ ∃ p ∈ s.upper.pieces, s.coeffs t = p.coeffs ∧
      B.within p.band = true ∧ envOk p.coeffs B = true ∧
        s.tf.gainLeBox B.ofHertz k₁ k₂ t.gainSq t.tD t.tP = true := by
  simp only [ShapedSource.upperOk, Bool.and_eq_true, Option.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨p, hp, hB, he⟩, h0⟩, hg⟩ := h
  exact ⟨by exact_mod_cast h0, p, List.mem_of_getElem? hp, by simp [ShapedSource.coeffs, hp],
    hB, he, hg⟩

/-- **The port density is below the certified envelope**: if every source passes `upperOk` with
the upper data `u` on the band `B`, then at every frequency of `B`,
`portPSD H S ≤ shapedEnvelope src u`. -/
theorem portPSD_le_shapedEnvelope {B : FreqBand} {u : Fin m → BudgetTerm}
    (hup : ∀ k, (src k).upperOk B k₁ k₂ (u k) = true) {S : Fin m → ℝ → ℝ}
    (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, B.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I))
    {f : ℝ} (hf : B.Mem f) :
    portPSD H S f ≤ shapedEnvelope src u f := by
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨-, p, hp, hc, hB, he, hg⟩ := ShapedSource.upperOk_spec (hup k)
  obtain ⟨hS0, hSup, -⟩ := hS k
  have hnz : p.coeffs.length ≤ 1 ∨ f ≠ 0 := by
    simp only [envOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
    exact he.2.symm.imp_right fun hlo h0 =>
      abs_ne_zero.1 ((lt_of_lt_of_le (by exact_mod_cast hlo : (0 : ℝ) < B.lo) hf.1).ne') h0
  rw [hH k f hf (ParamTF.den_ne_zero_of_gainLeBox hg hκ (FreqBand.mem_ofHertz hf)), hc]
  exact mul_sq_norm_le_of_gainLeBox hg hκ hf (hS0 f) (hSup p hp f (hf.of_within hB) hnz)

/-- The certified envelope is at most `shapedPeak` on the band. -/
private theorem shapedEnvelope_le_shapedPeak {B : FreqBand} {u : Fin m → BudgetTerm}
    (hup : ∀ k, (src k).upperOk B k₁ k₂ (u k) = true) {f : ℝ} (hf : B.Mem f) :
    shapedEnvelope src u f ≤ shapedPeak src B u := by
  rw [shapedPeak, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨h0, p, -, hc, -, he, -⟩ := ShapedSource.upperOk_spec (hup k)
  rw [hc, Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (envVal_le_peakOn he hf) h0

/-- At the lower edge of the band, the certified envelope is `shapedPeak`. -/
private theorem shapedEnvelope_lo {B : FreqBand} {u : Fin m → BudgetTerm}
    (hup : ∀ k, (src k).upperOk B k₁ k₂ (u k) = true) :
    shapedEnvelope src u (B.lo : ℝ) = shapedPeak src B u := by
  rw [shapedPeak, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, p, -, hc, -, he, -⟩ := ShapedSource.upperOk_spec (hup k)
  rw [hc, Rat.cast_mul, envVal_lo he]

/-- A refuting row: the port density is above the limit on the whole band. -/
private theorem lt_portPSD_of_refutes {lw : Fin m → BudgetTerm} (h : refutes src k₁ k₂ r lw = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, r.band.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I))
    {f : ℝ} (hf : r.band.Mem f) :
    (r.limit : ℝ) < portPSD H S f := by
  simp only [refutes, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hF, hc⟩, hlt⟩, -⟩ := h
  have hS' : ∀ k f, r.band.Mem f → (((src k).lowerTerm (lw k)).psd : ℝ) ≤ S k f := by
    intro k f hf
    obtain ⟨F, hF', hB⟩ := hF k
    simp only [ShapedSource.lowerTerm, hF', Option.map_some, Option.getD_some]
    obtain ⟨-, -, hSlo⟩ := hS k
    exact hSlo F (List.mem_of_getElem? hF') f (hf.of_within hB)
  have := PsdFloor.holds_of_floorCheck hc hS' hκ (H := H) (fun k f hf hne =>
    hH k f hf fun h0 => hne (by
      simp only [ShapedSource.lowerTerm, ParamTF.eval]
      rw [h0, div_zero])) f hf
  exact (by exact_mod_cast hlt : (r.limit : ℝ) < lowerLevel src lw).trans_le this

/-- **Soundness of the row verdict.** For every parameter value `κ ∈ [k₁, k₂]`, every family of
densities admitted by the sources, and every family of transfer functions that agree with the
sources' `ParamTF`s at `κ` on the band wherever their denominators do not vanish, the verdict of
the row holds for the port density
`portPSD H S` and the certified envelope `shapedEnvelope` (`BudgetVerdict.HoldsWhere`). -/
theorem rowVerdict_holds (r : BudgetRow m) {S : Fin m → ℝ → ℝ}
    (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, r.band.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)) :
    (rowVerdict src k₁ k₂ r).HoldsWhere r.band r.limit (portPSD H S)
      (shapedEnvelope src r.upper) := by
  unfold rowVerdict
  simp only
  split_ifs with h₁ h₂ h₃
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at h₁
    intro f hf
    exact (portPSD_le_shapedEnvelope h₁.1 hS hκ hH hf).trans
      ((shapedEnvelope_le_shapedPeak h₁.1 hf).trans (by exact_mod_cast h₁.2))
  · obtain ⟨lw, -, hlw⟩ := (Option.any_eq_true _ _).1 h₂
    have hmem : r.band.Mem (r.band.lo : ℝ) := by
      simp only [refutes, Bool.and_eq_true] at hlw
      exact FreqBand.mem_of_memRat hlw.2
    exact ⟨hmem, lt_portPSD_of_refutes hlw hS hκ hH hmem⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, not_and, not_le] at h₁ h₃
    refine ⟨fun f hf => portPSD_le_shapedEnvelope h₃.1 hS hκ hH hf,
      FreqBand.mem_of_memRat h₃.2, ?_⟩
    rw [shapedEnvelope_lo h₃.1]
    exact_mod_cast h₁ h₃.1
  · trivial

/-- **The budget check**: every row is `proved`. -/
@[expose] def budgetCheck (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (rows : List (BudgetRow m)) :
    Bool :=
  rows.all fun r => rowVerdict src k₁ k₂ r == .proved

/-- **Soundness of the budget check.** If `budgetCheck` accepts, then for every parameter value
`κ ∈ [k₁, k₂]`, every family of densities admitted by the sources, and every family of transfer
functions that agree with the sources' `ParamTF`s at `κ` on the bands wherever their
denominators do not vanish, the port density is at most each row's limit on its band. -/
theorem portPSD_le_of_budgetCheck {rows : List (BudgetRow m)}
    (h : budgetCheck src k₁ k₂ rows = true) {S : Fin m → ℝ → ℝ}
    (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {H : Fin m → ℂ → ℂ}
    (hH : ∀ r ∈ rows, ∀ k f, r.band.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)) :
    ∀ r ∈ rows, ∀ f, r.band.Mem f → portPSD H S f ≤ r.limit := by
  intro r hr
  have hv := rowVerdict_holds r hS hκ (hH r hr)
  have hp : rowVerdict src k₁ k₂ r = .proved := by
    simpa using List.all_eq_true.1 h r hr
  rw [hp] at hv
  exact hv

/-! ### Worked examples: proved, exceeds, and violated

For `H = 1`, the envelope `S ≤ 1`, and the band `1 ≤ |f| ≤ 10`, against the limit `1/2` the
certified envelope exceeds the limit (`exceeds 1`), which is not a violation: the density `0` is
admitted and meets the limit. With the floor `S ≥ 1` on the band and the lower gain bound
`‖H‖² ≥ 1/2`, the limit `1/4` is refuted (`violated 1`), and the density `1` is admitted by that
source. The limit `2` is proved. -/

/-- The source of the examples: `H = 1`, the envelope `S ≤ 1`, and the given floors. -/
private def unitSource (floors : List PsdFloor) : ShapedSource :=
  ⟨⟨[[1]], [[1]]⟩, ⟨[⟨⟨0, none⟩, [1]⟩]⟩, floors⟩

/-- The row of the examples on `1 ≤ |f| ≤ 10`, with `‖H‖² ≤ 2`. -/
private def unitRow (limit : ℚ) (lower : Option (Fin 1 → BudgetTerm)) : BudgetRow 1 :=
  ⟨⟨1, some 10⟩, limit, fun _ => ⟨0, 2, .leaf, .leaf⟩, lower⟩

private example : rowVerdict (fun _ => unitSource []) 0 1 (unitRow (1 / 2) none) = .exceeds 1 ∧
    rowVerdict (fun _ => unitSource []) 0 1 (unitRow 2 none) = .proved ∧
    rowVerdict (fun _ => unitSource [⟨⟨1, some 10⟩, 1⟩]) 0 1
      (unitRow (1 / 4) (some fun _ => ⟨0, 1 / 2, .leaf, .leaf⟩)) = .violated 1 := by
  decide +kernel

private example : (unitSource []).Admits (fun _ => 0) ∧
    ∀ f, portPSD (fun _ : Fin 1 => (unitSource []).tf.eval 0) (fun _ _ => 0) f ≤ 1 / 2 := by
  refine ⟨⟨fun _ => le_rfl, fun p hp f _ _ => ?_, by simp [unitSource]⟩, fun f => ?_⟩
  · simp only [unitSource, List.mem_singleton] at hp
    subst hp
    simp [envVal, ofCoeffList_cons]
  · norm_num [portPSD]

private example : (unitSource [⟨⟨1, some 10⟩, 1⟩]).Admits (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun p hp f _ _ => ?_, fun F hF f _ => ?_⟩
  · simp only [unitSource, List.mem_singleton] at hp
    subst hp
    simp [envVal, ofCoeffList_cons]
  · simp only [unitSource, List.mem_singleton] at hF
    subst hF
    simp

end Cslib.Electrical
