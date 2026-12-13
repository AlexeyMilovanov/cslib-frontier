/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
import CslibFrontier.Tactic.LinarithCast

/-!
# Integer-boundary spur offsets of a fractional-N frequency plan

A fractional-N synthesizer with phase-detector (reference) frequency `r` locks its VCO at
`x = (N + F / M) · r` with integers `N`, `F` and a modulus `M`. An output divider `D`, chosen by
frequency band, gives the output `x / D`; a requested output `f` asks for `x = D · f`. When `x`
is close to, but not at, an integer multiple of `r`, the fractional modulator produces an
*integer-boundary spur* at the offset

  `δ = dist(x, r ℤ)`  (`Cslib.distMul`, in `CslibFrontier.Foundations.Algebra.Order.Round`)

from the carrier. The output divider divides the spur's phase deviation, not its offset, so the
offset is the same at the output. A plan may carry two references and a rule that **toggles**
the reference when the measured distance to the nearest multiple is in `(0, T)`. The distance is
measured either at the VCO (`RuleDomain.vco`) or after the output divider (`RuleDomain.output`),
and the new reference is not checked again. This module states what such a rule guarantees,
for every frequency in a range, and checks it exactly over `ℚ`.

**The model** (`FracNPlan.Outcome`). The fraction is not fixed: any `F / M` with `M` at most a
stated modulus bound, and `x` within a stated error `ε` of `D · f`, is an admissible
realization. The rule reads `x / D` (or `x`) through a further error `η`, as firmware that
rounds the set frequency does. So the statements hold for every rounding of the fraction within
the error bound, not only for one algorithm's choice; `ε = r / (2 M_max)` covers any choice of
a closest fraction with denominator at most `M_max`. A spur offset is *bad* when it is nonzero
and lies in one of finitely many open or closed bands (`IsBadOffset`), for instance
`(0, Delta)` for "every spur is at least `Delta` from the carrier".

**The checker** (`FracNPlan.checkCells`). Everything in the model is piecewise linear in `f`
with rational breakpoints, so finitely many checks decide it. A certificate is a partition of
a range `[a, b]` into closed rational cells, each labelled `good`, `bad` or `undecided`. On a
cell, the checker encloses the realizations `x`, the readings of the rule and the offsets of
both references in intervals (`distEnclosure`), and uses two facts that intervals alone lose:
a nonzero offset is at least `r / M_max` (the fraction's granularity), and when the rule reads
`x` itself (at the VCO, or with `D = 1`) a reading outside `(0, T)` forces `δ = 0` or
`δ ≥ T - η`. A `good` cell has an admissible run and no bad offset for any admissible run, and a
`bad` cell has an admissible run and a bad offset for every admissible run. `undecided` cells
carry no claim; they are the thin slivers where the outcome depends on how the fraction is rounded.

Spur amplitudes are outside the model: the module locates the spurs, it does not bound their
level. Sub-fractional spurs at multiples of `r / M`, reference spurs and mixing products are also
outside it.

## Main definitions

* `Cslib.Electrical.distEnclosure`: integer bounds on `Cslib.distMul x r` for `x` in an integer
  interval.
* `Cslib.Electrical.FracNPlan`: divider bands, two references, the toggle threshold, the domain
  of the rule, the modulus bound and the two error bounds.
* `Cslib.Electrical.FracNPlan.Outcome`: the final spur offsets that the rule admits for a
  request, from a given starting reference.
* `Cslib.Electrical.FracNPlan.SpurFree`, `FracNPlan.SpurForced`: an admissible run exists and none
  ends with a bad offset; an admissible run exists and every one ends with a bad offset.
* `Cslib.Electrical.FracNPlan.checkCells`: the exact checker of a labelled partition.

## Main results

* `Cslib.Electrical.FracNPlan.spurFree_of_checkCells`: every frequency of a `good` cell is
  spur-free.
* `Cslib.Electrical.FracNPlan.spurForced_of_checkCells`: every frequency of a `bad` cell has a
  forced bad spur.
* `Cslib.Electrical.FracNPlan.spurFree_Icc_of_checkCells`: if every cell is `good`, every
  frequency of the whole range is spur-free.
-/

public section

namespace Cslib.Electrical

/-! ### Integer enclosure of the distance to the nearest multiple -/

/-- Integer endpoints `(lo', hi')` of an interval that contains `distMul x r` for every rational
`x ∈ [lo, hi]` (for even `r > 0`): exact when `[lo, hi]` lies in one half-period
`[k r, k r + r / 2]` or `[k r + r / 2, (k + 1) r]`, and coarser otherwise. -/
@[expose] def distEnclosure (r lo hi : ℤ) : ℤ × ℤ :=
  let m := lo / r * r
  if hi ≤ m + r then
    if 2 * hi ≤ 2 * m + r then (lo - m, hi - m)
    else if 2 * m + r ≤ 2 * lo then (m + r - hi, m + r - lo)
    else (min (lo - m) (m + r - hi), r / 2)
  else (0, min (r / 2) (max (m + r - lo) (hi - (m + r))))

theorem distEnclosure_spec {r lo hi : ℤ} {x : ℚ} (hr : 0 < r) (h2 : 2 ∣ r) (hlo : (lo : ℚ) ≤ x)
    (hhi : x ≤ hi) :
    ((distEnclosure r lo hi).1 : ℚ) ≤ distMul x r ∧ distMul x r ≤ (distEnclosure r lo hi).2 := by
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hhalf' : ((r / 2 : ℤ) : ℚ) = r / 2 := by
    rw [Int.cast_div h2 (by norm_num)]; norm_num
  simp only [distEnclosure]
  set k := lo / r
  have hk₁ : (k : ℚ) * r ≤ lo := by exact_mod_cast Int.ediv_mul_le lo hr.ne'
  have hmin := fun (h : x ≤ ((k : ℚ) + 1) * r) => distMul_eq_min k (hk₁.trans hlo) h
  have hupk1 := distMul_le_abs (x := x) (r := (r : ℚ)) (k + 1)
  push_cast at hupk1
  have hhalf := distMul_le_half (x := x) hrq
  have h0 := distMul_nonneg (x := x) (r := (r : ℚ))
  split_ifs with h₁ h₂ h₃ <;> push_cast [hhalf']
  · have hm := hmin (by cast_linarith)
    rw [min_eq_left (by cast_linarith)] at hm
    exact ⟨by cast_linarith, by cast_linarith⟩
  · have hm := hmin (by cast_linarith)
    rw [min_eq_right (by cast_linarith)] at hm
    exact ⟨by cast_linarith, by cast_linarith⟩
  · have hm := hmin (by cast_linarith)
    exact ⟨hm ▸ min_le_min (by cast_linarith) (by cast_linarith), hhalf⟩
  · refine ⟨h0, le_min hhalf ?_⟩
    rcases le_total x ((k + 1) * r) with h | h
    · rw [abs_of_nonpos (by linarith)] at hupk1
      exact hupk1.trans (le_trans (by linarith) (le_max_left _ _))
    · rw [abs_of_nonneg (by linarith)] at hupk1
      exact hupk1.trans (le_trans (by linarith) (le_max_right _ _))

/-! ### Offset bands -/

/-- A band of spur offsets: `[lo, hi]` if `closed`, else `(lo, hi)`. -/
structure OffsetBand where
  /-- The lower end. -/
  lo : ℤ
  /-- The upper end. -/
  hi : ℤ
  /-- Whether the band contains its ends. -/
  closed : Bool

namespace OffsetBand

/-- Membership of a rational offset in the band. -/
@[expose] def Mem (b : OffsetBand) (δ : ℚ) : Prop :=
  if b.closed then (b.lo : ℚ) ≤ δ ∧ δ ≤ b.hi else (b.lo : ℚ) < δ ∧ δ < b.hi

/-- The interval `[u, v]` misses the band. -/
@[expose] def disjointIcc (b : OffsetBand) (u v : ℤ) : Bool :=
  if b.closed then decide (v < b.lo) || decide (b.hi < u)
  else decide (v ≤ b.lo) || decide (b.hi ≤ u)

/-- The interval `[u, v]` lies in the band. -/
@[expose] def containsIcc (b : OffsetBand) (u v : ℤ) : Bool :=
  if b.closed then decide (b.lo ≤ u) && decide (v ≤ b.hi)
  else decide (b.lo < u) && decide (v < b.hi)

private lemma not_mem_of_disjointIcc {b : OffsetBand} {u v : ℤ} {δ : ℚ}
    (h : b.disjointIcc u v = true) (hu : (u : ℚ) ≤ δ) (hv : δ ≤ v) : ¬ b.Mem δ := by
  unfold disjointIcc at h; unfold Mem
  intro hm
  split_ifs at h hm <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at h <;>
    rcases h with h | h <;> cast_linarith [hm.1, hm.2]

private lemma mem_of_containsIcc {b : OffsetBand} {u v : ℤ} {δ : ℚ}
    (h : b.containsIcc u v = true) (hu : (u : ℚ) ≤ δ) (hv : δ ≤ v) : b.Mem δ := by
  unfold containsIcc at h; unfold Mem
  split_ifs at h ⊢ <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;>
    exact ⟨by cast_linarith, by cast_linarith⟩

end OffsetBand

/-- A spur offset is **bad** for the bands `bad` when it is nonzero and lies in one of them.
Offset `0` is the integer-N case, which has no fractional spur. -/
@[expose] def IsBadOffset (bad : List OffsetBand) (δ : ℚ) : Prop :=
  δ ≠ 0 ∧ ∃ b ∈ bad, b.Mem δ

/-- Every offset in `[lo, hi]` that is `0` or at least `lb` is good. -/
@[expose] def surelyGood (bad : List OffsetBand) (lo hi lb : ℤ) : Bool :=
  decide (hi < lb) || bad.all (·.disjointIcc (max lo lb) hi)

/-- Every offset in `[lo, hi]` that is `0` or at least `lb` is bad (in particular none is `0`). -/
@[expose] def surelyBad (bad : List OffsetBand) (lo hi lb : ℤ) : Bool :=
  decide (0 < lo) && bad.any (·.containsIcc (max lo lb) hi)

private lemma not_isBadOffset_of_surelyGood {bad : List OffsetBand} {lo hi lb : ℤ} {δ : ℚ}
    (h : surelyGood bad lo hi lb = true) (hlo : (lo : ℚ) ≤ δ) (hhi : δ ≤ hi)
    (hδ : δ = 0 ∨ (lb : ℚ) ≤ δ) : ¬ IsBadOffset bad δ := by
  rintro ⟨hne, b, hb, hm⟩
  have hδ' : (lb : ℚ) ≤ δ := hδ.resolve_left hne
  simp only [surelyGood, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with h | h
  · cast_linarith
  · exact OffsetBand.not_mem_of_disjointIcc (h b hb) (by push_cast; exact max_le hlo hδ') hhi hm

private lemma isBadOffset_of_surelyBad {bad : List OffsetBand} {lo hi lb : ℤ} {δ : ℚ}
    (h : surelyBad bad lo hi lb = true) (hlo : (lo : ℚ) ≤ δ) (hhi : δ ≤ hi)
    (hδ : δ = 0 ∨ (lb : ℚ) ≤ δ) : IsBadOffset bad δ := by
  simp only [surelyBad, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨h0, b, hb, hc⟩ := h
  have hne : δ ≠ 0 := by intro h; cast_linarith
  exact ⟨hne, b, hb, OffsetBand.mem_of_containsIcc hc
    (by push_cast; exact max_le hlo (hδ.resolve_left hne)) hhi⟩

/-! ### Frequency plans -/

/-- A band of requested output frequencies `[lo, hi)` served with the output divider `div`. -/
structure DividerBand where
  /-- The lowest frequency of the band. -/
  lo : ℤ
  /-- The first frequency above the band. -/
  hi : ℤ
  /-- The output divider. -/
  div : ℕ

/-- Where the reference-toggle rule measures the distance to the nearest multiple of the
reference: after the output divider, or at the VCO. -/
inductive RuleDomain
  /-- At the output frequency `x / D`. -/
  | output
  /-- At the VCO frequency `x`. -/
  | vco
  deriving DecidableEq

/-- A fractional-N frequency plan with a two-reference toggle rule. The plan's frequencies are
integers in a unit of the client's choice (for instance `1 / L` Hz), so that the checker runs
on integers; requests, realizations and offsets are rational numbers in the same unit. -/
structure FracNPlan where
  /-- The divider bands; a request may use the divider of any band that contains it. -/
  bands : List DividerBand
  /-- The two references (phase-detector frequencies); `ref false` is the default. -/
  ref : Bool → ℤ
  /-- The rule toggles the reference when the measured distance is in `(0, threshold)`. -/
  threshold : ℤ
  /-- Where the rule measures the distance. -/
  domain : RuleDomain
  /-- The largest fractional modulus `M`. -/
  maxDen : ℕ
  /-- The largest error `|x - D f|` of the realized VCO frequency. -/
  vcoErr : ℤ
  /-- The largest error of the rule's reading of `x / D` (or `x`). -/
  obsErr : ℤ

namespace FracNPlan

variable (p : FracNPlan)

/-- `D` is an output divider that the plan may use for the request `f`. -/
@[expose] def HasDivider (f : ℚ) (D : ℕ) : Prop :=
  ∃ b ∈ p.bands, (b.lo : ℚ) ≤ f ∧ f < b.hi ∧ b.div = D

/-- The divisor of the rule's reading: `D` after the output divider, `1` at the VCO. -/
@[expose] def obsDiv (D : ℕ) : ℕ :=
  match p.domain with
  | .output => D
  | .vco => 1

/-- An admissible realization of the request `f` with divider `D` and reference `r`: a VCO
frequency `x = (N + F / M) r` with `0 < M ≤ maxDen`, within `vcoErr` of `D f`. -/
@[expose] def IsRealization (f : ℚ) (D : ℕ) (r : ℤ) (x : ℚ) : Prop :=
  (∃ (N F : ℤ) (M : ℕ), 0 < M ∧ M ≤ p.maxDen ∧ x = r * (N + F / M)) ∧ |x - D * f| ≤ p.vcoErr

/-- The rule fires on the reading `y` with reference `r`. -/
@[expose] def Flags (r : ℤ) (y : ℚ) : Prop := 0 < distMul y r ∧ distMul y r < p.threshold

/-- `δ` is the integer-boundary spur offset after the rule, for some admissible run on the
request `f` that starts with the reference `ref s`: realize `f` with `ref s` and read the result
(the reading `y₀` is within `obsErr` of `x₀ / obsDiv D`); if the rule does not fire, the offset
is that of the realization, and if it fires, the request is realized again with the other
reference, without a further check. -/
@[expose] def Outcome (s : Bool) (f δ : ℚ) : Prop :=
  ∃ D, p.HasDivider f D ∧ ∃ x₀ y₀, p.IsRealization f D (p.ref s) x₀ ∧
    |y₀ - x₀ / p.obsDiv D| ≤ p.obsErr ∧
    ((¬ p.Flags (p.ref s) y₀ ∧ δ = distMul x₀ (p.ref s)) ∨
      (p.Flags (p.ref s) y₀ ∧ ∃ x₁, p.IsRealization f D (p.ref !s) x₁ ∧
        δ = distMul x₁ (p.ref !s)))

/-- Some admissible run on `f` from `ref s` exists, and none ends with a bad spur offset. -/
@[expose] def SpurFree (bad : List OffsetBand) (s : Bool) (f : ℚ) : Prop :=
  (∃ δ, p.Outcome s f δ) ∧ ∀ δ, p.Outcome s f δ → ¬ IsBadOffset bad δ

/-- Some admissible run on `f` from `ref s` exists, and every one ends with a bad offset. -/
@[expose] def SpurForced (bad : List OffsetBand) (s : Bool) (f : ℚ) : Prop :=
  (∃ δ, p.Outcome s f δ) ∧ ∀ δ, p.Outcome s f δ → IsBadOffset bad δ

/-- The side conditions of the checker, for both references `r`: `r > 0` is even and a multiple
of `maxDen > 0` (so that `r / 2` and the granularity `r / maxDen` are integers),
`r ≤ 2 maxDen vcoErr` (so that a closest fraction is admissible and every request in a band has
a run), `obsErr ≥ 0`, and every band has a positive divider. -/
@[expose] def valid : Bool :=
  [false, true].all (fun s => decide (0 < p.ref s) && p.ref s % 2 == 0 &&
      p.ref s % p.maxDen == 0 && decide (p.ref s ≤ 2 * p.maxDen * p.vcoErr)) &&
    decide (0 < p.maxDen) && decide (0 ≤ p.obsErr) && p.bands.all (fun b => decide (0 < b.div))

/-! ### The cell check -/

/-- The granularity `ref s / maxDen` of nonzero offsets. -/
@[expose] def grain (s : Bool) : ℤ := p.ref s / p.maxDen

/-- The enclosure of the offsets `dist(x, r ℤ)` over the realizations of the cell `[lo, hi]`. -/
@[expose] def offsetEnclosure (r : ℤ) (D : ℕ) (lo hi : ℤ) : ℤ × ℤ :=
  distEnclosure r (D * lo - p.vcoErr) (D * hi + p.vcoErr)

/-- The enclosure of `obsDiv D` times the rule's measured distances over the cell `[lo, hi]`. -/
@[expose] def readingEnclosure (s : Bool) (D : ℕ) (lo hi : ℤ) : ℤ × ℤ :=
  distEnclosure (p.obsDiv D * p.ref s) (D * lo - p.vcoErr - p.obsDiv D * p.obsErr)
    (D * hi + p.vcoErr + p.obsDiv D * p.obsErr)

/-- The rule surely fires on the cell (`e` from `readingEnclosure`). -/
@[expose] def surelyFires (D : ℕ) (e : ℤ × ℤ) : Bool :=
  decide (0 < e.1) && decide (e.2 < p.obsDiv D * p.threshold)

/-- The rule surely does not fire on the cell (`e` from `readingEnclosure`). -/
@[expose] def surelyQuiet (D : ℕ) (e : ℤ × ℤ) : Bool :=
  decide (e.2 ≤ 0) || decide (p.obsDiv D * p.threshold ≤ e.1)

/-- A lower bound for nonzero offsets of the first realization when the rule does not fire: the
granularity, and `threshold - obsErr` when the rule reads `x` itself. -/
@[expose] def quietLowerBound (s : Bool) (D : ℕ) : ℤ :=
  max (p.grain s)
    (if p.obsDiv D = 1 ∧ p.obsErr < p.grain s then p.threshold - p.obsErr else 0)

/-- With divider `D` and starting reference `ref s`, no run on the cell ends with a bad offset. -/
@[expose] def cellGoodAt (bad : List OffsetBand) (s : Bool) (D : ℕ) (lo hi : ℤ) : Bool :=
  let a := p.offsetEnclosure (p.ref s) D lo hi
  let b := p.offsetEnclosure (p.ref !s) D lo hi
  let y := p.readingEnclosure s D lo hi
  (p.surelyFires D y || surelyGood bad a.1 a.2 (p.quietLowerBound s D)) &&
    (p.surelyQuiet D y || surelyGood bad b.1 b.2 (p.grain !s))

/-- With divider `D` and starting reference `ref s`, every run on the cell ends with a bad
offset. -/
@[expose] def cellBadAt (bad : List OffsetBand) (s : Bool) (D : ℕ) (lo hi : ℤ) : Bool :=
  let a := p.offsetEnclosure (p.ref s) D lo hi
  let b := p.offsetEnclosure (p.ref !s) D lo hi
  let y := p.readingEnclosure s D lo hi
  (p.surelyQuiet D y && surelyBad bad a.1 a.2 (p.quietLowerBound s D)) ||
    (p.surelyFires D y && surelyBad bad b.1 b.2 (p.grain !s))

/-- The dividers of the bands that meet the cell `[lo, hi]`. -/
@[expose] def cellDividers (lo hi : ℤ) : List ℕ :=
  (p.bands.filter fun b => decide (b.lo ≤ hi) && decide (lo < b.hi)).map (·.div)

/-- Every frequency in the nonempty interval `[lo, hi]` lies in some divider band `[b.lo, b.hi)`. -/
@[expose] def bandsCover (lo hi : ℤ) : Bool :=
  decide (lo ≤ hi) && go p.bands.length lo
where
  /-- Greedily advances `cur` across bands covering `[cur, b.hi)` until past `hi`. -/
  go : ℕ → ℤ → Bool
    | 0, cur => decide (hi < cur)
    | n + 1, cur =>
      if hi < cur then true
      else match p.bands.find? (fun b => decide (b.lo ≤ cur) && decide (cur < b.hi)) with
        | none => false
        | some b => go n b.hi

/-- The divider bands cover the cell, and every divider that the cell may use is good. -/
@[expose] def cellGood (bad : List OffsetBand) (s : Bool) (lo hi : ℤ) : Bool :=
  p.bandsCover lo hi && (p.cellDividers lo hi).all fun D => p.cellGoodAt bad s D lo hi

/-- The divider bands cover the cell, and every divider that the cell may use is bad. -/
@[expose] def cellBad (bad : List OffsetBand) (s : Bool) (lo hi : ℤ) : Bool :=
  p.bandsCover lo hi && (p.cellDividers lo hi).all fun D => p.cellBadAt bad s D lo hi

end FracNPlan

/-- The label of a cell of a certificate. -/
inductive SpurVerdict
  /-- An admissible run exists, and none ends with a bad offset. -/
  | good
  /-- An admissible run exists, and every one ends with a bad offset. -/
  | bad
  /-- No claim. -/
  | undecided
  deriving DecidableEq

/-- A cell `[lo, hi]` of a partition, its lower end being the upper end of the previous cell. -/
structure SpurCell where
  /-- The upper end of the cell. -/
  hi : ℤ
  /-- The claim made for the cell. -/
  verdict : SpurVerdict

/-- The cells `(lo, hi, verdict)` of a partition that starts at `lo`. -/
@[expose] def spurCells : ℤ → List SpurCell → List (ℤ × ℤ × SpurVerdict)
  | _, [] => []
  | lo, c :: cs => (lo, c.hi, c.verdict) :: spurCells c.hi cs

/-- The upper end of a partition that starts at `lo`. -/
@[expose] def spurCellsEnd : ℤ → List SpurCell → ℤ
  | lo, [] => lo
  | _, c :: cs => spurCellsEnd c.hi cs

namespace FracNPlan

variable (p : FracNPlan)

/-- **The checker.** The plan is `valid`, the cells starting at `lo` are ordered, and each
`good` (`bad`) cell passes `cellGood` (`cellBad`) for the starting reference `ref s`. -/
@[expose] def checkCells (bad : List OffsetBand) (s : Bool) (lo : ℤ) (cs : List SpurCell) :
    Bool :=
  p.valid && go lo cs
where
  /-- The check of the cells. -/
  go : ℤ → List SpurCell → Bool
    | _, [] => true
    | lo, c :: cs => decide (lo ≤ c.hi) &&
        (match c.verdict with
          | .good => p.cellGood bad s lo c.hi
          | .bad => p.cellBad bad s lo c.hi
          | .undecided => true) && go c.hi cs

/-! ### Soundness -/

variable {p}

private structure ValidFacts (p : FracNPlan) : Prop where
  ref_pos : ∀ s, 0 < p.ref s
  two_dvd : ∀ s, 2 ∣ p.ref s
  grain_eq : ∀ s, ((p.grain s : ℤ) : ℚ) = p.ref s / p.maxDen
  maxDen_pos : 0 < p.maxDen
  obsErr_nonneg : (0 : ℚ) ≤ p.obsErr
  ref_le : ∀ s, (p.ref s : ℚ) ≤ 2 * p.maxDen * p.vcoErr
  div_pos : ∀ b ∈ p.bands, 0 < b.div

private lemma validFacts (hv : p.valid = true) : ValidFacts p := by
  simp only [valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩⟩, hM⟩, hη⟩, hb⟩ := hv
  have hall : ∀ s, 0 < p.ref s ∧ p.ref s % 2 = 0 ∧ p.ref s % p.maxDen = 0 ∧
      p.ref s ≤ 2 * p.maxDen * p.vcoErr := by
    intro s; cases s
    · exact ⟨h0, h1, h2, h3⟩
    · exact ⟨h4, h5, h6, h7⟩
  refine ⟨fun s => (hall s).1, fun s => Int.dvd_of_emod_eq_zero (hall s).2.1, fun s => ?_, hM,
    by exact_mod_cast hη, fun s => by exact_mod_cast (hall s).2.2.2, hb⟩
  rw [grain, Int.cast_div (Int.dvd_of_emod_eq_zero (hall s).2.2.1) (by exact_mod_cast hM.ne')]
  rfl

/-- The realizations of a request in the cell lie in the widened cell. -/
private lemma mem_widened {f x : ℚ} {lo hi : ℤ} {D : ℕ} (hf : (lo : ℚ) ≤ f ∧ f ≤ hi)
    (hx : |x - D * f| ≤ p.vcoErr) :
    (((D * lo - p.vcoErr : ℤ)) : ℚ) ≤ x ∧ x ≤ ((D * hi + p.vcoErr : ℤ) : ℚ) := by
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  have h1 : (D : ℚ) * lo ≤ D * f := mul_le_mul_of_nonneg_left hf.1 hD
  have h2 : (D : ℚ) * f ≤ D * hi := mul_le_mul_of_nonneg_left hf.2 hD
  constructor <;> cast_linarith [abs_le.mp hx]

/-- `obsDiv D` times a reading lies in the widened cell, widened again by `obsDiv D · obsErr`. -/
private lemma reading_mem {f x y : ℚ} {lo hi : ℤ} {D : ℕ} (hod : 0 < p.obsDiv D)
    (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) (hx : |x - D * f| ≤ p.vcoErr)
    (hy : |y - x / p.obsDiv D| ≤ p.obsErr) :
    (((D * lo - p.vcoErr - p.obsDiv D * p.obsErr : ℤ)) : ℚ) ≤ p.obsDiv D * y ∧
      p.obsDiv D * y ≤ ((D * hi + p.vcoErr + p.obsDiv D * p.obsErr : ℤ) : ℚ) := by
  obtain ⟨h1, h2⟩ := mem_widened hf hx
  push_cast at h1 h2 ⊢
  have hd : (0 : ℚ) < p.obsDiv D := by exact_mod_cast hod
  have hy' : |(p.obsDiv D : ℚ) * y - x| ≤ p.obsDiv D * p.obsErr := by
    have : (p.obsDiv D : ℚ) * y - x = p.obsDiv D * (y - x / p.obsDiv D) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hy hd.le
  constructor <;> linarith [abs_le.mp hy']

/-- The reading enclosure bounds `obsDiv D · dist(y, r)`. -/
private lemma reading_enc (hF : ValidFacts p) {f x y : ℚ} {lo hi : ℤ} {D : ℕ} (s : Bool)
    (hod : 0 < p.obsDiv D) (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) (hx : |x - D * f| ≤ p.vcoErr)
    (hy : |y - x / p.obsDiv D| ≤ p.obsErr) :
    ((p.readingEnclosure s D lo hi).1 : ℚ) ≤ p.obsDiv D * distMul y (p.ref s) ∧
      p.obsDiv D * distMul y (p.ref s) ≤ (p.readingEnclosure s D lo hi).2 := by
  have hm := reading_mem hod hf hx hy
  have := distEnclosure_spec (r := p.obsDiv D * p.ref s) (mul_pos (by exact_mod_cast hod)
    (hF.ref_pos s)) (Dvd.dvd.mul_left (hF.two_dvd s) _) hm.1 hm.2
  push_cast at this
  rwa [distMul_mul_left, Nat.abs_cast] at this

/-- The granularity bound for an admissible realization. -/
private lemma grid_bound (hF : ValidFacts p) {f x : ℚ} {D : ℕ} (s : Bool)
    (hx : p.IsRealization f D (p.ref s) x) :
    distMul x (p.ref s) = 0 ∨ (p.grain s : ℚ) ≤ distMul x (p.ref s) := by
  obtain ⟨⟨N, F, M, hM, hMle, hxe⟩, -⟩ := hx
  have hr : (0 : ℚ) < p.ref s := by exact_mod_cast hF.ref_pos s
  by_cases h0 : distMul x (p.ref s) = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    rw [hF.grain_eq]
    exact (div_le_div_of_nonneg_left hr.le (by exact_mod_cast hM) (by exact_mod_cast hMle)).trans
      (div_le_distMul_of_grid hr hM hxe h0)

/-- The lower bound `quietLowerBound` for the first realization when the rule is quiet. -/
private lemma quiet_bound (hF : ValidFacts p) {f x y : ℚ} {D : ℕ} (s : Bool)
    (hx : p.IsRealization f D (p.ref s) x) (hy : |y - x / p.obsDiv D| ≤ p.obsErr)
    (hq : ¬ p.Flags (p.ref s) y) :
    distMul x (p.ref s) = 0 ∨ (p.quietLowerBound s D : ℚ) ≤ distMul x (p.ref s) := by
  rcases grid_bound hF s hx with h | h
  · exact Or.inl h
  by_cases hc : p.obsDiv D = 1 ∧ p.obsErr < p.grain s
  · rw [hc.1, Nat.cast_one, div_one] at hy
    have l1 := distMul_le_distMul_add (x := x) (y := y) (r := (p.ref s : ℚ))
    have l2 := distMul_le_distMul_add (x := y) (y := x) (r := (p.ref s : ℚ))
    rw [abs_sub_comm] at l1
    simp only [Flags, not_and_or, not_lt] at hq
    rcases hq with hq | hq
    · cast_linarith [hc.2, distMul_nonneg (x := y) (r := (p.ref s : ℚ))]
    · right
      simp only [quietLowerBound]
      split_ifs
      push_cast
      exact max_le h (by linarith)
  · right
    simp only [quietLowerBound]
    split_ifs
    push_cast
    exact max_le h (by linarith [distMul_nonneg (x := x) (r := (p.ref s : ℚ))])

private lemma cellDividers_mem {f : ℚ} {lo hi : ℤ} {D : ℕ} (hf : (lo : ℚ) ≤ f ∧ f ≤ hi)
    (hD : p.HasDivider f D) : D ∈ p.cellDividers lo hi := by
  obtain ⟨b, hb, h1, h2, rfl⟩ := hD
  simp only [cellDividers, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨b, ⟨hb, ?_, ?_⟩, rfl⟩
  · exact_mod_cast (h1.trans hf.2)
  · exact_mod_cast (hf.1.trans_lt h2)

private lemma obsDiv_pos (hF : ValidFacts p) {f : ℚ} {D : ℕ} (hD : p.HasDivider f D) :
    0 < p.obsDiv D := by
  obtain ⟨b, hb, -, -, rfl⟩ := hD
  unfold obsDiv
  split
  · exact hF.div_pos b hb
  · exact Nat.one_pos

private lemma fires_of_surelyFires {D : ℕ} {r : ℤ} {y : ℚ} {e : ℤ × ℤ} (hod : 0 < p.obsDiv D)
    (h : p.surelyFires D e = true)
    (he : (e.1 : ℚ) ≤ p.obsDiv D * distMul y r ∧ p.obsDiv D * distMul y r ≤ e.2) :
    p.Flags r y := by
  simp only [surelyFires, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : (0 : ℚ) < p.obsDiv D := by exact_mod_cast hod
  exact ⟨pos_of_mul_pos_right (by cast_linarith) hd.le,
    lt_of_mul_lt_mul_left (by cast_linarith) hd.le⟩

private lemma quiet_of_surelyQuiet {D : ℕ} {r : ℤ} {y : ℚ} {e : ℤ × ℤ} (hod : 0 < p.obsDiv D)
    (h : p.surelyQuiet D e = true)
    (he : (e.1 : ℚ) ≤ p.obsDiv D * distMul y r ∧ p.obsDiv D * distMul y r ≤ e.2) :
    ¬ p.Flags r y := by
  simp only [surelyQuiet, Bool.or_eq_true, decide_eq_true_eq] at h
  rintro ⟨h1, h2⟩
  rcases h with h | h <;> cast_nlinarith

private lemma offset_enc (hF : ValidFacts p) {f x : ℚ} {lo hi : ℤ} {D : ℕ} (s : Bool)
    (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) (hx : |x - D * f| ≤ p.vcoErr) :
    ((p.offsetEnclosure (p.ref s) D lo hi).1 : ℚ) ≤ distMul x (p.ref s) ∧
      distMul x (p.ref s) ≤ (p.offsetEnclosure (p.ref s) D lo hi).2 := by
  have hm := mem_widened hf hx
  exact distEnclosure_spec (hF.ref_pos s) (hF.two_dvd s) hm.1 hm.2

private lemma spurFree_of_cellGoodAt (hF : ValidFacts p) {bad : List OffsetBand} {s : Bool}
    {lo hi : ℤ} {f δ : ℚ} {D : ℕ} (hD : p.HasDivider f D) (hf : (lo : ℚ) ≤ f ∧ f ≤ hi)
    (hc : p.cellGoodAt bad s D lo hi = true)
    {x₀ y₀ : ℚ} (hx₀ : p.IsRealization f D (p.ref s) x₀) (hy₀ : |y₀ - x₀ / p.obsDiv D| ≤ p.obsErr)
    (hδ : (¬ p.Flags (p.ref s) y₀ ∧ δ = distMul x₀ (p.ref s)) ∨
      (p.Flags (p.ref s) y₀ ∧ ∃ x₁, p.IsRealization f D (p.ref !s) x₁ ∧
        δ = distMul x₁ (p.ref !s))) :
    ¬ IsBadOffset bad δ := by
  have hod := obsDiv_pos hF hD
  simp only [cellGoodAt, Bool.and_eq_true, Bool.or_eq_true] at hc
  have hyEnc := reading_enc hF s hod hf hx₀.2 hy₀
  rcases hδ with ⟨hq, rfl⟩ | ⟨hfl, x₁, hx₁, rfl⟩
  · rcases hc.1 with h | h
    · exact absurd (fires_of_surelyFires hod h hyEnc) hq
    · have he := offset_enc hF s hf hx₀.2
      exact not_isBadOffset_of_surelyGood h he.1 he.2 (quiet_bound hF s hx₀ hy₀ hq)
  · rcases hc.2 with h | h
    · exact absurd hfl (quiet_of_surelyQuiet hod h hyEnc)
    · have he := offset_enc hF (!s) hf hx₁.2
      exact not_isBadOffset_of_surelyGood h he.1 he.2 (grid_bound hF (!s) hx₁)

private lemma isBad_of_cellBadAt (hF : ValidFacts p) {bad : List OffsetBand} {s : Bool}
    {lo hi : ℤ} {f δ : ℚ} {D : ℕ} (hD : p.HasDivider f D) (hf : (lo : ℚ) ≤ f ∧ f ≤ hi)
    (hc : p.cellBadAt bad s D lo hi = true)
    {x₀ y₀ : ℚ} (hx₀ : p.IsRealization f D (p.ref s) x₀) (hy₀ : |y₀ - x₀ / p.obsDiv D| ≤ p.obsErr)
    (hδ : (¬ p.Flags (p.ref s) y₀ ∧ δ = distMul x₀ (p.ref s)) ∨
      (p.Flags (p.ref s) y₀ ∧ ∃ x₁, p.IsRealization f D (p.ref !s) x₁ ∧
        δ = distMul x₁ (p.ref !s))) :
    IsBadOffset bad δ := by
  have hod := obsDiv_pos hF hD
  simp only [cellBadAt, Bool.and_eq_true, Bool.or_eq_true] at hc
  have hyEnc := reading_enc hF s hod hf hx₀.2 hy₀
  rcases hδ with ⟨hq, rfl⟩ | ⟨hfl, x₁, hx₁, rfl⟩
  · rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · have he := offset_enc hF s hf hx₀.2
      exact isBadOffset_of_surelyBad h he.1 he.2 (quiet_bound hF s hx₀ hy₀ hq)
    · exact absurd (fires_of_surelyFires hod h hyEnc) hq
  · rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hfl (quiet_of_surelyQuiet hod h hyEnc)
    · have he := offset_enc hF (!s) hf hx₁.2
      exact isBadOffset_of_surelyBad h he.1 he.2 (grid_bound hF (!s) hx₁)

/-- A valid plan has an admissible realization of every request with every reference: the
closest fraction with modulus `maxDen`. -/
theorem exists_isRealization (hv : p.valid = true) (f : ℚ) (D : ℕ) (s : Bool) :
    ∃ x, p.IsRealization f D (p.ref s) x := by
  have hF := validFacts hv
  have hr : (0 : ℚ) < p.ref s := by exact_mod_cast hF.ref_pos s
  have hM' : (0 : ℚ) < p.maxDen := by exact_mod_cast hF.maxDen_pos
  set z := D * f * p.maxDen / p.ref s
  refine ⟨p.ref s * (0 + round z / p.maxDen),
    ⟨0, round z, p.maxDen, hF.maxDen_pos, le_rfl, by simp⟩, ?_⟩
  have hz : p.ref s * (0 + round z / p.maxDen) - D * f =
      p.ref s / p.maxDen * (round z - z) := by
    have := hr.ne'
    simp only [z]; field_simp; ring
  rw [hz, abs_mul, abs_of_pos (div_pos hr hM'), abs_sub_comm]
  calc (p.ref s : ℚ) / p.maxDen * |z - round z| ≤ p.ref s / p.maxDen * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round z) (div_pos hr hM').le
    _ ≤ p.vcoErr := by
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; linarith [hF.ref_le s]

/-- A valid plan has an admissible run on every request that has a divider. -/
theorem exists_outcome (hv : p.valid = true) {f : ℚ} {D : ℕ} (hD : p.HasDivider f D)
    (s : Bool) : ∃ δ, p.Outcome s f δ := by
  have hF := validFacts hv
  obtain ⟨x₀, hx₀⟩ := exists_isRealization hv f D s
  have hy : |x₀ / p.obsDiv D - x₀ / p.obsDiv D| ≤ p.obsErr := by
    simpa using hF.obsErr_nonneg
  by_cases hfl : p.Flags (p.ref s) (x₀ / p.obsDiv D)
  · obtain ⟨x₁, hx₁⟩ := exists_isRealization hv f D (!s)
    exact ⟨_, D, hD, x₀, _, hx₀, hy, Or.inr ⟨hfl, x₁, hx₁, rfl⟩⟩
  · exact ⟨_, D, hD, x₀, _, hx₀, hy, Or.inl ⟨hfl, rfl⟩⟩

private lemma hasDivider_of_bandsCover {lo hi : ℤ} (h : p.bandsCover lo hi = true)
    {f : ℚ} (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) : ∃ D, p.HasDivider f D := by
  simp only [bandsCover, Bool.and_eq_true] at h
  have key : ∀ n (cur : ℤ), bandsCover.go p hi n cur = true →
      (cur : ℚ) ≤ f → f ≤ hi → ∃ D, p.HasDivider f D := by
    intro n
    induction n with
    | zero =>
      intro cur hg hcur hhi
      simp only [bandsCover.go, decide_eq_true_eq] at hg
      cast_linarith
    | succ n ih =>
      intro cur hg hcur hhi
      simp only [bandsCover.go] at hg
      split_ifs at hg with hlt
      · cast_linarith
      · cases hfind : p.bands.find? (fun b => decide (b.lo ≤ cur) && decide (cur < b.hi)) with
        | none => simp [hfind] at hg
        | some b =>
          rw [hfind] at hg
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          by_cases hfb : f < b.hi
          · exact ⟨b.div, b, hmem, by cast_linarith, hfb, rfl⟩
          · exact ih b.hi hg (le_of_not_gt hfb) hhi
  exact key p.bands.length lo h.2 hf.1 hf.2

private lemma spurFree_of_cellGood (hv : p.valid = true) {bad : List OffsetBand} {s : Bool}
    {lo hi : ℤ} {f : ℚ} (hc : p.cellGood bad s lo hi = true) (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) :
    p.SpurFree bad s f := by
  simp only [cellGood, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨D₀, hD₀⟩ := hasDivider_of_bandsCover hc.1 hf
  refine ⟨exists_outcome hv hD₀ s, ?_⟩
  rintro δ ⟨D, hD, x₀, y₀, hx₀, hy₀, hδ⟩
  exact spurFree_of_cellGoodAt (validFacts hv) hD hf (hc.2 D (cellDividers_mem hf hD)) hx₀ hy₀ hδ

private lemma spurForced_of_cellBad (hv : p.valid = true) {bad : List OffsetBand} {s : Bool}
    {lo hi : ℤ} {f : ℚ} (hc : p.cellBad bad s lo hi = true) (hf : (lo : ℚ) ≤ f ∧ f ≤ hi) :
    p.SpurForced bad s f := by
  simp only [cellBad, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨D₀, hD₀⟩ := hasDivider_of_bandsCover hc.1 hf
  refine ⟨exists_outcome hv hD₀ s, ?_⟩
  rintro δ ⟨D, hD, x₀, y₀, hx₀, hy₀, hδ⟩
  exact isBad_of_cellBadAt (validFacts hv) hD hf (hc.2 D (cellDividers_mem hf hD)) hx₀ hy₀ hδ

private lemma go_cell {bad : List OffsetBand} {s : Bool} :
    ∀ {lo : ℤ} {cs : List SpurCell}, checkCells.go p bad s lo cs = true →
      ∀ {a b : ℤ} {v : SpurVerdict}, (a, b, v) ∈ spurCells lo cs →
        (v = .good → p.cellGood bad s a b = true) ∧ (v = .bad → p.cellBad bad s a b = true)
  | _, [], _, _, _, _, h => by simp [spurCells] at h
  | lo, c :: cs, hg, a, b, v, h => by
    simp only [checkCells.go, Bool.and_eq_true] at hg
    obtain ⟨⟨-, hv⟩, hrest⟩ := hg
    simp only [spurCells, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · cases hc : c.verdict <;> rw [hc] at hv <;> simp_all
    · exact go_cell hrest h

/-- **Soundness for `good` cells.** Every request in a `good` cell of an accepted certificate has
an admissible run, and none ends with a bad spur offset. -/
theorem spurFree_of_checkCells {bad : List OffsetBand} {s : Bool} {lo : ℤ} {cs : List SpurCell}
    (h : p.checkCells bad s lo cs = true) {a b : ℤ} (hc : (a, b, .good) ∈ spurCells lo cs)
    {f : ℚ} (hf : (a : ℚ) ≤ f ∧ f ≤ b) : p.SpurFree bad s f := by
  simp only [checkCells, Bool.and_eq_true] at h
  exact spurFree_of_cellGood h.1 ((go_cell h.2 hc).1 rfl) hf

/-- **Soundness for `bad` cells.** Every request in a `bad` cell of an accepted certificate has
an admissible run, and every admissible run ends with a bad spur offset. -/
theorem spurForced_of_checkCells {bad : List OffsetBand} {s : Bool} {lo : ℤ}
    {cs : List SpurCell} (h : p.checkCells bad s lo cs = true) {a b : ℤ}
    (hc : (a, b, .bad) ∈ spurCells lo cs) {f : ℚ} (hf : (a : ℚ) ≤ f ∧ f ≤ b) :
    p.SpurForced bad s f := by
  simp only [checkCells, Bool.and_eq_true] at h
  exact spurForced_of_cellBad h.1 ((go_cell h.2 hc).2 rfl) hf

end FracNPlan

/-- The cells of a nonempty partition cover `[lo, spurCellsEnd lo cs]`. -/
theorem exists_mem_spurCells :
    ∀ {lo : ℤ} {cs : List SpurCell}, cs ≠ [] → ∀ {f : ℚ}, (lo : ℚ) ≤ f →
      f ≤ spurCellsEnd lo cs → ∃ a b v, (a, b, v) ∈ spurCells lo cs ∧ (a : ℚ) ≤ f ∧ f ≤ b
  | _, [], h, _, _, _ => absurd rfl h
  | lo, c :: cs, _, f, h₁, h₂ => by
    by_cases hf : f ≤ c.hi
    · exact ⟨lo, c.hi, c.verdict, by simp [spurCells], h₁, hf⟩
    · cases cs with
      | nil => simp only [spurCellsEnd] at h₂; exact absurd h₂ hf
      | cons d ds =>
        obtain ⟨a, b, v, hm, ha, hb⟩ :=
          exists_mem_spurCells (lo := c.hi) (cs := d :: ds) (List.cons_ne_nil _ _)
            (le_of_not_ge hf) h₂
        exact ⟨a, b, v, by simp only [spurCells]; exact List.mem_cons_of_mem _ hm, ha, hb⟩

namespace FracNPlan

variable {p : FracNPlan}

/-- **Whole-range soundness.** If an accepted certificate labels every cell `good`, every
request in its range is spur-free (has an admissible run and no bad spur offset). -/
theorem spurFree_Icc_of_checkCells {bad : List OffsetBand} {s : Bool} {lo : ℤ}
    {cs : List SpurCell} (h : p.checkCells bad s lo cs = true) (hne : cs ≠ [])
    (hall : cs.all (·.verdict == .good) = true) {f : ℚ} (h₁ : (lo : ℚ) ≤ f)
    (h₂ : f ≤ spurCellsEnd lo cs) : p.SpurFree bad s f := by
  obtain ⟨a, b, v, hm, ha, hb⟩ := exists_mem_spurCells hne h₁ h₂
  have key : ∀ {lo : ℤ} {cs : List SpurCell}, cs.all (·.verdict == .good) = true →
      ∀ {a b v}, (a, b, v) ∈ spurCells lo cs → v = .good := by
    intro lo cs
    induction cs generalizing lo with
    | nil => intro _ _ _ _ h; simp [spurCells] at h
    | cons c cs ih =>
      intro hall a b v h
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      simp only [spurCells, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨-, -, rfl⟩ | h
      · exact hall.1
      · exact ih hall.2 h
  obtain rfl := key hall hm
  exact spurFree_of_checkCells h hm ⟨ha, hb⟩

end FracNPlan

end Cslib.Electrical
