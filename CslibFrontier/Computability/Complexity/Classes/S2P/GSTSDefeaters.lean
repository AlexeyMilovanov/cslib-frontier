/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gutfreund–Shaltiel–Ta-Shma Deterministic and Randomized SAT / PSAT Defeaters

This module formalizes the polynomial-time refuter / defeater theorems of Gutfreund, Shaltiel,
and Ta-Shma (CCC 2005; *Computational Complexity* 16(3), 2007, Theorems 3.1 and 4.3):

1. **Unit-clause prefix self-reduction (`Cslib.Complexity.pinCNF`):** Prepends unit clauses
   fixing the first `min ψ.distinctVars.length α.length` distinct variables of `ψ` to the bits of
   `α`. Because `encCNF` is list-encoded, every pinned formula satisfies the two-sided length
   bound `(encCNF ψ).length ≤ (encCNF (pinCNF ψ α)).length ≤ L + L * (8 * L + 11)`
   (`length_encCNF_pinCNF_bounds`) and exact downward self-reducibility
   (`pinCNF_mem_SAT_iff_or`).
2. **Deterministic triple `SAT` and `PSAT` defeaters
   (`Cslib.Complexity.gsts_polyTime_triple_sat_and_psat_defeater`, GSTS 2007, Theorem 3.1):**
   Assuming `SAT ∉ P encCNF`, every deterministic polynomial-time candidate decider `D` for `SAT`
   (and every `D'` for prefix-`SAT`, `PSAT`) admits a deterministic polynomial-time generator `G`
   (respectively `G'`) producing, on unary input `m`, three formulas (respectively formula-prefix
   pairs) whose encoded `encCNF` (respectively `encPSAT`) lengths all lie in `[m, s(m)]`, such
   that at least one output defeats `D` (respectively `D'`) at every length `m` where the candidate
   errs on some instance of encoded length `m` (and hence at infinitely many lengths `m`).
3. **Randomized `5/48` split-coin `SAT` defeater
   (`Cslib.Complexity.gsts_randomized_sat_defeater_of_SAT_notMem_BPP`, GSTS 2007, Theorem 4.3):**
   Assuming `SAT ∉ BPP encCNF`, every polynomial-time randomized verifier `V` admits a
   polynomial-time sampler `S` outputting formulas of encoded length in `[m, s(m)]` such that at
   every length `m` where `V` has error at least `1 / 3` on some formula of length `m` (and hence
   infinitely often), at least a `5 / 48` fraction of the sampler's coin strings yield a formula
   on which `V` has error strictly greater than `1 / 6`.

## Main definitions

* `Cslib.Complexity.PSAT`: prefix satisfiability, pairing a CNF formula with an assignment prefix
  for variables `0, 1, …, α.length - 1`.
* `Cslib.Complexity.encPSAT`: canonical encoding `encProd encCNF encBits` for `PSAT` instances.
* `Cslib.Complexity.pinCNF`: unit-clause-prefix self-reduction along `ψ.distinctVars`.

## Main results

* `Cslib.Complexity.length_encCNF_pinCNF_bounds`: two-sided length monotonicity of `pinCNF`.
* `Cslib.Complexity.pinCNF_mem_SAT_iff_or`: downward self-reducibility of `pinCNF`.
* `Cslib.Complexity.gsts_polyTime_triple_sat_and_psat_defeater`: deterministic polynomial-time
  triple `SAT` and `PSAT` defeaters (GSTS 2007, Theorem 3.1).
* `Cslib.Complexity.gsts_randomized_sat_defeater_of_SAT_notMem_BPP`: split-coin `5 / 48`
  randomized `SAT` defeater (GSTS 2007, Theorem 4.3).
-/

public section

namespace Cslib.Complexity

open Finset Filter Cslib.Logic.PL Turing.MultiTapeTM

/-- Prefix satisfiability: pairs `(ψ, α)` admitting a satisfying assignment `σ` for `ψ` that
agrees with `α[i]` on each variable `i < α.length`. -/
@[expose] def PSAT : Set (CNF ℕ × List Bool) :=
  {p | ∃ σ : ℕ → Bool, (∀ i (hi : i < p.snd.length), σ i = p.snd[i]) ∧ p.fst.eval σ = true}

/-- Canonical encoding of a `PSAT` instance `(ψ, α)` as a framed formula encoding followed by the
raw Boolean prefix bits. -/
abbrev encPSAT : CNF ℕ × List Bool ↪ List Bool := encProd encCNF Turing.MultiTapeTM.encBits

/-- Unit-clause-prefix pinning: prepend unit clauses fixing the first
`min ψ.distinctVars.length α.length` distinct variables of `ψ` to the Boolean values in `α`. -/
@[expose] def pinCNF (ψ : CNF ℕ) (α : List Bool) : CNF ℕ :=
  (List.zip ψ.distinctVars α).map (fun l => [l]) ++ ψ

/-! ### Part 1: Unit-clause prefix pinning (`pinCNF`) -/

private def pinBound (L : ℕ) : ℕ := L + L * (8 * L + 11)

private theorem pinBound_mono {a b : ℕ} (h : a ≤ b) : pinBound a ≤ pinBound b := by
  unfold pinBound
  nlinarith

private theorem le_pinBound (L : ℕ) : L ≤ pinBound L := by
  unfold pinBound
  omega

private noncomputable def pinBoundPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X

private theorem pinBound_eq_eval (L : ℕ) : pinBound L = pinBoundPoly.eval L := by
  simp only [pinBound, pinBoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem length_distinctVars_le_encCNF (ψ : CNF ℕ) :
    ψ.distinctVars.length ≤ (encCNF ψ).length := by
  rw [CNF.length_distinctVars]
  exact ψ.numVars_le_length_vars.trans (SAT.length_vars_le ψ)

/-- Length monotonicity and quadratic upper bound for unit-clause-prefix pinning `pinCNF`:
every pinned formula has encoded length at least `(encCNF ψ).length` and at most
`L + L * (8 * L + 11)` where `L = (encCNF ψ).length`. -/
theorem length_encCNF_pinCNF_bounds (ψ : CNF ℕ) (α : List Bool) :
    (encCNF ψ).length ≤ (encCNF (pinCNF ψ α)).length ∧
      (encCNF (pinCNF ψ α)).length ≤
        (encCNF ψ).length + (encCNF ψ).length * (8 * (encCNF ψ).length + 11) := by
  have hmem : ∀ l ∈ List.zip ψ.distinctVars α, l.1 ∈ ψ.vars := by
    intro l hl
    exact CNF.mem_distinctVars.mp (List.of_mem_zip hl).1
  have hunits : (encCNF (SAT.units (List.zip ψ.distinctVars α))).length ≤
      (List.zip ψ.distinctVars α).length * (8 * (encCNF ψ).length + 11) :=
    SAT.length_encCNF_units_le hmem
  have hzip_le : (List.zip ψ.distinctVars α).length ≤ (encCNF ψ).length := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans (length_distinctVars_le_encCNF ψ)
  have happ : (encCNF (pinCNF ψ α)).length =
      (encCNF (SAT.units (List.zip ψ.distinctVars α))).length + (encCNF ψ).length :=
    SAT.length_encCNF_append (SAT.units (List.zip ψ.distinctVars α)) ψ
  refine ⟨by omega, ?_⟩
  have hmul : (List.zip ψ.distinctVars α).length * (8 * (encCNF ψ).length + 11) ≤
      (encCNF ψ).length * (8 * (encCNF ψ).length + 11) :=
    Nat.mul_le_mul_right _ hzip_le
  omega

private theorem pinCNF_nil (ψ : CNF ℕ) : pinCNF ψ [] = ψ := by simp [pinCNF]

private theorem eval_pinCNF_iff (σ : ℕ → Bool) (ψ : CNF ℕ) (α : List Bool) :
    (pinCNF ψ α).eval σ = true ↔
      (∀ l ∈ List.zip ψ.distinctVars α, σ l.1 = l.2) ∧ ψ.eval σ = true :=
  SAT.eval_units_append σ (List.zip ψ.distinctVars α) ψ

private theorem zip_append_singleton {α β : Type*} (xs : List α) (ys : List β) (b : β) :
    List.zip xs (ys ++ [b]) =
      if h : ys.length < xs.length then List.zip xs ys ++ [(xs[ys.length], b)]
      else List.zip xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, Nat.add_lt_add_iff_right]
      rw [ih ys]
      split_ifs with h <;> simp

/-- Downward self-reducibility of `pinCNF`: pinning `α` is satisfiable if and only if extending
`α` by `false` or by `true` yields a satisfiable pinned formula. -/
theorem pinCNF_mem_SAT_iff_or (ψ : CNF ℕ) (α : List Bool) :
    pinCNF ψ α ∈ SAT ↔ pinCNF ψ (α ++ [false]) ∈ SAT ∨ pinCNF ψ (α ++ [true]) ∈ SAT := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_pinCNF_iff] at hσ
    by_cases hlt : α.length < ψ.distinctVars.length
    · cases hb : σ ψ.distinctVars[α.length]
      · left
        refine ⟨σ, (eval_pinCNF_iff σ ψ (α ++ [false])).2 ⟨?_, hσ.2⟩⟩
        rw [zip_append_singleton]
        simp only [hlt, ↓reduceDIte]
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hσ.1 l hl
        · simp only [List.mem_singleton] at hl
          subst hl
          exact hb
      · right
        refine ⟨σ, (eval_pinCNF_iff σ ψ (α ++ [true])).2 ⟨?_, hσ.2⟩⟩
        rw [zip_append_singleton]
        simp only [hlt, ↓reduceDIte]
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hσ.1 l hl
        · simp only [List.mem_singleton] at hl
          subst hl
          exact hb
    · left
      refine ⟨σ, (eval_pinCNF_iff σ ψ (α ++ [false])).2 ⟨?_, hσ.2⟩⟩
      rw [zip_append_singleton]
      simp only [hlt, ↓reduceDIte]
      exact hσ.1
  · have hback : ∀ b : Bool, pinCNF ψ (α ++ [b]) ∈ SAT → pinCNF ψ α ∈ SAT := by
      rintro b ⟨σ, hσ⟩
      rw [eval_pinCNF_iff, zip_append_singleton] at hσ
      refine ⟨σ, (eval_pinCNF_iff σ ψ α).2 ⟨?_, hσ.2⟩⟩
      split_ifs at hσ with hlt
      · exact fun l hl => hσ.1 l (List.mem_append_left _ hl)
      · exact hσ.1
    exact fun h => h.elim (hback false) (hback true)

/-- Assignment reading the bit at each variable's index in `ψ.distinctVars`. -/
private def pinAssign (ψ : CNF ℕ) (α : List Bool) (v : ℕ) : Bool :=
  α.getD (ψ.distinctVars.idxOf v) false

private def pinEval (p : CNF ℕ × List Bool) : Bool :=
  p.1.eval (pinAssign p.1 p.2)

private theorem pinCNF_mem_SAT_iff_pinEval {ψ : CNF ℕ} {α : List Bool}
    (hα : ψ.distinctVars.length ≤ α.length) :
    pinCNF ψ α ∈ SAT ↔ pinEval (ψ, α) = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_pinCNF_iff] at hσ
    have hcongr : ∀ v ∈ ψ.vars, σ v = pinAssign ψ α v := by
      intro v hv
      have hdv : v ∈ ψ.distinctVars := CNF.mem_distinctVars.2 hv
      have hi : ψ.distinctVars.idxOf v < ψ.distinctVars.length :=
        List.idxOf_lt_length_iff.2 hdv
      have hiα : ψ.distinctVars.idxOf v < α.length := lt_of_lt_of_le hi hα
      have hmin : ψ.distinctVars.idxOf v < (List.zip ψ.distinctVars α).length := by
        rw [List.length_zip]
        exact lt_min hi hiα
      have hmem : (ψ.distinctVars[ψ.distinctVars.idxOf v], α[ψ.distinctVars.idxOf v]) ∈
          List.zip ψ.distinctVars α := by
        have := List.getElem_mem hmin
        simpa only [List.getElem_zip] using this
      have heq := hσ.1 _ hmem
      rw [List.getElem_idxOf hi] at heq
      rw [heq, pinAssign, List.getD_eq_getElem _ _ hiα]
    rw [pinEval, ← CNF.eval_congr hcongr]
    exact hσ.2
  · intro hev
    refine ⟨pinAssign ψ α, (eval_pinCNF_iff _ ψ α).2 ⟨?_, hev⟩⟩
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have hj' : j < min ψ.distinctVars.length α.length := by
      simpa only [List.length_zip] using hj
    have hjv : j < ψ.distinctVars.length := lt_of_lt_of_le hj' (Nat.min_le_left _ _)
    have hjα : j < α.length := lt_of_lt_of_le hj' (Nat.min_le_right _ _)
    simp only [List.getElem_zip, pinAssign]
    rw [(CNF.nodup_distinctVars ψ).idxOf_getElem j hjv, List.getD_eq_getElem _ _ hjα]

@[local fun_prop]
private theorem computableInPolyTime_pinCNF {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {α : γ → List Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hα : ComputableInPolyTime α encIn encBits) :
    ComputableInPolyTime (fun x => pinCNF (φ x) (α x)) encIn encCNF := by
  have _ : ComputableInPolyTime (fun x => List.zip (φ x).distinctVars (α x))
      encIn (encList (encProd encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp
      ((SAT.computableInPolyTime_distinctVars.comp hφ).prod
        (ComputableInPolyTime.bitsToList.comp hα))
  polytime [pinCNF]

@[local fun_prop]
private theorem computableInPolyTime_pinAssign {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {α : γ → List Bool} {v : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hα : ComputableInPolyTime α encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => pinAssign (φ x) (α x) (v x)) encIn encBool := by
  have _ := SAT.computableInPolyTime_distinctVars
  polytime [pinAssign]

@[local fun_prop]
private theorem computableInPolyTime_pinEval :
    ComputableInPolyTime pinEval (encProd encCNF encBits) encBool :=
  CNF.computableInPolyTime_eval (encV := encNat) (ComputableInPolyTime.fst encCNF encBits)
    (computableInPolyTime_pinAssign (by polytime) (by polytime) (by polytime))

/-! ### Part 2: Witness encoding, checking, and triple extraction -/

private def decodePairWit {τ : Type} {enc : τ ↪ List Bool}
    (dec : Decoder enc) (m B : ℕ) (w : List Bool) : τ × List Bool :=
  let p := dec.decode (w.take m)
  let k := ((w.drop m).take B).count true
  let α := ((w.drop (m + B)).take B).take k
  (p, α)

private def encodePairWit {τ : Type} (enc : τ ↪ List Bool) (B : ℕ) (p : τ)
    (α : List Bool) : List Bool :=
  enc p ++ List.replicate α.length true ++ List.replicate (B - α.length) false ++
    α ++ List.replicate (B - α.length) false

private theorem length_encodePairWit {τ : Type} {enc : τ ↪ List Bool} {m B : ℕ} {p : τ}
    {α : List Bool} (hp : (enc p).length = m) (hα : α.length ≤ B) :
    (encodePairWit enc B p α).length = m + 2 * B := by
  simp only [encodePairWit, List.length_append, List.length_replicate, hp]
  omega

private theorem decodePairWit_encodePairWit_append {τ : Type} {enc : τ ↪ List Bool}
    (dec : Decoder enc) {m B : ℕ} {p : τ} {α pad : List Bool}
    (hp : (enc p).length = m) (hα : α.length ≤ B) :
    decodePairWit dec m B (encodePairWit enc B p α ++ pad) = (p, α) := by
  have h1 : (encodePairWit enc B p α ++ pad).take m = enc p := by
    simp only [encodePairWit, List.append_assoc]
    rw [List.take_left' hp]
  have h2 : ((encodePairWit enc B p α ++ pad).drop m).take B =
      List.replicate α.length true ++ List.replicate (B - α.length) false := by
    have hlen :
        (List.replicate α.length true ++ List.replicate (B - α.length) false).length = B := by
      simp only [List.length_append, List.length_replicate]
      omega
    simp only [encodePairWit, List.append_assoc]
    rw [List.drop_left' hp, ← List.append_assoc, List.take_left' hlen]
  have hk : (((encodePairWit enc B p α ++ pad).drop m).take B).count true = α.length := by
    rw [h2, List.count_append, List.count_replicate_self, List.count_replicate]
    simp
  have h3 : ((encodePairWit enc B p α ++ pad).drop (m + B)).take B =
      α ++ List.replicate (B - α.length) false := by
    have hpre : (enc p ++ (List.replicate α.length true ++
        List.replicate (B - α.length) false)).length = m + B := by
      simp only [List.length_append, List.length_replicate, hp]
      omega
    have hmid : (α ++ List.replicate (B - α.length) false).length = B := by
      simp only [List.length_append, List.length_replicate]
      omega
    have hrew : encodePairWit enc B p α ++ pad =
        (enc p ++ (List.replicate α.length true ++ List.replicate (B - α.length) false)) ++
          ((α ++ List.replicate (B - α.length) false) ++ pad) := by
      simp only [encodePairWit, List.append_assoc]
    rw [hrew, List.drop_left' hpre, List.take_left' hmid]
  simp only [decodePairWit, h1, dec.decode_enc, hk, h3, List.take_left]

@[local fun_prop]
private theorem computableInPolyTime_decodePairWit {γ τ : Type} {encIn : γ ↪ List Bool}
    {enc : τ ↪ List Bool} {dec : Decoder enc}
    (hdec : ComputableInPolyTime dec.decode encBits enc)
    {m B : γ → ℕ} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime B encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodePairWit dec (m x) (B x) (w x))
      encIn (encProd enc encBits) := by
  have _ := hdec
  polytime [decodePairWit]

private abbrev decodeWit (m : ℕ) (w : List Bool) : CNF ℕ × List Bool :=
  decodePairWit cnfDecoder m m w

private abbrev encodeWit (m : ℕ) (ψ : CNF ℕ) (α : List Bool) : List Bool :=
  encodePairWit encCNF m ψ α

private theorem length_encodeWit {m : ℕ} {ψ : CNF ℕ} {α : List Bool}
    (hψ : (encCNF ψ).length = m) (hα : α.length ≤ m) :
    (encodeWit m ψ α).length = 3 * m := by
  rw [length_encodePairWit hψ hα]
  omega

private theorem decodeWit_encodeWit_append {m : ℕ} {ψ : CNF ℕ} {α pad : List Bool}
    (hψ : (encCNF ψ).length = m) (hα : α.length ≤ m) :
    decodeWit m (encodeWit m ψ α ++ pad) = (ψ, α) :=
  decodePairWit_encodePairWit_append cnfDecoder hψ hα

@[local fun_prop]
private theorem computableInPolyTime_decodeWit {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodeWit (m x) (w x)) encIn (encProd encCNF encBits) :=
  computableInPolyTime_decodePairWit cnfDecoder.computableInPolyTime hm hm hw

private def witCheckBody (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) : Bool :=
  let ψ := p.1
  let α := p.2
  let n := ψ.distinctVars.length
  (!D ψ && (α.length == n) && pinEval (ψ, α)) ||
    ((α.length == n) && D (pinCNF ψ α) && !pinEval (ψ, α)) ||
    (decide (α.length < n) && D (pinCNF ψ α) &&
      !D (pinCNF ψ (α ++ [false])) && !D (pinCNF ψ (α ++ [true])))

private def witCheck (D : CNF ℕ → Bool) (m : ℕ) (p : CNF ℕ × List Bool) : Bool :=
  ((encCNF p.1).length == m) && witCheckBody D p

private def extractTripleBody (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) :
    CNF ℕ × (CNF ℕ × CNF ℕ) :=
  let ψ := p.1
  let α := p.2
  let n := ψ.distinctVars.length
  if !D ψ && (α.length == n) && pinEval (ψ, α) then
    (ψ, ψ, ψ)
  else if (α.length == n) && D (pinCNF ψ α) && !pinEval (ψ, α) then
    (pinCNF ψ α, pinCNF ψ α, pinCNF ψ α)
  else
    (pinCNF ψ α, pinCNF ψ (α ++ [false]), pinCNF ψ (α ++ [true]))

private def extractTriple (D : CNF ℕ → Bool) (fallback : CNF ℕ) (m : ℕ)
    (p : CNF ℕ × List Bool) : CNF ℕ × (CNF ℕ × CNF ℕ) :=
  if (encCNF p.1).length == m then
    extractTripleBody D p
  else
    (fallback, fallback, fallback)

private theorem extractTripleBody_lengths (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) :
    let (φ₁, φ₂, φ₃) := extractTripleBody D p
    (encCNF p.1).length ≤ (encCNF φ₁).length ∧
      (encCNF φ₁).length ≤ pinBound (encCNF p.1).length ∧
      (encCNF p.1).length ≤ (encCNF φ₂).length ∧
      (encCNF φ₂).length ≤ pinBound (encCNF p.1).length ∧
      (encCNF p.1).length ≤ (encCNF φ₃).length ∧
      (encCNF φ₃).length ≤ pinBound (encCNF p.1).length := by
  dsimp only [extractTripleBody]
  split_ifs with h1 h2
  · have hhi : (encCNF p.1).length ≤ pinBound (encCNF p.1).length := le_pinBound _
    exact ⟨le_rfl, hhi, le_rfl, hhi, le_rfl, hhi⟩
  · obtain ⟨hlo, hhi⟩ := length_encCNF_pinCNF_bounds p.1 p.2
    exact ⟨hlo, hhi, hlo, hhi, hlo, hhi⟩
  · obtain ⟨hlo0, hhi0⟩ := length_encCNF_pinCNF_bounds p.1 p.2
    obtain ⟨hlo1, hhi1⟩ := length_encCNF_pinCNF_bounds p.1 (p.2 ++ [false])
    obtain ⟨hlo2, hhi2⟩ := length_encCNF_pinCNF_bounds p.1 (p.2 ++ [true])
    exact ⟨hlo0, hhi0, hlo1, hhi1, hlo2, hhi2⟩

private theorem extractTriple_lengths (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m B : ℕ}
    (hmB : m ≤ B) (hfb_lo : m ≤ (encCNF fallback).length)
    (hfb_hi : (encCNF fallback).length ≤ B) (p : CNF ℕ × List Bool) :
    let (φ₁, φ₂, φ₃) := extractTriple D fallback m p
    m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ pinBound B ∧
      m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ pinBound B ∧
      m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ pinBound B := by
  dsimp only [extractTriple]
  split_ifs with hm
  · have hlen : (encCNF p.1).length = m := beq_iff_eq.1 hm
    obtain ⟨a1, b1, a2, b2, a3, b3⟩ := extractTripleBody_lengths D p
    rw [hlen] at a1 b1 a2 b2 a3 b3
    have hb := pinBound_mono hmB
    exact ⟨a1, b1.trans hb, a2, b2.trans hb, a3, b3.trans hb⟩
  · have hhi' : (encCNF fallback).length ≤ pinBound B := hfb_hi.trans (le_pinBound B)
    exact ⟨hfb_lo, hhi', hfb_lo, hhi', hfb_lo, hhi'⟩

open scoped Classical in
private theorem extractTripleBody_defeats (D : CNF ℕ → Bool) {p : CNF ℕ × List Bool}
    (hw : witCheckBody D p = true) :
    let (φ₁, φ₂, φ₃) := extractTripleBody D p
    D φ₁ ≠ decide (φ₁ ∈ SAT) ∨ D φ₂ ≠ decide (φ₂ ∈ SAT) ∨ D φ₃ ≠ decide (φ₃ ∈ SAT) := by
  simp only [witCheckBody, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hw
  rcases hw with ((⟨⟨hDψ, hlen⟩, hev⟩ | ⟨⟨hlen, hDpin⟩, hev⟩) | ⟨⟨⟨hlt, hDpin⟩, hDf⟩, hDt⟩)
  · simp only [extractTripleBody, hDψ, hlen, hev, Bool.not_false]
    left
    have hsat : p.1 ∈ SAT := ⟨pinAssign p.1 p.2, hev⟩
    simp [hDψ, hsat]
  · simp only [extractTripleBody]
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      left
      have hsat : p.1 ∈ SAT := ⟨pinAssign p.1 p.2, h1.2⟩
      simp [h1.1.1, hsat]
    · left
      have hnsat : pinCNF p.1 p.2 ∉ SAT := by
        rw [pinCNF_mem_SAT_iff_pinEval (le_of_eq hlen.symm)]
        simp [hev]
      simp [hDpin, hnsat]
    · exfalso
      apply h2
      simp [hlen, hDpin, hev]
  · simp only [extractTripleBody]
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      left
      have hsat : p.1 ∈ SAT := ⟨pinAssign p.1 p.2, h1.2⟩
      simp [h1.1.1, hsat]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
      omega
    · by_cases hsat : pinCNF p.1 p.2 ∈ SAT
      · rcases (pinCNF_mem_SAT_iff_or p.1 p.2).1 hsat with hf | ht
        · right
          left
          simp [hDf, hf]
        · right
          right
          simp [hDt, ht]
      · left
        simp [hDpin, hsat]

open scoped Classical in
private theorem extractTriple_defeats (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m : ℕ}
    {p : CNF ℕ × List Bool} (hw : witCheck D m p = true) :
    let (φ₁, φ₂, φ₃) := extractTriple D fallback m p
    D φ₁ ≠ decide (φ₁ ∈ SAT) ∨ D φ₂ ≠ decide (φ₂ ∈ SAT) ∨ D φ₃ ≠ decide (φ₃ ∈ SAT) := by
  simp only [witCheck, Bool.and_eq_true] at hw
  simp only [extractTriple, hw.1, ite_true]
  exact extractTripleBody_defeats D hw.2

private theorem extractTriple_mem_pinBound (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m : ℕ}
    {p : CNF ℕ × List Bool} (hw : witCheck D m p = true) :
    let (φ₁, φ₂, φ₃) := extractTriple D fallback m p
    (encCNF φ₁).length ≤ pinBound m ∧ (encCNF φ₂).length ≤ pinBound m ∧
      (encCNF φ₃).length ≤ pinBound m := by
  simp only [witCheck, Bool.and_eq_true, beq_iff_eq] at hw
  have hm := hw.1
  simp only [extractTriple, beq_iff_eq, hm, ite_true]
  obtain ⟨_, b1, _, b2, _, b3⟩ := extractTripleBody_lengths D p
  rw [hm] at b1 b2 b3
  exact ⟨b1, b2, b3⟩

/-! ### Part 3: Deterministic self-reduction walk -/

private def detWalkStep (D : CNF ℕ → Bool) (φ : CNF ℕ) (α : List Bool) (_ : ℕ) : List Bool :=
  α ++ [D (pinCNF φ (α ++ [true]))]

private def detWalk (D : CNF ℕ → Bool) (φ : CNF ℕ) : List Bool :=
  (List.range φ.distinctVars.length).foldl (detWalkStep D φ) []

private theorem length_foldl_detWalkStep (D : CNF ℕ → Bool) (φ : CNF ℕ) (k : ℕ) :
    ((List.range k).foldl (detWalkStep D φ) []).length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, detWalkStep,
      List.length_append, List.length_singleton, ih]

private theorem take_foldl_detWalkStep (D : CNF ℕ → Bool) (φ : CNF ℕ) {i k : ℕ} (hik : i ≤ k) :
    ((List.range k).foldl (detWalkStep D φ) []).take i =
      (List.range i).foldl (detWalkStep D φ) [] := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · rw [List.take_of_length_le (le_of_eq (length_foldl_detWalkStep D φ (k + 1)))]
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, detWalkStep,
        List.take_append_of_le_length (by
          rw [length_foldl_detWalkStep]
          omega)]
      exact ih (by omega)

private theorem length_detWalk (D : CNF ℕ → Bool) (φ : CNF ℕ) :
    (detWalk D φ).length = φ.distinctVars.length :=
  length_foldl_detWalkStep D φ φ.distinctVars.length

private theorem take_succ_detWalk (D : CNF ℕ → Bool) (φ : CNF ℕ) {i : ℕ}
    (hi : i < φ.distinctVars.length) :
    (detWalk D φ).take (i + 1) =
      (detWalk D φ).take i ++ [D (pinCNF φ ((detWalk D φ).take i ++ [true]))] := by
  rw [detWalk, take_foldl_detWalkStep D φ (by omega), take_foldl_detWalkStep D φ (by omega),
    List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, detWalkStep]

private theorem detWalk_branch_or_leaf_true (D : CNF ℕ → Bool) (φ : CNF ℕ) (hD0 : D φ = true) :
    (∃ i < φ.distinctVars.length,
      let α := (detWalk D φ).take i
      D (pinCNF φ α) = true ∧ D (pinCNF φ (α ++ [false])) = false ∧
        D (pinCNF φ (α ++ [true])) = false) ∨
    D (pinCNF φ (detWalk D φ)) = true := by
  by_cases hbr : ∃ i < φ.distinctVars.length,
      let α := (detWalk D φ).take i
      D (pinCNF φ α) = true ∧ D (pinCNF φ (α ++ [false])) = false ∧
        D (pinCNF φ (α ++ [true])) = false
  · exact Or.inl hbr
  · right
    have hstep : ∀ k ≤ φ.distinctVars.length, D (pinCNF φ ((detWalk D φ).take k)) = true := by
      intro k hk
      induction k with
      | zero => simpa only [List.take_zero, pinCNF_nil] using hD0
      | succ k ih =>
        have hk' := ih (by omega)
        rw [take_succ_detWalk D φ (by omega)]
        cases ht : D (pinCNF φ ((detWalk D φ).take k ++ [true]))
        · cases hf : D (pinCNF φ ((detWalk D φ).take k ++ [false]))
          · exact absurd ⟨k, by omega, hk', hf, ht⟩ hbr
          · rfl
        · exact ht
    have hfull := hstep φ.distinctVars.length le_rfl
    rwa [List.take_of_length_le (le_of_eq (length_detWalk D φ))] at hfull

open scoped Classical in
private theorem exists_witCheckBody_of_err (D : CNF ℕ → Bool) {ψ : CNF ℕ}
    (herr : D ψ ≠ decide (ψ ∈ SAT)) :
    ∃ α : List Bool, α.length ≤ ψ.distinctVars.length ∧ witCheckBody D (ψ, α) = true := by
  cases hD : D ψ
  · have hsat : ψ ∈ SAT := by
      by_contra hnsat
      exact herr (by simp [hD, hnsat])
    obtain ⟨σ, hσ⟩ := hsat
    refine ⟨ψ.distinctVars.map σ, by simp, ?_⟩
    have hev : pinEval (ψ, ψ.distinctVars.map σ) = true := by
      rw [pinEval]
      have hcongr : ∀ v ∈ ψ.vars, pinAssign ψ (ψ.distinctVars.map σ) v = σ v := by
        intro v hv
        have hdv : v ∈ ψ.distinctVars := CNF.mem_distinctVars.2 hv
        have hi : ψ.distinctVars.idxOf v < ψ.distinctVars.length := List.idxOf_lt_length_iff.2 hdv
        rw [pinAssign, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
          List.getElem_map, List.getElem_idxOf hi]
      rw [CNF.eval_congr hcongr, hσ]
    simp [witCheckBody, hD, hev]
  · have hnsat : ψ ∉ SAT := by
      intro hsat
      exact herr (by simp [hD, hsat])
    rcases detWalk_branch_or_leaf_true D ψ hD with ⟨i, hi, h0, hf, ht⟩ | hleaf
    · refine ⟨(detWalk D ψ).take i, ?_, ?_⟩
      · rw [List.length_take, length_detWalk]
        exact Nat.min_le_right _ _
      · have hlen : ((detWalk D ψ).take i).length = i := by
          rw [List.length_take, length_detWalk]
          exact Nat.min_eq_left hi.le
        simp [witCheckBody, hlen, hi, h0, hf, ht]
    · refine ⟨detWalk D ψ, (length_detWalk D ψ).le, ?_⟩
      have hev : pinEval (ψ, detWalk D ψ) = false := by
        cases h : pinEval (ψ, detWalk D ψ)
        · rfl
        · exact absurd ⟨pinAssign ψ (detWalk D ψ), h⟩ hnsat
      simp [witCheckBody, length_detWalk, hleaf, hev]

open scoped Classical in
private theorem exists_witCheck_of_err (D : CNF ℕ → Bool) {m : ℕ} {ψ : CNF ℕ}
    (hm : (encCNF ψ).length = m) (herr : D ψ ≠ decide (ψ ∈ SAT)) :
    ∃ α : List Bool, α.length ≤ m ∧ witCheck D m (ψ, α) = true := by
  have hdv_le : ψ.distinctVars.length ≤ m := hm ▸ length_distinctVars_le_encCNF ψ
  obtain ⟨α, hα, hw⟩ := exists_witCheckBody_of_err D herr
  exact ⟨α, hα.trans hdv_le, by simp [witCheck, hm, hw]⟩

/-! ### Part 4: Padding a formula to encoded length at least `m` -/

private def padToLen (m : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  SAT.pad φ (List.replicate m false)

private theorem length_encCNF_padToLen_eq (m : ℕ) (φ : CNF ℕ) :
    (encCNF (padToLen m φ)).length = 24 * m + 55 + (encCNF φ).length := by
  let v : ℕ := ofBits (List.replicate m false ++ [true])
  have hbits : v.bits = List.replicate m false ++ [true] := by
    dsimp only [v]
    rw [bits_ofBits, List.rdropWhile_concat_neg _ _ _ (by decide)]
  have hnat : (encNat v).length = m + 1 := by
    simp [encNat_apply, hbits]
  rw [padToLen, SAT.pad, SAT.padClause]
  simp only [encCNF, length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, length_encProd, encBool_apply]
  rw [show (encNat (ofBits (List.replicate m false ++ [true]))).length = m + 1 from hnat]
  ring

private theorem le_length_encCNF_padToLen (m : ℕ) (φ : CNF ℕ) :
    m ≤ (encCNF (padToLen m φ)).length := by
  rw [length_encCNF_padToLen_eq]
  omega

private theorem eval_padToLen (σ : ℕ → Bool) (m : ℕ) (φ : CNF ℕ) :
    (padToLen m φ).eval σ = φ.eval σ :=
  SAT.eval_pad σ φ (List.replicate m false)

private theorem padToLen_mem_SAT_iff (m : ℕ) (φ : CNF ℕ) :
    padToLen m φ ∈ SAT ↔ φ ∈ SAT :=
  SAT.satisfiable_pad φ (List.replicate m false)

@[local fun_prop]
private theorem computableInPolyTime_padToLen {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {φ : γ → CNF ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => padToLen (m x) (φ x)) encIn encCNF := by
  have _ := SAT.computableInPolyTime_pad
  polytime [padToLen]

/-! ### Part 5: Deterministic poly-time `SAT` and `PSAT` triple defeaters -/

private theorem computableInPolyTime_witCheckBody {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → CNF ℕ → Bool}
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => witCheckBody (D x) (p x)) encIn encBool := by
  have _ := SAT.computableInPolyTime_distinctVars
  have _ := hD.comp (g := fun x => (x, (p x).1)) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 (p x).2)) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 ((p x).2 ++ [false]))) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 ((p x).2 ++ [true]))) (by polytime)
  polytime [witCheckBody]

private theorem computableInPolyTime_witCheck {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → CNF ℕ → Bool}
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => witCheck (D x) (m x) (p x)) encIn encBool := by
  have _ := computableInPolyTime_witCheckBody hD hp
  polytime [witCheck]

private theorem computableInPolyTime_extractTripleBody {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → CNF ℕ → Bool}
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => extractTripleBody (D x) (p x))
      encIn (encProd encCNF (encProd encCNF encCNF)) := by
  have _ := SAT.computableInPolyTime_distinctVars
  have _ : ComputableInPolyTime (fun x => D x (p x).1) encIn encBool :=
    hD.comp (g := fun x => (x, (p x).1)) (by polytime)
  have _ : ComputableInPolyTime (fun x => D x (pinCNF (p x).1 (p x).2)) encIn encBool :=
    hD.comp (g := fun x => (x, pinCNF (p x).1 (p x).2)) (by polytime)
  have hcond1 : ComputableInPolyTime
      (fun x => !D x (p x).1 && ((p x).2.length == (p x).1.distinctVars.length) &&
        pinEval ((p x).1, (p x).2)) encIn encBool := by polytime
  have hcond2 : ComputableInPolyTime
      (fun x => ((p x).2.length == (p x).1.distinctVars.length) &&
        D x (pinCNF (p x).1 (p x).2) && !pinEval ((p x).1, (p x).2)) encIn encBool := by polytime
  dsimp only [extractTripleBody]
  exact hcond1.ite (by polytime) (hcond2.ite (by polytime) (by polytime))

private theorem computableInPolyTime_extractTriple {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → CNF ℕ → Bool}
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {fb : γ → CNF ℕ} (hfb : ComputableInPolyTime fb encIn encCNF)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => extractTriple (D x) (fb x) (m x) (p x))
      encIn (encProd encCNF (encProd encCNF encCNF)) := by
  have _ := computableInPolyTime_extractTripleBody hD hp
  have hcond0 : ComputableInPolyTime (fun x => (encCNF (p x).1).length == m x) encIn encBool := by
    polytime
  dsimp only [extractTriple]
  exact hcond0.ite (by polytime) (by polytime)

private theorem computableInPolyTime_detWalk (D : CNF ℕ → Bool)
    (hD : ComputableInPolyTime D encCNF encBool) {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => detWalk D (φ x)) encIn encBits := by
  have _ := SAT.computableInPolyTime_distinctVars
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary) (encB := encBits) (encP := encCNF)
    (par := φ) (list := fun x => List.range (φ x).distinctVars.length)
    (init := fun _ => []) (step := detWalkStep D) hφ (by polytime)
    (ComputableInPolyTime.const []) (by polytime [detWalkStep]) (growth := fun _ => 1) (.const 1)
    (fun _ α _ _ => by simp [detWalkStep])

open scoped Classical in
private theorem frequently_exists_err_of_SAT_notMem_P (hSAT : SAT ∉ P encCNF)
    (D : CNF ℕ → Bool) (hD : ComputableInPolyTime D encCNF encBool) :
    ∃ᶠ m in atTop, ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT) := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨M, hM⟩ := hnot
  have hlarge : ∀ ψ : CNF ℕ, M ≤ (encCNF ψ).length → D ψ = decide (ψ ∈ SAT) := by
    intro ψ hlen
    by_contra herr
    exact hM (encCNF ψ).length hlen ⟨ψ, rfl, herr⟩
  let allShort : List (List Bool) :=
    (List.range M).flatMap Cslib.BitString.enumList
  let errWords : List (List Bool) :=
    allShort.filter fun w =>
      let ψ := cnfDecoder.decode w
      decide (encCNF ψ = w ∧ D ψ ≠ decide (ψ ∈ SAT))
  let D' (ψ : CNF ℕ) : Bool := if decide (encCNF ψ ∈ errWords) then !D ψ else D ψ
  have hmem_short : ∀ w : List Bool, w.length < M → w ∈ allShort := by
    intro w hw
    refine List.mem_flatMap.2 ⟨w.length, List.mem_range.2 hw, ?_⟩
    exact Cslib.BitString.mem_enumList.2 rfl
  have hD'_poly : ComputableInPolyTime D' encCNF encBool := by
    have henc : ComputableInPolyTime (fun ψ : CNF ℕ => encCNF ψ) encCNF encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have htest : ComputableInPolyTime (fun ψ : CNF ℕ => decide (encCNF ψ ∈ errWords))
        encCNF encBool :=
      ComputableInPolyTime.decide_mem (ComputableInPolyTime.const errWords) henc
    exact htest.ite (ComputableInPolyTime.bool_not.comp hD) hD
  have hD'_dec : ∀ ψ : CNF ℕ, ψ ∈ SAT ↔ D' ψ = true := by
    intro ψ
    by_cases hlt : (encCNF ψ).length < M
    · have hiff : encCNF ψ ∈ errWords ↔ D ψ ≠ decide (ψ ∈ SAT) := by
        simp only [errWords, List.mem_filter, decide_eq_true_eq, cnfDecoder.decode_enc,
          true_and, and_iff_right_iff_imp]
        intro _
        exact hmem_short (encCNF ψ) hlt
      dsimp only [D']
      by_cases herr : D ψ ≠ decide (ψ ∈ SAT)
      · have hmem : encCNF ψ ∈ errWords := hiff.2 herr
        simp only [hmem, decide_true, ite_true]
        cases hsat : decide (ψ ∈ SAT)
        · have hdt : D ψ = true := by cases h : D ψ <;> simp_all
          simp_all
        · have hdf : D ψ = false := by cases h : D ψ <;> simp_all
          simp_all
      · push Not at herr
        have hmem : encCNF ψ ∉ errWords := fun h => absurd (hiff.1 h) (not_not.2 herr)
        simp only [hmem, decide_false, Bool.false_eq_true, ite_false, herr, decide_eq_true_eq]
    · have hnotmem : encCNF ψ ∉ errWords := by
        intro hm
        rw [List.mem_filter] at hm
        obtain ⟨k, hk, hw⟩ := List.mem_flatMap.1 hm.1
        rw [List.mem_range] at hk
        rw [Cslib.BitString.mem_enumList] at hw
        omega
      dsimp only [D']
      simp only [hnotmem, decide_false, Bool.false_eq_true, ite_false,
        hlarge ψ (Nat.le_of_not_lt hlt), decide_eq_true_eq]
  exact hSAT ⟨D', hD'_poly, hD'_dec⟩

private def findWalkBranch (D : CNF ℕ → Bool) (φ : CNF ℕ) : Option ℕ :=
  let β := detWalk D φ
  (List.range φ.distinctVars.length).find? fun i =>
    let α := β.take i
    D (pinCNF φ α) && !D (pinCNF φ (α ++ [false])) && !D (pinCNF φ (α ++ [true]))

private def gstsDirectRefute (D : CNF ℕ → Bool) (φ : CNF ℕ) :
    Option (CNF ℕ × (CNF ℕ × CNF ℕ)) :=
  let β := detWalk D φ
  if !D φ then some (φ, φ, φ)
  else
    match findWalkBranch D φ with
    | some i =>
      let α := β.take i
      some (pinCNF φ α, pinCNF φ (α ++ [false]), pinCNF φ (α ++ [true]))
    | none =>
      if !pinEval (φ, β) then some (pinCNF φ β, pinCNF φ β, pinCNF φ β)
      else none

private theorem computableInPolyTime_findWalkBranch {γ : Type} {encIn : γ ↪ List Bool}
    (D : CNF ℕ → Bool) (hD : ComputableInPolyTime D encCNF encBool)
    {φ : γ → CNF ℕ} (hφ : ComputableInPolyTime φ encIn encCNF)
    (hβ : ComputableInPolyTime (fun x => detWalk D (φ x)) encIn encBits) :
    ComputableInPolyTime (fun x => findWalkBranch D (φ x)) encIn (encOption encUnary) := by
  have _ := SAT.computableInPolyTime_distinctVars
  refine ComputableInPolyTime.findWithInput (by polytime) ?_
  have _ := hφ.comp (ComputableInPolyTime.fst encIn encUnary)
  have _ := hβ.comp (ComputableInPolyTime.fst encIn encUnary)
  polytime

private theorem computableInPolyTime_gstsDirectRefute {γ : Type} {encIn : γ ↪ List Bool}
    (D : CNF ℕ → Bool) (hD : ComputableInPolyTime D encCNF encBool)
    {φ : γ → CNF ℕ} (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => gstsDirectRefute D (φ x)) encIn
      (encOption (encProd encCNF (encProd encCNF encCNF))) := by
  have hβ := computableInPolyTime_detWalk D hD hφ
  have hfind := computableInPolyTime_findWalkBranch D hD hφ hβ
  let encT := encProd encCNF (encProd encCNF encCNF)
  have _ := hφ.comp (ComputableInPolyTime.fst encIn encUnary)
  have _ := hβ.comp (ComputableInPolyTime.fst encIn encUnary)
  have h0 : ComputableInPolyTime (fun x => some (φ x, φ x, φ x)) encIn (encOption encT) := by
    polytime
  have h1 : ComputableInPolyTime (fun x => if !pinEval (φ x, detWalk D (φ x)) then
      some (pinCNF (φ x) (detWalk D (φ x)), pinCNF (φ x) (detWalk D (φ x)),
        pinCNF (φ x) (detWalk D (φ x))) else none) encIn (encOption encT) := by polytime
  have h2 : ComputableInPolyTime (fun q : γ × ℕ =>
      some (pinCNF (φ q.1) ((detWalk D (φ q.1)).take q.2),
        pinCNF (φ q.1) ((detWalk D (φ q.1)).take q.2 ++ [false]),
        pinCNF (φ q.1) ((detWalk D (φ q.1)).take q.2 ++ [true])))
      (encProd encIn encUnary) (encOption encT) := by polytime
  refine ((by polytime : ComputableInPolyTime (fun x => !D (φ x)) encIn encBool).ite h0
    (hfind.optionElimWithInput
      (body := fun x i => some (pinCNF (φ x) ((detWalk D (φ x)).take i),
        pinCNF (φ x) ((detWalk D (φ x)).take i ++ [false]),
        pinCNF (φ x) ((detWalk D (φ x)).take i ++ [true])))
      h1 h2)).of_enc_eq fun x => ?_
  dsimp only [gstsDirectRefute]
  cases findWalkBranch D (φ x) <;> rfl

private theorem gstsDirectRefute_lengths {D : CNF ℕ → Bool} {φ φ₁ φ₂ φ₃ : CNF ℕ} {m B : ℕ}
    (hdir : gstsDirectRefute D φ = some (φ₁, φ₂, φ₃))
    (hm : m ≤ (encCNF φ).length) (hB : (encCNF φ).length ≤ B) :
    m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ pinBound B ∧
    m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ pinBound B ∧
    m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ pinBound B := by
  have hpin : ∀ β, m ≤ (encCNF (pinCNF φ β)).length ∧
      (encCNF (pinCNF φ β)).length ≤ pinBound B := fun β =>
    let ⟨a, b⟩ := length_encCNF_pinCNF_bounds φ β
    ⟨hm.trans a, b.trans (pinBound_mono hB)⟩
  dsimp only [gstsDirectRefute] at hdir
  split at hdir
  · cases hdir
    exact ⟨hm, hB.trans (le_pinBound B), hm, hB.trans (le_pinBound B), hm, hB.trans (le_pinBound B)⟩
  · cases hfind : findWalkBranch D φ with
    | some i =>
      rw [hfind] at hdir
      cases hdir
      exact ⟨(hpin _).1, (hpin _).2, (hpin _).1, (hpin _).2, (hpin _).1, (hpin _).2⟩
    | none =>
      rw [hfind] at hdir
      dsimp only at hdir
      split at hdir
      · cases hdir
        exact ⟨(hpin _).1, (hpin _).2, (hpin _).1, (hpin _).2, (hpin _).1, (hpin _).2⟩
      · cases hdir

open scoped Classical in
private theorem gstsDirectRefute_defeats {D : CNF ℕ → Bool} {φ φ₁ φ₂ φ₃ : CNF ℕ}
    (hdir : gstsDirectRefute D φ = some (φ₁, φ₂, φ₃)) (hsat : φ ∈ SAT) :
    D φ₁ ≠ decide (φ₁ ∈ SAT) ∨ D φ₂ ≠ decide (φ₂ ∈ SAT) ∨ D φ₃ ≠ decide (φ₃ ∈ SAT) := by
  dsimp only [gstsDirectRefute] at hdir
  split at hdir
  · rename_i hD
    cases hdir
    exact .inl (by simp_all)
  · rename_i hD
    have hDT : D φ = true := Bool.eq_true_of_not_eq_false (by simpa using hD)
    cases hfind : findWalkBranch D φ with
    | some i =>
      rw [hfind] at hdir
      cases hdir
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      rcases hpred with ⟨⟨h0, hf⟩, ht⟩
      by_cases hsat' : pinCNF φ ((detWalk D φ).take i) ∈ SAT
      · rcases (pinCNF_mem_SAT_iff_or φ ((detWalk D φ).take i)).1 hsat' with hsf | hst
        · exact .inr (.inl (by simp [hf, hsf]))
        · exact .inr (.inr (by simp [ht, hst]))
      · exact .inl (by simp [h0, hsat'])
    | none =>
      rw [hfind] at hdir
      dsimp only at hdir
      split at hdir
      · rename_i hev
        cases hdir
        have hleaf : D (pinCNF φ (detWalk D φ)) = true :=
          (detWalk_branch_or_leaf_true D φ hDT).resolve_left fun ⟨i, hi, h0, hf, ht⟩ => by
            have hnone := List.find?_eq_none.1 hfind i (List.mem_range.2 hi)
            simp [h0, hf, ht] at hnone
        have hnsat : pinCNF φ (detWalk D φ) ∉ SAT := by
          rw [pinCNF_mem_SAT_iff_pinEval (le_of_eq (length_detWalk D φ).symm)]
          simpa using hev
        exact .inl (by simp [hleaf, hnsat])
      · cases hdir

private theorem gstsDirectRefute_none {D : CNF ℕ → Bool} {φ : CNF ℕ}
    (hdir : gstsDirectRefute D φ = none) :
    pinEval (φ, detWalk D φ) = true := by
  dsimp only [gstsDirectRefute] at hdir
  split at hdir
  · cases hdir
  · cases hfind : findWalkBranch D φ with
    | some i =>
      rw [hfind] at hdir
      cases hdir
    | none =>
      rw [hfind] at hdir
      dsimp only at hdir
      split at hdir
      · cases hdir
      · rename_i hev
        simpa using hev

open scoped Classical in
private theorem gsts_levin_driver {β : Type} {encOut : β ↪ List Bool}
    (R : NPRelation encUnary) (D : CNF ℕ → Bool) (hD : ComputableInPolyTime D encCNF encBool)
    (lift : CNF ℕ × (CNF ℕ × CNF ℕ) → β)
    (hlift : ComputableInPolyTime lift (encProd encCNF (encProd encCNF encCNF)) encOut)
    (leaf : ℕ → CNF ℕ → List Bool → β)
    (hleaf : ComputableInPolyTime (fun q : (ℕ × CNF ℕ) × List Bool => leaf q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encCNF) encBits) encOut) :
    ∃ (G : ℕ → β) (P : Polynomial ℕ),
      ComputableInPolyTime G encUnary encOut ∧
      (∀ m, (∃ φ₁ φ₂ φ₃ : CNF ℕ,
          m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ pinBound (P.eval m) ∧
          m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ pinBound (P.eval m) ∧
          m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ pinBound (P.eval m) ∧
          G m = lift (φ₁, φ₂, φ₃)) ∨
        (∃ fb w, m ≤ (encCNF fb).length ∧ (encCNF fb).length ≤ P.eval m ∧
          G m = leaf m fb w)) ∧
      (∀ m, m ∈ R.language →
        (∃ φ₁ φ₂ φ₃ : CNF ℕ, G m = lift (φ₁, φ₂, φ₃) ∧
          (D φ₁ ≠ decide (φ₁ ∈ SAT) ∨ D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
            D φ₃ ≠ decide (φ₃ ∈ SAT))) ∨
        (∃ fb w, R.IsWitness m w ∧ G m = leaf m fb w)) := by
  obtain ⟨red⟩ := CookLevin.SAT_levinHard encUnary R
  let F₀ (m : ℕ) : CNF ℕ := red.toFun m
  let F (m : ℕ) : CNF ℕ := padToLen m (F₀ m)
  let certOf (m : ℕ) : List Bool :=
    SAT.padCertificate (F₀ m) ((F₀ m).vars.map (pinAssign (F m) (detWalk D (F m))))
  let G (m : ℕ) : β := match gstsDirectRefute D (F m) with
    | some t => lift t
    | none => leaf m (F m) (red.backwardWitness (m, certOf m))
  have hF₀ : ComputableInPolyTime F₀ encUnary encCNF := red.computableInPolyTime_toFun
  have hF : ComputableInPolyTime F encUnary encCNF := by polytime [F]
  have hβ := computableInPolyTime_detWalk D hD hF
  have hcertOf : ComputableInPolyTime certOf encUnary encBits := by
    have _ := SAT.computableInPolyTime_vars
    refine SAT.computableInPolyTime_padCertificate hF₀
      (ComputableInPolyTime.mapToBitsWithInput (by polytime) ?_)
    have _ := hF.comp (ComputableInPolyTime.fst encUnary encNat)
    have _ := hβ.comp (ComputableInPolyTime.fst encUnary encNat)
    polytime
  have hG_poly : ComputableInPolyTime G encUnary encOut := by
    have hbw := red.computableInPolyTime_backwardWitness.comp
      (ComputableInPolyTime.id'.prod hcertOf)
    have hnone : ComputableInPolyTime (fun m => leaf m (F m) (red.backwardWitness (m, certOf m)))
        encUnary encOut := hleaf.comp ((ComputableInPolyTime.id'.prod hF).prod hbw)
    have hsome : ComputableInPolyTime (fun q : ℕ × (CNF ℕ × (CNF ℕ × CNF ℕ)) => lift q.2)
        (encProd encUnary (encProd encCNF (encProd encCNF encCNF))) encOut :=
      hlift.comp (ComputableInPolyTime.snd _ _)
    refine ((computableInPolyTime_gstsDirectRefute D hD hF).optionElimWithInput
      (body := fun _ t => lift t) hnone hsome).of_enc_eq fun m => ?_
    dsimp only [G]
    cases gstsDirectRefute D (F m) <;> rfl
  obtain ⟨P, hP⟩ := hF.exists_polynomial_eval_length_le Polynomial.X
  have hF_le : ∀ m, (encCNF (F m)).length ≤ P.eval m := fun m => by
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hP m
  refine ⟨G, P, hG_poly, fun m => ?_, fun m hm_R => ?_⟩
  · have hloF : m ≤ (encCNF (F m)).length := le_length_encCNF_padToLen m (F₀ m)
    cases hdir : gstsDirectRefute D (F m) with
    | some t =>
      obtain ⟨a1, b1, a2, b2, a3, b3⟩ := gstsDirectRefute_lengths hdir hloF (hF_le m)
      exact .inl ⟨t.1, t.2.1, t.2.2, a1, b1, a2, b2, a3, b3, by simp [G, hdir]⟩
    | none => exact .inr ⟨F m, red.backwardWitness (m, certOf m), hloF, hF_le m, by simp [G, hdir]⟩
  · have hF_sat : F m ∈ SAT := (padToLen_mem_SAT_iff m (F₀ m)).2
      (SAT.language_npRelation ▸ (red.mem_language_iff m).1 hm_R)
    cases hdir : gstsDirectRefute D (F m) with
    | some t =>
      exact .inl ⟨t.1, t.2.1, t.2.2, by simp [G, hdir], gstsDirectRefute_defeats hdir hF_sat⟩
    | none =>
      have hev : (F₀ m).eval (pinAssign (F m) (detWalk D (F m))) = true := by
        rw [← eval_padToLen _ m (F₀ m)]
        exact gstsDirectRefute_none hdir
      exact .inr ⟨F m, red.backwardWitness (m, certOf m),
        red.isWitness_backwardWitness m (certOf m) (SAT.isWitness_padCertificate hev),
        by simp [G, hdir]⟩

open scoped Classical in
private theorem gsts_polyTime_triple_sat_defeater (hSAT : SAT ∉ P encCNF)
    (D : CNF ℕ → Bool) (hD : ComputableInPolyTime D encCNF encBool) :
    ∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
      ComputableInPolyTime G encUnary (encProd encCNF (encProd encCNF encCNF)) ∧
      (∀ m, let (φ₁, φ₂, φ₃) := G m
        m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ s.eval m ∧
        m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ s.eval m ∧
        m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ s.eval m) ∧
      (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
        let (φ₁, φ₂, φ₃) := G m
        D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
        D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
        D φ₃ ≠ decide (φ₃ ∈ SAT)) ∧
      ∃ᶠ m in atTop,
        let (φ₁, φ₂, φ₃) := G m
        D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
        D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
        D φ₃ ≠ decide (φ₃ ∈ SAT) := by
  let R : NPRelation encUnary :=
    { certLength := Polynomial.C 3 * Polynomial.X
      verifier := fun p => witCheck D p.1 (decodeWit p.1 p.2)
      computableInPolyTime_verifier := computableInPolyTime_witCheck
        (hD.comp (ComputableInPolyTime.snd _ _)) (by polytime) (by polytime) }
  have hleaf : ComputableInPolyTime
      (fun q : (ℕ × CNF ℕ) × List Bool => extractTriple D q.1.2 q.1.1 (decodeWit q.1.1 q.2))
      (encProd (encProd encUnary encCNF) encBits)
      (encProd encCNF (encProd encCNF encCNF)) :=
    computableInPolyTime_extractTriple (D := fun _ => D)
      (hD.comp (ComputableInPolyTime.snd _ _)) (by polytime) (by polytime) (by polytime)
  obtain ⟨G, P, hG_poly, hlen, htr⟩ := gsts_levin_driver R D hD id ComputableInPolyTime.id'
    (fun m fb w => extractTriple D fb m (decodeWit m w)) hleaf
  let s : Polynomial ℕ := pinBoundPoly.comp P
  have hG_transfer : ∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
      let (φ₁, φ₂, φ₃) := G m
      D φ₁ ≠ decide (φ₁ ∈ SAT) ∨ D φ₂ ≠ decide (φ₂ ∈ SAT) ∨ D φ₃ ≠ decide (φ₃ ∈ SAT) := by
    intro m ⟨ψ, hψlen, hψerr⟩
    obtain ⟨α, hαlen, hwit⟩ := exists_witCheck_of_err D hψlen hψerr
    have hm_R : m ∈ R.language := by
      refine ⟨encodeWit m ψ α, ?_, ?_⟩
      · simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          encUnary_apply, List.length_replicate]
        exact length_encodeWit hψlen hαlen
      · have hdec := decodeWit_encodeWit_append (pad := []) hψlen hαlen
        rw [List.append_nil] at hdec
        simpa only [R, hdec] using hwit
    rcases htr m hm_R with ⟨φ₁, φ₂, φ₃, hG, hdef⟩ | ⟨fb, w, hw, hG⟩
    · rw [hG]
      exact hdef
    · rw [hG]
      exact extractTriple_defeats D fb hw.2
  refine ⟨G, s, hG_poly, fun m => ?_, hG_transfer,
    (frequently_exists_err_of_SAT_notMem_P hSAT D hD).mono hG_transfer⟩
  rw [show s.eval m = pinBound (P.eval m) by simp [s, ← pinBound_eq_eval]]
  rcases hlen m with ⟨φ₁, φ₂, φ₃, h1, h2, h3, h4, h5, h6, hG⟩ | ⟨fb, w, hlo, hhi, hG⟩
  · rw [hG]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [hG]
    exact extractTriple_lengths D fb (hlo.trans hhi) hlo hhi (decodeWit m w)

private theorem mem_PSAT_nil_iff (ψ : CNF ℕ) : (ψ, []) ∈ PSAT ↔ ψ ∈ SAT := by
  simp [PSAT, SAT, CNF.Satisfiable]

private def psatDecoder : Decoder encPSAT :=
  cnfDecoder.pair .bits

private def psatUnits (α : List Bool) : CNF ℕ :=
  SAT.units ((List.range α.length).zip α)

private def psatReduce (p : CNF ℕ × List Bool) : CNF ℕ :=
  psatUnits p.2 ++ p.1

private def psatPad (m : ℕ) (p : CNF ℕ × List Bool) : CNF ℕ :=
  padToLen m (psatReduce p)

private def psatPadBound (m : ℕ) : ℕ :=
  m * (8 * m + 11) + 25 * m + 55

private noncomputable def psatPadBoundPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 36 * Polynomial.X + Polynomial.C 55

private theorem psatPadBound_eq_eval (m : ℕ) :
    psatPadBound m = psatPadBoundPoly.eval m := by
  simp only [psatPadBound, psatPadBoundPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem mem_zip_range_iff {α : List Bool} {l : Literal ℕ} :
    l ∈ (List.range α.length).zip α ↔ ∃ (i : ℕ) (hi : i < α.length), l = (i, α[i]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < α.length := by
      simp only [List.length_zip, List.length_range, min_self] at hi
      exact hi
    exact ⟨i, hi', by simp⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simp [hi], by simp⟩

private theorem psatReduce_mem_SAT_iff (p : CNF ℕ × List Bool) :
    psatReduce p ∈ SAT ↔ p ∈ PSAT := by
  change (∃ σ : ℕ → Bool, (psatUnits p.2 ++ p.1).eval σ = true) ↔
    ∃ σ : ℕ → Bool, (∀ i (hi : i < p.2.length), σ i = p.2[i]) ∧ p.1.eval σ = true
  refine exists_congr fun σ => ?_
  rw [psatUnits, SAT.eval_units_append]
  refine and_congr ⟨fun h i hi => ?_, fun h l hl => ?_⟩ Iff.rfl
  · exact h (i, p.2[i]) (mem_zip_range_iff.2 ⟨i, hi, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_zip_range_iff.1 hl
    exact h i hi

private theorem psatPad_mem_SAT_iff (m : ℕ) (p : CNF ℕ × List Bool) :
    psatPad m p ∈ SAT ↔ p ∈ PSAT :=
  (padToLen_mem_SAT_iff m (psatReduce p)).trans (psatReduce_mem_SAT_iff p)

private theorem length_encCNF_units_le_of_le (answers : List (Literal ℕ)) (B : ℕ)
    (h : ∀ l ∈ answers, l.1 ≤ B) :
    (encCNF (SAT.units answers)).length ≤ answers.length * (8 * B + 11) := by
  induction answers with
  | nil => simp [SAT.units, encCNF]
  | cons l answers ih =>
    have h₁ : (encCNF [[l]]).length ≤ 8 * B + 11 := by
      have hv := Turing.MultiTapeTM.length_encNat_le_self l.1
      have hB := h l (List.mem_cons_self ..)
      rw [SAT.length_encCNF_unit]
      omega
    have h₂ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rw [show SAT.units (l :: answers) = [[l]] ++ SAT.units answers from rfl,
      SAT.length_encCNF_append, List.length_cons, Nat.succ_mul]
    omega

private theorem length_encCNF_psatPad_bounds {m : ℕ} {p : CNF ℕ × List Bool}
    (hp : (encPSAT p).length = m) :
    m ≤ (encCNF (psatPad m p)).length ∧ (encCNF (psatPad m p)).length ≤ psatPadBound m := by
  refine ⟨le_length_encCNF_padToLen m (psatReduce p), ?_⟩
  have hprod : (encPSAT p).length = 2 * (encCNF p.1).length + 1 + p.2.length := by
    simp [encPSAT]
  have hp1 : (encCNF p.1).length ≤ m := by omega
  have hp2 : p.2.length ≤ m := by omega
  have hunits : (encCNF (psatUnits p.2)).length ≤ m * (8 * m + 11) := by
    have h1 := length_encCNF_units_le_of_le ((List.range p.2.length).zip p.2) m fun l hl => by
      obtain ⟨i, hi, rfl⟩ := mem_zip_range_iff.1 hl
      omega
    have hlen : ((List.range p.2.length).zip p.2).length = p.2.length := by simp
    rw [hlen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hp2)
  rw [psatPad, length_encCNF_padToLen_eq, psatReduce, SAT.length_encCNF_append]
  dsimp only [psatPadBound]
  omega

@[local fun_prop]
private theorem computableInPolyTime_psatPad {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {p : γ → CNF ℕ × List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encPSAT) :
    ComputableInPolyTime (fun x => psatPad (m x) (p x)) encIn encCNF := by
  have hrng : ComputableInPolyTime (fun x => List.range (p x).2.length) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hbits : ComputableInPolyTime (fun x => (p x).2) encIn (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (by polytime)
  have hzip : ComputableInPolyTime (fun x => (List.range (p x).2.length).zip (p x).2)
      encIn (encList (encProd encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp (hrng.prod hbits)
  have hunits : ComputableInPolyTime (fun x => psatUnits (p x).2) encIn encCNF := by
    have _ := hzip
    polytime [psatUnits, SAT.units, encCNF]
  have hred : ComputableInPolyTime (fun x => psatReduce (p x)) encIn encCNF := by
    have _ := hunits
    polytime [psatReduce, encCNF]
  exact computableInPolyTime_padToLen hm hred

private abbrev decodePSATWit (m B : ℕ) (w : List Bool) : (CNF ℕ × List Bool) × List Bool :=
  decodePairWit psatDecoder m B w

private abbrev encodePSATWit (B : ℕ) (p : CNF ℕ × List Bool) (α : List Bool) : List Bool :=
  encodePairWit encPSAT B p α

@[local fun_prop]
private theorem computableInPolyTime_decodePSATWit {γ : Type} {encIn : γ ↪ List Bool}
    {m B : γ → ℕ} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime B encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodePSATWit (m x) (B x) (w x))
      encIn (encProd encPSAT encBits) :=
  computableInPolyTime_decodePairWit psatDecoder.computableInPolyTime hm hB hw

private def psatWitCheck (D' : CNF ℕ × List Bool → Bool) (m : ℕ)
    (w : (CNF ℕ × List Bool) × List Bool) : Bool :=
  let p := w.1
  let φ := psatPad m p
  let D : CNF ℕ → Bool := fun χ => D' (χ, [])
  ((encPSAT p).length == m) &&
    ((D' p != D φ) || witCheckBody D (φ, w.2))

private theorem computableInPolyTime_psatNil {γ : Type} {encIn : γ ↪ List Bool}
    {D' : γ → CNF ℕ × List Bool → Bool}
    (hD' : ComputableInPolyTime (fun q : γ × (CNF ℕ × List Bool) => D' q.1 q.2)
      (encProd encIn encPSAT) encBool) :
    ComputableInPolyTime (fun q : γ × CNF ℕ => D' q.1 (q.2, []))
      (encProd encIn encCNF) encBool :=
  hD'.comp (g := fun q : γ × CNF ℕ => (q.1, (q.2, []))) (by polytime)

@[local fun_prop]
private theorem computableInPolyTime_psatWitCheck {γ : Type} {encIn : γ ↪ List Bool}
    {D' : γ → CNF ℕ × List Bool → Bool}
    (hD' : ComputableInPolyTime (fun q : γ × (CNF ℕ × List Bool) => D' q.1 q.2)
      (encProd encIn encPSAT) encBool)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {w : γ → (CNF ℕ × List Bool) × List Bool}
    (hw : ComputableInPolyTime w encIn (encProd encPSAT encBits)) :
    ComputableInPolyTime (fun x => psatWitCheck (D' x) (m x) (w x)) encIn encBool := by
  have hD := computableInPolyTime_psatNil hD'
  have _ : ComputableInPolyTime (fun x => D' x (w x).1) encIn encBool :=
    hD'.comp (g := fun x => (x, (w x).1)) (by polytime)
  have _ : ComputableInPolyTime (fun x => psatPad (m x) (w x).1) encIn encCNF := by polytime
  have _ := @computableInPolyTime_witCheckBody γ encIn (fun x χ => D' x (χ, [])) hD
    (fun x => (psatPad (m x) (w x).1, (w x).2)) (by polytime)
  have _ := hD.comp (g := fun x => (x, psatPad (m x) (w x).1)) (by polytime)
  polytime [psatWitCheck]

open scoped Classical in
private theorem exists_psatWitCheck_of_err (D' : CNF ℕ × List Bool → Bool) {m : ℕ}
    {p : CNF ℕ × List Bool} (hp : (encPSAT p).length = m) (herr : D' p ≠ decide (p ∈ PSAT)) :
    ∃ α : List Bool, α.length ≤ psatPadBound m ∧ psatWitCheck D' m (p, α) = true := by
  let D : CNF ℕ → Bool := fun χ => D' (χ, [])
  let φ := psatPad m p
  have hlen : ((encPSAT p).length == m) = true := beq_iff_eq.2 hp
  by_cases hdiff : D' p ≠ D φ
  · refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [psatWitCheck, hlen, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact Or.inl hdiff
  · have herrφ : D φ ≠ decide (φ ∈ SAT) := by
      simpa only [not_ne_iff.1 hdiff, psatPad_mem_SAT_iff m p, φ] using herr
    obtain ⟨α, hαlen, hw⟩ := exists_witCheckBody_of_err D herrφ
    refine ⟨α, hαlen.trans ((length_distinctVars_le_encCNF _).trans
      (length_encCNF_psatPad_bounds hp).2), ?_⟩
    simp only [psatWitCheck, hlen, Bool.true_and, Bool.or_eq_true]
    exact Or.inr hw

private def extractPSATTriple (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ) (m : ℕ)
    (w : (CNF ℕ × List Bool) × List Bool) :
    (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)) :=
  let p := w.1
  let φ := psatPad m p
  let D : CNF ℕ → Bool := fun χ => D' (χ, [])
  if (encPSAT p).length == m then
    if D' p != D φ then
      (p, ((φ, []), (φ, [])))
    else
      let (a, b, c) := extractTripleBody D (φ, w.2)
      ((a, []), ((b, []), (c, [])))
  else
    ((fallback, []), ((fallback, []), (fallback, [])))

@[local fun_prop]
private theorem computableInPolyTime_extractPSATTriple {γ : Type} {encIn : γ ↪ List Bool}
    {D' : γ → CNF ℕ × List Bool → Bool}
    (hD' : ComputableInPolyTime (fun q : γ × (CNF ℕ × List Bool) => D' q.1 q.2)
      (encProd encIn encPSAT) encBool)
    {fb : γ → CNF ℕ} (hfb : ComputableInPolyTime fb encIn encCNF)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {w : γ → (CNF ℕ × List Bool) × List Bool}
    (hw : ComputableInPolyTime w encIn (encProd encPSAT encBits)) :
    ComputableInPolyTime (fun x => extractPSATTriple (D' x) (fb x) (m x) (w x))
      encIn (encProd encPSAT (encProd encPSAT encPSAT)) := by
  have hD := computableInPolyTime_psatNil hD'
  have hD'w : ComputableInPolyTime (fun x => D' x (w x).1) encIn encBool :=
    hD'.comp (g := fun x => (x, (w x).1)) (by polytime)
  have hDφ : ComputableInPolyTime (fun x => D' x (psatPad (m x) (w x).1, [])) encIn encBool :=
    hD.comp (g := fun x => (x, psatPad (m x) (w x).1)) (by polytime)
  have ht : ComputableInPolyTime
      (fun x => extractTripleBody (fun χ => D' x (χ, [])) (psatPad (m x) (w x).1, (w x).2))
      encIn (encProd encCNF (encProd encCNF encCNF)) :=
    computableInPolyTime_extractTripleBody hD (by polytime)
  have hcond0 : ComputableInPolyTime (fun x => (encPSAT (w x).1).length == m x)
      encIn encBool := by polytime
  have hcond1 : ComputableInPolyTime
      (fun x => D' x (w x).1 != D' x (psatPad (m x) (w x).1, [])) encIn encBool := by
    have _ := hD'w
    have _ := hDφ
    polytime
  have _ := ht
  dsimp only [extractPSATTriple]
  exact hcond0.ite (hcond1.ite (by polytime) (by polytime)) (by polytime)

private theorem length_encPSAT_nil (φ : CNF ℕ) :
    (encPSAT (φ, [])).length = 2 * (encCNF φ).length + 1 := by
  simp [encPSAT]

private theorem extractPSATTriple_lengths (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ)
    {m B : ℕ} (hpadB : psatPadBound m ≤ B) (hfb_lo : m ≤ (encCNF fallback).length)
    (hfb_hi : (encCNF fallback).length ≤ B) (w : (CNF ℕ × List Bool) × List Bool) :
    let (p₁, p₂, p₃) := extractPSATTriple D' fallback m w
    m ≤ (encPSAT p₁).length ∧ (encPSAT p₁).length ≤ 2 * pinBound B + 1 ∧
      m ≤ (encPSAT p₂).length ∧ (encPSAT p₂).length ≤ 2 * pinBound B + 1 ∧
      m ≤ (encPSAT p₃).length ∧ (encPSAT p₃).length ≤ 2 * pinBound B + 1 := by
  have hnil : ∀ {φ : CNF ℕ}, m ≤ (encCNF φ).length → (encCNF φ).length ≤ pinBound B →
      m ≤ (encPSAT (φ, [])).length ∧ (encPSAT (φ, [])).length ≤ 2 * pinBound B + 1 := by
    intro φ h1 h2
    rw [length_encPSAT_nil]
    exact ⟨by omega, by omega⟩
  have hleB := le_pinBound B
  by_cases hlen : ((encPSAT w.1).length == m) = true
  · have hm : (encPSAT w.1).length = m := beq_iff_eq.1 hlen
    obtain ⟨hloφ, hhiφ⟩ := length_encCNF_psatPad_bounds hm
    simp only [extractPSATTriple, hlen, ↓reduceIte]
    split_ifs with hdiff
    · have hφ := hnil hloφ ((hhiφ.trans hpadB).trans hleB)
      have hm_hi : m ≤ 2 * pinBound B + 1 := by
        have := hloφ.trans ((hhiφ.trans hpadB).trans hleB)
        omega
      exact ⟨hm ▸ le_rfl, hm ▸ hm_hi, hφ.1, hφ.2, hφ.1, hφ.2⟩
    · have hb := pinBound_mono (hhiφ.trans hpadB)
      obtain ⟨a1, b1, a2, b2, a3, b3⟩ :=
        extractTripleBody_lengths (fun χ => D' (χ, [])) (psatPad m w.1, w.2)
      exact ⟨(hnil (hloφ.trans a1) (b1.trans hb)).1, (hnil (hloφ.trans a1) (b1.trans hb)).2,
        (hnil (hloφ.trans a2) (b2.trans hb)).1, (hnil (hloφ.trans a2) (b2.trans hb)).2,
        (hnil (hloφ.trans a3) (b3.trans hb)).1, (hnil (hloφ.trans a3) (b3.trans hb)).2⟩
  · simp only [extractPSATTriple, hlen, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(hnil hfb_lo (hfb_hi.trans hleB)).1, (hnil hfb_lo (hfb_hi.trans hleB)).2,
      (hnil hfb_lo (hfb_hi.trans hleB)).1, (hnil hfb_lo (hfb_hi.trans hleB)).2,
      (hnil hfb_lo (hfb_hi.trans hleB)).1, (hnil hfb_lo (hfb_hi.trans hleB)).2⟩

open scoped Classical in
private theorem extractPSATTriple_defeats (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ)
    {m : ℕ} {w : (CNF ℕ × List Bool) × List Bool} (hw : psatWitCheck D' m w = true) :
    let (p₁, p₂, p₃) := extractPSATTriple D' fallback m w
    D' p₁ ≠ decide (p₁ ∈ PSAT) ∨ D' p₂ ≠ decide (p₂ ∈ PSAT) ∨ D' p₃ ≠ decide (p₃ ∈ PSAT) := by
  simp only [psatWitCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  obtain ⟨hm, hbranch⟩ := hw
  dsimp only [extractPSATTriple]
  split_ifs with hlen hdiff
  · simp only [bne_iff_ne, ne_eq] at hdiff
    by_cases hp : D' w.1 = decide (w.1 ∈ PSAT)
    · refine Or.inr (Or.inl fun heq => hdiff ?_)
      rw [hp, heq, decide_eq_decide]
      exact (psatPad_mem_SAT_iff m w.1).symm.trans (mem_PSAT_nil_iff _).symm
    · exact Or.inl hp
  · have hwit : witCheckBody (fun χ => D' (χ, [])) (psatPad m w.1, w.2) = true :=
      hbranch.resolve_left hdiff
    simpa only [mem_PSAT_nil_iff] using extractTripleBody_defeats (fun χ => D' (χ, [])) hwit
  · exact absurd (beq_iff_eq.2 hm) hlen

open scoped Classical in
/-- Deterministic polynomial-time triple `SAT` and `PSAT` defeaters (Gutfreund, Shaltiel, and
Ta-Shma, CCC 2005 / *Comput. Complexity* 2007, Theorem 3.1): assuming `SAT ∉ P encCNF`, every
polynomial-time candidate decider `D` for `SAT` (and every `D'` for `PSAT`) admits a
polynomial-time triple generator `G` (respectively `G'`) whose outputs all have encoded lengths in
`[m, s(m)]` (with `encCNF` for `SAT` and `encPSAT` for `PSAT`), defeating the candidate at every
length `m` where it errs on some instance of encoded length `m` (and hence at infinitely many
lengths `m`). -/
theorem gsts_polyTime_triple_sat_and_psat_defeater (hSAT : SAT ∉ P encCNF) :
    (∀ D : CNF ℕ → Bool, ComputableInPolyTime D encCNF encBool →
      ∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
        ComputableInPolyTime G encUnary (encProd encCNF (encProd encCNF encCNF)) ∧
        (∀ m, let (φ₁, φ₂, φ₃) := G m
          m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ s.eval m ∧
          m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ s.eval m ∧
          m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ s.eval m) ∧
        (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
          let (φ₁, φ₂, φ₃) := G m
          D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
          D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
          D φ₃ ≠ decide (φ₃ ∈ SAT)) ∧
        ∃ᶠ m in atTop,
          let (φ₁, φ₂, φ₃) := G m
          D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
          D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
          D φ₃ ≠ decide (φ₃ ∈ SAT)) ∧
    ∀ D' : CNF ℕ × List Bool → Bool, ComputableInPolyTime D' encPSAT encBool →
      ∃ (G' : ℕ → (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)))
        (s : Polynomial ℕ),
        ComputableInPolyTime G' encUnary (encProd encPSAT (encProd encPSAT encPSAT)) ∧
        (∀ m, let (p₁, p₂, p₃) := G' m
          m ≤ (encPSAT p₁).length ∧ (encPSAT p₁).length ≤ s.eval m ∧
          m ≤ (encPSAT p₂).length ∧ (encPSAT p₂).length ≤ s.eval m ∧
          m ≤ (encPSAT p₃).length ∧ (encPSAT p₃).length ≤ s.eval m) ∧
        (∀ m, (∃ p : CNF ℕ × List Bool, (encPSAT p).length = m ∧ D' p ≠ decide (p ∈ PSAT)) →
          let (p₁, p₂, p₃) := G' m
          D' p₁ ≠ decide (p₁ ∈ PSAT) ∨
          D' p₂ ≠ decide (p₂ ∈ PSAT) ∨
          D' p₃ ≠ decide (p₃ ∈ PSAT)) ∧
        ∃ᶠ m in atTop,
          let (p₁, p₂, p₃) := G' m
          D' p₁ ≠ decide (p₁ ∈ PSAT) ∨
          D' p₂ ≠ decide (p₂ ∈ PSAT) ∨
          D' p₃ ≠ decide (p₃ ∈ PSAT) := by
  refine ⟨gsts_polyTime_triple_sat_defeater hSAT, fun D' hD' => ?_⟩
  let D (ψ : CNF ℕ) : Bool := D' (ψ, [])
  have hD : ComputableInPolyTime D encCNF encBool :=
    hD'.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  have hpadB : ComputableInPolyTime psatPadBound encUnary encUnary := by polytime [psatPadBound]
  let encQ := encProd (encProd encUnary encCNF) encBits
  let R : NPRelation encUnary :=
    { certLength := Polynomial.X + Polynomial.C 2 * psatPadBoundPoly
      verifier := fun q => psatWitCheck D' q.1 (decodePSATWit q.1 (psatPadBound q.1) q.2)
      computableInPolyTime_verifier := computableInPolyTime_psatWitCheck
        (hD'.comp (ComputableInPolyTime.snd _ _)) (by polytime)
        (computableInPolyTime_decodePSATWit (by polytime)
          (hpadB.comp (ComputableInPolyTime.fst encUnary encBits)) (by polytime)) }
  have hleaf : ComputableInPolyTime (fun q : (ℕ × CNF ℕ) × List Bool =>
      extractPSATTriple D' q.1.2 q.1.1 (decodePSATWit q.1.1 (psatPadBound q.1.1) q.2))
      encQ (encProd encPSAT (encProd encPSAT encPSAT)) :=
    computableInPolyTime_extractPSATTriple (D' := fun _ => D')
      (hD'.comp (ComputableInPolyTime.snd _ _)) (by polytime) (by polytime)
      (computableInPolyTime_decodePSATWit (by polytime)
        (hpadB.comp ((ComputableInPolyTime.fst encUnary encCNF).comp
          (ComputableInPolyTime.fst _ encBits))) (by polytime))
  obtain ⟨G', P, hG'_poly, hlen, htr⟩ := gsts_levin_driver R D hD
    (fun t => ((t.1, []), ((t.2.1, []), (t.2.2, [])))) (by polytime)
    (fun m fb w => extractPSATTriple D' fb m (decodePSATWit m (psatPadBound m) w)) hleaf
  let s : Polynomial ℕ :=
    Polynomial.C 2 * (pinBoundPoly.comp (P + psatPadBoundPoly)) + Polynomial.C 1
  have hG'_transfer :
      ∀ m, (∃ p : CNF ℕ × List Bool, (encPSAT p).length = m ∧ D' p ≠ decide (p ∈ PSAT)) →
        let (p₁, p₂, p₃) := G' m
        D' p₁ ≠ decide (p₁ ∈ PSAT) ∨ D' p₂ ≠ decide (p₂ ∈ PSAT) ∨ D' p₃ ≠ decide (p₃ ∈ PSAT) := by
    intro m ⟨p, hplen, hperr⟩
    obtain ⟨α, hαlen, hwit⟩ := exists_psatWitCheck_of_err D' hplen hperr
    have hdec := decodePairWit_encodePairWit_append psatDecoder (pad := []) hplen hαlen
    rw [List.append_nil] at hdec
    have hm_R : m ∈ R.language := ⟨encodePSATWit (psatPadBound m) p α, by
      simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, encUnary_apply, List.length_replicate, ← psatPadBound_eq_eval]
      exact length_encodePairWit hplen hαlen, by simpa only [R, decodePSATWit, hdec] using hwit⟩
    rcases htr m hm_R with ⟨φ₁, φ₂, φ₃, hG, hdef⟩ | ⟨fb, w, hw, hG⟩
    · simpa only [hG, D, mem_PSAT_nil_iff] using hdef
    · exact hG ▸ extractPSATTriple_defeats D' fb hw.2
  refine ⟨G', s, hG'_poly, fun m => ?_, hG'_transfer, Filter.frequently_atTop.2 fun M => ?_⟩
  · rw [show s.eval m = 2 * pinBound (P.eval m + psatPadBound m) + 1 by
      simp only [s, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, ← pinBound_eq_eval, ← psatPadBound_eq_eval]]
    rcases hlen m with ⟨φ₁, φ₂, φ₃, a1, b1, a2, b2, a3, b3, hG⟩ | ⟨fb, w, hlo, hhi, hG⟩
    · have hb := pinBound_mono (Nat.le_add_right (P.eval m) (psatPadBound m))
      simp only [hG, length_encPSAT_nil]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact hG ▸ extractPSATTriple_lengths D' fb (Nat.le_add_left _ _)
        hlo (hhi.trans (Nat.le_add_right _ _)) _
  · obtain ⟨n, hnM, ψ, hψlen, hψerr⟩ :=
      Filter.frequently_atTop.1 (frequently_exists_err_of_SAT_notMem_P hSAT D hD) M
    exact ⟨2 * n + 1, by omega, hG'_transfer _ ⟨(ψ, []), by rw [length_encPSAT_nil, hψlen],
      by simpa only [D, mem_PSAT_nil_iff] using hψerr⟩⟩

/-! ### Part 6: Empirical acceptance estimation and Hoeffding concentration -/

private theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

private def accCount (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ) (φ : CNF ℕ) : ℕ :=
  ((univ : Finset (BitString (p.eval (encCNF φ).length))).filter fun rV =>
    V (φ, List.ofFn rV) = true).card

open scoped Classical in
private noncomputable def errCount (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (φ : CNF ℕ) : ℕ :=
  ((univ : Finset (BitString (p.eval (encCNF φ).length))).filter fun rV =>
    V (φ, List.ofFn rV) ≠ decide (φ ∈ SAT)).card

open scoped Classical in
private theorem accCount_add_errCount_of_mem_SAT (V : CNF ℕ × List Bool → Bool)
    (p : Polynomial ℕ) {φ : CNF ℕ} (hφ : φ ∈ SAT) :
    accCount V p φ + errCount V p φ = 2 ^ (p.eval (encCNF φ).length) := by
  unfold accCount errCount
  have hdec : decide (φ ∈ SAT) = true := decide_eq_true hφ
  simp only [hdec]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (BitString (p.eval (encCNF φ).length))))
    (p := fun rV => V (φ, List.ofFn rV) = true)
  simpa only [Finset.card_univ, Cslib.BitString.card, Bool.not_eq_true] using hpart

open scoped Classical in
private theorem errCount_eq_accCount_of_notMem_SAT (V : CNF ℕ × List Bool → Bool)
    (p : Polynomial ℕ) {φ : CNF ℕ} (hφ : φ ∉ SAT) :
    errCount V p φ = accCount V p φ := by
  unfold accCount errCount
  have hdec : decide (φ ∈ SAT) = false := decide_eq_false hφ
  congr 1
  ext rV
  simp [hdec]

private def estCount (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : ℕ :=
  (List.range k).countP fun j =>
    V (φ, (pool.drop (j * pmax)).take (p.eval (encCNF φ).length))

private def estV (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : Bool :=
  let c := estCount V p k pmax pool φ
  if b then decide (3 * k ≤ 4 * c) else decide (k ≤ 4 * c)

private def GoodEst (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : Prop :=
  |(estCount V p k pmax pool φ : ℝ) -
      (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length))| <
    (k : ℝ) / 16

private theorem goodEst_bounds {V : CNF ℕ × List Bool → Bool} {p : Polynomial ℕ}
    {k pmax : ℕ} {pool : List Bool} {φ : CNF ℕ} (hgood : GoodEst V p k pmax pool φ) :
    (k : ℝ) * ((accCount V p φ : ℝ) / (2 ^ (p.eval (encCNF φ).length) : ℕ)) - (k : ℝ) / 16 <
        (estCount V p k pmax pool φ : ℝ) ∧
      (estCount V p k pmax pool φ : ℝ) <
        (k : ℝ) * ((accCount V p φ : ℝ) / (2 ^ (p.eval (encCNF φ).length) : ℕ)) + (k : ℝ) / 16 := by
  have habs := abs_lt.1 hgood
  push_cast
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

open scoped Classical in
private theorem err_gt_sixth_of_goodEst_ne (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    {b : Bool} {k pmax : ℕ} (hk : 0 < k) {pool : List Bool} {φ : CNF ℕ}
    (hgood : GoodEst V p k pmax pool φ) (hne : estV V p b k pmax pool φ ≠ decide (φ ∈ SAT)) :
    2 ^ (p.eval (encCNF φ).length) < 6 * errCount V p φ := by
  set D : ℕ := 2 ^ (p.eval (encCNF φ).length)
  have hDpos : (0 : ℝ) < D := by positivity
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set c : ℕ := estCount V p k pmax pool φ
  set a : ℕ := accCount V p φ
  obtain ⟨hlo, hhi⟩ := goodEst_bounds hgood
  suffices (D : ℝ) < 6 * (errCount V p φ : ℝ) by exact_mod_cast this
  by_cases hsat : φ ∈ SAT
  · have hsum : (a : ℝ) + (errCount V p φ : ℝ) = D := by
      exact_mod_cast accCount_add_errCount_of_mem_SAT V p hsat
    have hlt : 4 * c < 3 * k := by
      have hestF : estV V p b k pmax pool φ = false := by
        cases h : estV V p b k pmax pool φ <;> simp_all
      dsimp only [estV] at hestF
      split_ifs at hestF <;> simp only [decide_eq_false_iff_not, not_le] at hestF <;> omega
    have h2 : 4 * ((a : ℝ) / D) < 13 / 4 := (mul_lt_mul_iff_right₀ hkpos).1 (by
      dsimp only [D, c, a] at *
      cast_linarith [hlt])
    have h3 : 4 * (a : ℝ) < (13 / 4) * D := by rwa [← mul_div_assoc, div_lt_iff₀ hDpos] at h2
    linarith
  · have herr : (errCount V p φ : ℝ) = a := by
      exact_mod_cast errCount_eq_accCount_of_notMem_SAT V p hsat
    have hle : k ≤ 4 * c := by
      have hestT : estV V p b k pmax pool φ = true := by
        cases h : estV V p b k pmax pool φ <;> simp_all
      dsimp only [estV] at hestT
      split_ifs at hestT <;> simp only [decide_eq_true_eq] at hestT <;> omega
    have h2 : 3 / 4 < 4 * ((a : ℝ) / D) := (mul_lt_mul_iff_right₀ hkpos).1 (by
      dsimp only [D, c, a] at *
      cast_linarith [hle])
    have h3 : (3 / 4) * D < 4 * (a : ℝ) := by rwa [← mul_div_assoc, lt_div_iff₀ hDpos] at h2
    linarith

open scoped Classical in
private theorem estV_ne_of_goodEst_of_err_ge_third (V : CNF ℕ × List Bool → Bool)
    (p : Polynomial ℕ) {k pmax : ℕ} (hk : 0 < k) {pool : List Bool} {ψ : CNF ℕ}
    (hgood : GoodEst V p k pmax pool ψ)
    (herr : 2 ^ (p.eval (encCNF ψ).length) ≤ 3 * errCount V p ψ) :
    estV V p (decide (ψ ∈ SAT)) k pmax pool ψ ≠ decide (ψ ∈ SAT) := by
  set D : ℕ := 2 ^ (p.eval (encCNF ψ).length)
  have hDpos : (0 : ℝ) < D := by positivity
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set c : ℕ := estCount V p k pmax pool ψ
  set a : ℕ := accCount V p ψ
  obtain ⟨hlo, hhi⟩ := goodEst_bounds hgood
  have herrR : (D : ℝ) ≤ 3 * (errCount V p ψ : ℝ) := by exact_mod_cast herr
  by_cases hsat : ψ ∈ SAT
  · have hsum : (a : ℝ) + (errCount V p ψ : ℝ) = D := by
      exact_mod_cast accCount_add_errCount_of_mem_SAT V p hsat
    have ha_le : (a : ℝ) / D ≤ 2 / 3 := by
      rw [div_le_iff₀ hDpos]
      linarith
    have hc_lt : (4 : ℝ) * c < 3 * k := by
      have hmul : (k : ℝ) * ((a : ℝ) / D) ≤ (k : ℝ) * (2 / 3) :=
        mul_le_mul_of_nonneg_left ha_le hkpos.le
      linarith
    have hc_ltN : 4 * c < 3 * k := by exact_mod_cast hc_lt
    simp only [estV, hsat, decide_true, ite_true, ne_eq, decide_eq_true_eq, not_le]
    exact hc_ltN
  · have ha_eq : (errCount V p ψ : ℝ) = a := by
      exact_mod_cast errCount_eq_accCount_of_notMem_SAT V p hsat
    have ha_ge : (1 : ℝ) / 3 ≤ (a : ℝ) / D := by
      rw [le_div_iff₀ hDpos]
      linarith
    have hc_gt : (k : ℝ) < 4 * c := by
      have hmul : (k : ℝ) * (1 / 3) ≤ (k : ℝ) * ((a : ℝ) / D) :=
        mul_le_mul_of_nonneg_left ha_ge hkpos.le
      linarith
    have hc_leN : k ≤ 4 * c := by
      have : k < 4 * c := by exact_mod_cast hc_gt
      omega
    simp only [estV, hsat, decide_false, Bool.false_eq_true, ite_false, ne_eq,
      decide_eq_false_iff_not, not_not]
    exact hc_leN

@[local fun_prop]
private theorem computableInPolyTime_estV (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (hV : ComputableInPolyTime V encPSAT encBool) {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} {k pmax : γ → ℕ} {pool : γ → List Bool} {φ : γ → CNF ℕ}
    (hb : ComputableInPolyTime b encIn encBool)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpmax : ComputableInPolyTime pmax encIn encUnary)
    (hpool : ComputableInPolyTime pool encIn encBits)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => estV V p (b x) (k x) (pmax x) (pool x) (φ x))
      encIn encBool := by
  polytime [estV, estCount]

/-! ### Part 7: Bit-block splitting and Hoeffding counting bounds -/

private abbrev blocksEquiv (k w : ℕ) : BitString (k * w) ≃ (Fin k → BitString w) :=
  Cslib.BitString.blocksEquiv

private theorem drop_take_ofFn_blocksEquiv {k w len : ℕ} (hlen : len ≤ w)
    (r : BitString (k * w)) (j : Fin k) :
    ((List.ofFn r).drop (j.val * w)).take len = (List.ofFn (blocksEquiv k w r j)).take len := by
  have h := congrArg (List.take len) (Cslib.BitString.listBlock_ofFn r j)
  dsimp only [Cslib.BitString.listBlock] at h
  rw [List.take_take, Nat.min_eq_left hlen] at h
  exact h

private theorem countP_range_eq_card_fin (k : ℕ) (P : ℕ → Bool) :
    (List.range k).countP P = ((univ : Finset (Fin k)).filter fun j => P j.val = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.zero_add]

private theorem estCount_ofFn_eq_card (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    {k pmax : ℕ} {φ : CNF ℕ} (hp : p.eval (encCNF φ).length ≤ pmax)
    (r : BitString (k * pmax)) :
    estCount V p k pmax (List.ofFn r) φ =
      ((univ : Finset (Fin k)).filter fun j =>
        V (φ, (List.ofFn (blocksEquiv k pmax r j)).take (p.eval (encCNF φ).length)) =
          true).card := by
  unfold estCount
  rw [countP_range_eq_card_fin]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, drop_take_ofFn_blocksEquiv hp r j]

private theorem sum_take_indicator_eq (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (φ : CNF ℕ) {pmax : ℕ} (hp : p.eval (encCNF φ).length ≤ pmax) :
    (∑ w : BitString pmax,
      if V (φ, (List.ofFn w).take (p.eval (encCNF φ).length)) = true then (1 : ℝ) else 0) =
      (accCount V p φ : ℝ) * (2 : ℝ) ^ (pmax - p.eval (encCNF φ).length) := by
  rw [Finset.sum_boole]
  have hcard : ((univ : Finset (BitString pmax)).filter fun w =>
      V (φ, (List.ofFn w).take (p.eval (encCNF φ).length)) = true).card =
      2 ^ (pmax - p.eval (encCNF φ).length) * accCount V p φ :=
    Cslib.BitString.card_filter_take hp fun u => V (φ, u) = true
  rw [hcard]
  push_cast
  ring

open scoped Classical in
private theorem card_bad_goodEst_le (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (φ : CNF ℕ) (k pmax : ℕ) (hp : p.eval (encCNF φ).length ≤ pmax) :
    (((univ : Finset (BitString (k * pmax))).filter fun r =>
      ¬ GoodEst V p k pmax (List.ofFn r) φ).card : ℝ) ≤
      2 * (2 : ℝ) ^ (k * pmax) * Real.exp (-(k : ℝ) / 128) := by
  let score : Fin k → BitString pmax → ℝ :=
    fun _ w => if V (φ, (List.ofFn w).take (p.eval (encCNF φ).length)) = true then 1 else 0
  have hscore : ∀ i w, w ∈ (Probability.PMF.uniformOfFintype (BitString pmax)).support →
      score i w ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ w _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_one : ∀ i : Fin k,
      ∑ w : BitString pmax,
        (Probability.PMF.uniformOfFintype (BitString pmax) w).toReal * score i w =
        (accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length) := by
    intro i
    simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Cslib.BitString.card, ← Finset.mul_sum, score,
      sum_take_indicator_eq V p φ hp]
    have hpow : (2 : ℝ) ^ pmax =
        (2 : ℝ) ^ (p.eval (encCNF φ).length) * (2 : ℝ) ^ (pmax - p.eval (encCNF φ).length) := by
      rw [← pow_add, Nat.add_sub_of_le hp]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    have h1 : (2 : ℝ) ^ (p.eval (encCNF φ).length) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (pmax - p.eval (encCNF φ).length) ≠ 0 := by positivity
    field_simp
  have hmean : ∑ i : Fin k, ∑ w : BitString pmax,
      (Probability.PMF.uniformOfFintype (BitString pmax) w).toReal * score i w =
      (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length)) := by
    simp only [hmean_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhoeff := Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin k => Probability.PMF.uniformOfFintype (BitString pmax))
    score hscore (γ := 1 / 16) (by norm_num)
  rw [hmean, Fintype.card_fin] at hhoeff
  have hcard := Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
    (fun f : Fin k → BitString pmax =>
      (k : ℝ) * (1 / 16) ≤ |∑ i, score i (f i) -
        (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length))|) hhoeff
  have hcard_eq :
      ((univ : Finset (BitString (k * pmax))).filter fun r =>
        ¬ GoodEst V p k pmax (List.ofFn r) φ).card =
      ((univ : Finset (Fin k → BitString pmax)).filter fun f =>
        (k : ℝ) * (1 / 16) ≤ |∑ i, score i (f i) -
          (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length))|).card := by
    refine Finset.card_equiv (blocksEquiv k pmax) fun r => ?_
    have hsum : ∑ i : Fin k, score i (blocksEquiv k pmax r i) =
        (estCount V p k pmax (List.ofFn r) φ : ℝ) := by
      rw [estCount_ofFn_eq_card V p hp r]
      dsimp only [score]
      rw [Finset.sum_boole]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEst, hsum, not_lt,
      div_eq_mul_inv, one_mul]
  rw [hcard_eq]
  have hpow : ((Fintype.card (BitString pmax) : ℝ) ^ Fintype.card (Fin k)) =
      (2 : ℝ) ^ (k * pmax) := by
    simp only [Cslib.BitString.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      mul_comm]
  have hexp : -2 * (k : ℝ) * (1 / 16 : ℝ) ^ 2 = -(k : ℝ) / 128 := by ring
  rw [hpow, hexp] at hcard
  linarith

/-! ### Part 8: Numerical exponential bounds and Stage-1 / Stage-2 union bounds -/

private theorem five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private theorem exp_neg_six_le : Real.exp (-6) ≤ 64 / 15625 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := five_halves_le_exp_one
  have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hpow : ((Real.exp 1)⁻¹) ^ 6 ≤ (2 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos 1).le) hinv 6
  have hrew : Real.exp (-6) = ((Real.exp 1)⁻¹) ^ 6 := by
    rw [Real.exp_neg, show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul, inv_pow]
  rw [hrew]
  linarith [show (2 / 5 : ℝ) ^ 6 = 64 / 15625 by norm_num]

private theorem stage1_union_bound (m' : ℕ) :
    (2 : ℝ) ^ (m' + 1) * (2 * Real.exp (-((m' + 6 : ℕ) : ℝ))) ≤ 1 / 24 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := five_halves_le_exp_one
  have hrat : (2 : ℝ) / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]
    linarith
  have hpow_le : ((2 : ℝ) / Real.exp 1) ^ m' ≤ 1 :=
    pow_le_one₀ (by positivity) hrat
  have hexp : Real.exp (-((m' + 6 : ℕ) : ℝ)) =
      ((Real.exp 1)⁻¹) ^ m' * Real.exp (-6) := by
    push_cast
    rw [show -((m' : ℝ) + 6) = -(m' : ℝ) + (-6) by ring, Real.exp_add, Real.exp_neg,
      show (m' : ℝ) = (m' : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul, inv_pow]
  have hrew : (2 : ℝ) ^ (m' + 1) * (2 * Real.exp (-((m' + 6 : ℕ) : ℝ))) =
      4 * ((2 : ℝ) / Real.exp 1) ^ m' * Real.exp (-6) := by
    rw [hexp, pow_succ, div_pow, div_eq_mul_inv, inv_pow]
    ring
  rw [hrew]
  have h1 : 4 * ((2 : ℝ) / Real.exp 1) ^ m' * Real.exp (-6) ≤ 4 * 1 * (64 / 15625) := by
    have h6 := exp_neg_six_le
    have hpos : (0 : ℝ) ≤ Real.exp (-6) := (Real.exp_pos _).le
    nlinarith
  linarith

private theorem stage2_union_bound (L : ℕ) :
    ((2 * L + 1 : ℕ) : ℝ) * (2 * Real.exp (-((L + 6 : ℕ) : ℝ))) ≤ 1 / 24 := by
  have hadd : (L : ℝ) + 1 ≤ Real.exp (L : ℝ) := by
    linarith [Real.add_one_le_exp (L : ℝ)]
  have hcoef : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * ((L : ℝ) + 1) := by
    push_cast
    linarith
  have hexp : Real.exp (-((L + 6 : ℕ) : ℝ)) = Real.exp (-(L : ℝ)) * Real.exp (-6) := by
    push_cast
    rw [show -((L : ℝ) + 6) = -(L : ℝ) + (-6) by ring, Real.exp_add]
  rw [hexp]
  have hprod : ((L : ℝ) + 1) * Real.exp (-(L : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hadd
  have hpos1 : (0 : ℝ) ≤ Real.exp (-(L : ℝ)) := (Real.exp_pos _).le
  have hpos2 : (0 : ℝ) ≤ Real.exp (-6) := (Real.exp_pos _).le
  have h6 := exp_neg_six_le
  have hstep1 : ((2 * L + 1 : ℕ) : ℝ) * (2 * (Real.exp (-(L : ℝ)) * Real.exp (-6))) ≤
      6 * (((L : ℝ) + 1) * Real.exp (-(L : ℝ))) * Real.exp (-6) := by
    have hmul := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ 2 * (Real.exp (-(L : ℝ)) *
      Real.exp (-6)) by positivity)
    linarith
  have hstep2 : 6 * (((L : ℝ) + 1) * Real.exp (-(L : ℝ))) * Real.exp (-6) ≤
      6 * 1 * (64 / 15625) := by
    nlinarith
  linarith

private theorem card_sigma_bitString_le (m' : ℕ) :
    Fintype.card (Σ ℓ : Fin (m' + 1), BitString ℓ.val) ≤ 2 ^ (m' + 1) := by
  rw [Fintype.card_sigma]
  simp only [Cslib.BitString.card]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => 2 ^ i)]
  have hgeo : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 2 ^ i ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  exact hgeo m'

open scoped Classical in
private theorem card_bad_R1_le (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ) (m : ℕ) :
    let m' := pinBound m
    let k₁ := 128 * (m' + 6)
    let p₁ := p.eval m'
    24 * ((univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ m' ∧ ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) θ).card ≤
      2 ^ (k₁ * p₁) := by
  intro m' k₁ p₁
  let FormIdx := Σ ℓ : Fin (m' + 1), BitString ℓ.val
  let decIdx (idx : FormIdx) : CNF ℕ := cnfDecoder.decode (List.ofFn idx.2)
  let badAt (idx : FormIdx) : Finset (BitString (k₁ * p₁)) :=
    if (encCNF (decIdx idx)).length ≤ m' then
      (univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
        ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) (decIdx idx)
    else ∅
  have hsub : ((univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ m' ∧ ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) θ) ⊆
      (univ : Finset FormIdx).biUnion badAt := by
    intro R₁ hR₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR₁
    obtain ⟨θ, hθlen, hbad⟩ := hR₁
    let idx : FormIdx := ⟨⟨(encCNF θ).length, Nat.lt_succ_of_le hθlen⟩,
      fun i => (encCNF θ)[i.val]⟩
    have hofFn : List.ofFn idx.2 = encCNF θ := by
      apply List.ext_getElem <;> simp [idx]
    have hdec : decIdx idx = θ := by
      simp only [decIdx, hofFn, cnfDecoder.decode_enc]
    refine Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _, ?_⟩
    simp only [badAt, hdec, hθlen, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbad
  have hcard_le : (((univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ m' ∧ ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) θ).card : ℝ) ≤
      ∑ idx : FormIdx, ((badAt idx).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le (s := (univ : Finset FormIdx)) (t := badAt))
  have hterm : ∀ idx : FormIdx,
      ((badAt idx).card : ℝ) ≤ 2 * (2 : ℝ) ^ (k₁ * p₁) * Real.exp (-((m' + 6 : ℕ) : ℝ)) := by
    intro idx
    dsimp only [badAt]
    split_ifs with hlen
    · have hp : p.eval (encCNF (decIdx idx)).length ≤ p₁ := polynomial_eval_mono p hlen
      have h := card_bad_goodEst_le V p (decIdx idx) k₁ p₁ hp
      have hexp : -(k₁ : ℝ) / 128 = -((m' + 6 : ℕ) : ℝ) := by
        simp only [k₁]
        push_cast
        ring
      rwa [hexp] at h
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le : ∑ idx : FormIdx, ((badAt idx).card : ℝ) ≤
      (2 : ℝ) ^ (m' + 1) * (2 * (2 : ℝ) ^ (k₁ * p₁) * Real.exp (-((m' + 6 : ℕ) : ℝ))) := by
    calc ∑ idx : FormIdx, ((badAt idx).card : ℝ)
        ≤ ∑ _idx : FormIdx, (2 * (2 : ℝ) ^ (k₁ * p₁) * Real.exp (-((m' + 6 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun idx _ => hterm idx
      _ = (Fintype.card FormIdx : ℝ) *
            (2 * (2 : ℝ) ^ (k₁ * p₁) * Real.exp (-((m' + 6 : ℕ) : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m' + 1) * (2 * (2 : ℝ) ^ (k₁ * p₁) * Real.exp (-((m' + 6 : ℕ) : ℝ))) := by
          have hc : (Fintype.card FormIdx : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := by
            exact_mod_cast card_sigma_bitString_le m'
          exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hcomb : (((univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ m' ∧ ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) θ).card : ℝ) ≤
      (1 / 24 : ℝ) * (2 : ℝ) ^ (k₁ * p₁) := by
    have hu := stage1_union_bound m'
    have hmul := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ (2 : ℝ) ^ (k₁ * p₁) by positivity)
    linarith [hcard_le.trans hsum_le]
  exact_mod_cast (show (24 : ℝ) * (((univ : Finset (BitString (k₁ * p₁))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ m' ∧
        ¬ GoodEst V p k₁ p₁ (List.ofFn R₁) θ).card : ℝ) ≤
      (2 : ℝ) ^ (k₁ * p₁) by linarith)

/-! ### Part 9: Stage-2 adaptive self-reduction walk and union bound -/

private def randWalkStep (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) (β : List Bool) (i : ℕ) : List Bool :=
  β ++ [estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * i + 1))
    (pinCNF φ (β ++ [true]))]

private def randWalkPrefix (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) (k : ℕ) : List Bool :=
  (List.range k).foldl (randWalkStep V p b k₂ p₂ R₂ φ) []

private def randWalk (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) : List Bool :=
  randWalkPrefix V p b k₂ p₂ R₂ φ φ.distinctVars.length

private theorem length_randWalkPrefix (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) (k : ℕ) :
    (randWalkPrefix V p b k₂ p₂ R₂ φ k).length = k := by
  induction k with
  | zero => simp [randWalkPrefix]
  | succ k ih =>
    simp only [randWalkPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, randWalkStep, List.length_append, List.length_singleton]
    exact congrArg (· + 1) ih

private theorem take_randWalkPrefix (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) {i k : ℕ} (hik : i ≤ k) :
    (randWalkPrefix V p b k₂ p₂ R₂ φ k).take i = randWalkPrefix V p b k₂ p₂ R₂ φ i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [randWalkPrefix]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · rw [List.take_of_length_le (le_of_eq (length_randWalkPrefix V p b k₂ p₂ R₂ φ (k + 1)))]
    · simp only [randWalkPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, randWalkStep]
      rw [List.take_append_of_le_length
        (by simpa only [randWalkPrefix] using (length_randWalkPrefix V p b k₂ p₂ R₂ φ k).symm ▸
          Nat.le_of_lt_succ hlt)]
      exact ih (by omega)

private theorem randWalkPrefix_succ (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) (i : ℕ) :
    randWalkPrefix V p b k₂ p₂ R₂ φ (i + 1) =
      randWalkPrefix V p b k₂ p₂ R₂ φ i ++
        [estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * i + 1))
          (pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ i ++ [true]))] := by
  simp only [randWalkPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    randWalkStep]

private theorem randWalkPrefix_congr (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (k₂ p₂ : ℕ) {R₂ R₂' : List Bool} (φ : CNF ℕ) (k : ℕ)
    (hagree : ∀ j < k,
      Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1) =
        Cslib.BitString.listBlock (k₂ * p₂) R₂' (2 * j + 1)) :
    randWalkPrefix V p b k₂ p₂ R₂ φ k = randWalkPrefix V p b k₂ p₂ R₂' φ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [randWalkPrefix_succ, randWalkPrefix_succ,
      ih (fun j hj => hagree j (by omega)), hagree k (by omega)]

private def stage2Query (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1)) : CNF ℕ :=
  let R₂ := List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)
  if t.val = 0 then
    φ
  else if t.val % 2 = 1 then
    pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ ((t.val - 1) / 2) ++ [true])
  else
    pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ ((t.val - 2) / 2) ++ [false])

private theorem stage2Query_child (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (j : ℕ) (bit : Bool)
    (hidx : cond bit (2 * j + 1) (2 * j + 2) < 2 * L + 1) :
    stage2Query V p b L k₂ p₂ φ P ⟨cond bit (2 * j + 1) (2 * j + 2), hidx⟩ =
      pinCNF φ (randWalkPrefix V p b k₂ p₂
        (List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)) φ j ++ [bit]) := by
  dsimp only [stage2Query]
  cases bit
  · have hne0 : 2 * j + 2 ≠ 0 := by omega
    have heven : (2 * j + 2) % 2 ≠ 1 := by omega
    have hdiv : (2 * j + 2 - 2) / 2 = j := by omega
    simp only [Bool.cond_false, hne0, heven, ↓reduceIte, hdiv]
  · have hne0 : 2 * j + 1 ≠ 0 := by omega
    have hodd : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
    simp only [Bool.cond_true, hne0, hodd, ↓reduceIte, hdiv]

private theorem stage2Query_indep (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P P' : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1))
    (hagree : ∀ s : Fin (2 * L + 1), s ≠ t → P s = P' s) :
    stage2Query V p b L k₂ p₂ φ P t = stage2Query V p b L k₂ p₂ φ P' t := by
  unfold stage2Query
  by_cases h0 : t.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpool : ∀ s : Fin (2 * L + 1), s ≠ t →
        Cslib.BitString.listBlock (k₂ * p₂)
          (List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)) s.val =
        Cslib.BitString.listBlock (k₂ * p₂)
          (List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P')) s.val := by
      intro s hs
      rw [Cslib.BitString.listBlock_ofFn, Cslib.BitString.listBlock_ofFn,
        Cslib.BitString.block_blocksEquiv_symm, Cslib.BitString.block_blocksEquiv_symm,
        hagree s hs]
    have hcongr : ∀ k : ℕ, 2 * k ≤ t.val →
        randWalkPrefix V p b k₂ p₂
          (List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)) φ k =
        randWalkPrefix V p b k₂ p₂
          (List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P')) φ k := fun k hk =>
      randWalkPrefix_congr V p b k₂ p₂ φ k fun j hj => by
        have hlt : 2 * j + 1 < t.val := by omega
        exact hpool ⟨2 * j + 1, lt_trans hlt t.isLt⟩
          (fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq))
    split_ifs with hodd
    · congr 2
      have hdiv := Nat.mul_div_le (t.val - 1) 2
      exact hcongr _ (by omega)
    · congr 2
      have hdiv := Nat.mul_div_le (t.val - 2) 2
      exact hcongr _ (by omega)

private theorem length_stage2Query_le (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L k₂ p₂ : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1)) :
    (encCNF (stage2Query V p b L k₂ p₂ φ P t)).length ≤ pinBound L := by
  unfold stage2Query
  split_ifs
  · exact hφ.trans (le_pinBound L)
  · exact (length_encCNF_pinCNF_bounds φ _).2.trans (pinBound_mono hφ)
  · exact (length_encCNF_pinCNF_bounds φ _).2.trans (pinBound_mono hφ)

open scoped Classical in
private theorem card_bad_R2_le (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L) :
    let k₂ := 128 * (L + 6)
    let p₂ := p.eval (pinBound L)
    let numPools := 2 * L + 1
    let poolBits := k₂ * p₂
    24 * ((univ : Finset (BitString (numPools * poolBits))).filter fun R₂ =>
      ∃ t : Fin numPools,
        ¬ GoodEst V p k₂ p₂ (List.ofFn (blocksEquiv numPools poolBits R₂ t))
          (stage2Query V p b L k₂ p₂ φ (blocksEquiv numPools poolBits R₂) t)).card ≤
      2 ^ (numPools * poolBits) := by
  intro k₂ p₂ numPools poolBits
  let badAt (t : Fin numPools) : Finset (Fin numPools → BitString poolBits) :=
    univ.filter fun P => ¬ GoodEst V p k₂ p₂ (List.ofFn (P t))
      (stage2Query V p b L k₂ p₂ φ P t)
  let badP : Finset (Fin numPools → BitString poolBits) :=
    univ.filter fun P => ∃ t, P ∈ badAt t
  let bad : Finset (BitString (numPools * poolBits)) :=
    univ.filter fun R₂ => ∃ t : Fin numPools,
      ¬ GoodEst V p k₂ p₂ (List.ofFn (blocksEquiv numPools poolBits R₂ t))
        (stage2Query V p b L k₂ p₂ φ (blocksEquiv numPools poolBits R₂) t)
  have hbij : bad.card = badP.card :=
    Finset.card_equiv (blocksEquiv numPools poolBits) fun R₂ => by
      simp only [bad, badP, badAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : badP ⊆ (univ : Finset (Fin numPools)).biUnion badAt := fun P hP => by
    obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hP).2
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, ht⟩
  have hterm : ∀ t : Fin numPools,
      ((badAt t).card : ℝ) ≤
        2 * (2 : ℝ) ^ (numPools * poolBits) * Real.exp (-((L + 6 : ℕ) : ℝ)) := by
    intro t
    let e := Equiv.funSplitAt t (BitString poolBits)
    let fiber (rest : {s : Fin numPools // s ≠ t} → BitString poolBits) :
        Finset (BitString poolBits) :=
      univ.filter fun x => ¬ GoodEst V p k₂ p₂ (List.ofFn x)
        (stage2Query V p b L k₂ p₂ φ (e.symm (fun _ => false, rest)) t)
    have hsplit : (badAt t).card = ∑ rest, (fiber rest).card := by
      have hcard_prod : (badAt t).card =
          ((univ : Finset (BitString poolBits ×
            ({s : Fin numPools // s ≠ t} → BitString poolBits))).filter fun pr =>
              ¬ GoodEst V p k₂ p₂ (List.ofFn pr.1)
                (stage2Query V p b L k₂ p₂ φ (e.symm (fun _ => false, pr.2)) t)).card := by
        refine Finset.card_equiv e fun P => ?_
        have hfst : (e P).1 = P t := rfl
        have hq : stage2Query V p b L k₂ p₂ φ (e.symm (fun _ => false, (e P).2)) t =
            stage2Query V p b L k₂ p₂ φ P t :=
          stage2Query_indep V p b L k₂ p₂ φ _ _ t fun s hs => by
            simp [e, hs]
        simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, hfst, hq]
      rw [hcard_prod, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun rest _ => by rw [← Finset.card_filter]
    have hfiber_le : ∀ rest, ((fiber rest).card : ℝ) ≤
        2 * (2 : ℝ) ^ poolBits * Real.exp (-((L + 6 : ℕ) : ℝ)) := fun rest => by
      have hp := polynomial_eval_mono p
        (length_stage2Query_le V p b L k₂ p₂ hφ (e.symm (fun _ => false, rest)) t)
      have h := card_bad_goodEst_le V p _ k₂ p₂ hp
      have hk₂_cast : -(k₂ : ℝ) / 128 = -((L + 6 : ℕ) : ℝ) := by
        simp only [k₂]
        push_cast
        ring
      rwa [hk₂_cast] at h
    have hcard_rest : (Fintype.card ({s : Fin numPools // s ≠ t} → BitString poolBits) : ℝ) =
        (2 : ℝ) ^ (2 * L * poolBits) := by
      have hsub_card : Fintype.card {s : Fin numPools // s ≠ t} = 2 * L := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        omega
      rw [Fintype.card_fun, Cslib.BitString.card, hsub_card]
      push_cast
      rw [← pow_mul, mul_comm]
    calc ((badAt t).card : ℝ)
      _ = ∑ rest, ((fiber rest).card : ℝ) := by rw [hsplit, Nat.cast_sum]
      _ ≤ ∑ _rest : {s : Fin numPools // s ≠ t} → BitString poolBits,
            (2 * (2 : ℝ) ^ poolBits * Real.exp (-((L + 6 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun rest _ => hfiber_le rest
      _ = (Fintype.card ({s : Fin numPools // s ≠ t} → BitString poolBits) : ℝ) *
            (2 * (2 : ℝ) ^ poolBits * Real.exp (-((L + 6 : ℕ) : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (2 : ℝ) ^ (numPools * poolBits) * Real.exp (-((L + 6 : ℕ) : ℝ)) := by
          have hexp : (2 : ℝ) ^ (numPools * poolBits) =
              (2 : ℝ) ^ (2 * L * poolBits) * (2 : ℝ) ^ poolBits := by
            rw [← pow_add]
            congr 1
            simp only [numPools]
            ring
          rw [hcard_rest, hexp]
          ring
  have htotal : (bad.card : ℝ) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (2 * Real.exp (-((L + 6 : ℕ) : ℝ))) *
        (2 : ℝ) ^ (numPools * poolBits) := by
    have h1 : (bad.card : ℝ) ≤ ∑ t : Fin numPools, ((badAt t).card : ℝ) := by
      rw [hbij]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (bad.card : ℝ)
      _ ≤ ∑ t : Fin numPools, ((badAt t).card : ℝ) := h1
      _ ≤ ∑ _t : Fin numPools,
            (2 * (2 : ℝ) ^ (numPools * poolBits) * Real.exp (-((L + 6 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = ((2 * L + 1 : ℕ) : ℝ) * (2 * Real.exp (-((L + 6 : ℕ) : ℝ))) *
            (2 : ℝ) ^ (numPools * poolBits) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, numPools]
          ring
  have hmul := mul_le_mul_of_nonneg_right (stage2_union_bound L)
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (numPools * poolBits) by positivity)
  have h24 : (24 : ℝ) * (bad.card : ℝ) ≤ (2 : ℝ) ^ (numPools * poolBits) := by
    linarith [htotal.trans hmul]
  exact_mod_cast h24

private theorem computableInPolyTime_randWalk (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (hV : ComputableInPolyTime V encPSAT encBool) {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} {k₂ p₂ : γ → ℕ} {R₂ : γ → List Bool} {φ : γ → CNF ℕ}
    (hb : ComputableInPolyTime b encIn encBool)
    (hk₂ : ComputableInPolyTime k₂ encIn encUnary)
    (hp₂ : ComputableInPolyTime p₂ encIn encUnary)
    (hR₂ : ComputableInPolyTime R₂ encIn encBits)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => randWalk V p (b x) (k₂ x) (p₂ x) (R₂ x) (φ x))
      encIn encBits := by
  have _ := SAT.computableInPolyTime_distinctVars
  have hstep : ComputableInPolyTime
      (fun q : (γ × List Bool) × ℕ =>
        randWalkStep V p (b q.1.1) (k₂ q.1.1) (p₂ q.1.1) (R₂ q.1.1) (φ q.1.1) q.1.2 q.2)
      (encProd (encProd encIn encBits) encUnary) encBits := by
    polytime [randWalkStep, estV, estCount, Cslib.BitString.listBlock]
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary) (encB := encBits) (encP := encIn)
    (par := id) (list := fun x => List.range (φ x).distinctVars.length)
    (init := fun _ => [])
    (step := fun x β i => randWalkStep V p (b x) (k₂ x) (p₂ x) (R₂ x) (φ x) β i)
    ComputableInPolyTime.id' (by polytime) (ComputableInPolyTime.const []) hstep
    (growth := fun _ => 1) (.const 1)
    (fun _ β _ _ => by simp [randWalkStep])

/-! ### Part 10: Split-coin randomized `SAT` defeater (`5/48` rate) -/

open scoped Classical in
private theorem frequently_exists_bpp_err_of_SAT_notMem_BPP (hSAT : SAT ∉ BPP encCNF)
    (p : Polynomial ℕ) (V : CNF ℕ × List Bool → Bool)
    (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ᶠ m in atTop, ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
      2 ^ (p.eval m) ≤ 3 * errCount V p ψ := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨M, hM⟩ := hnot
  have hlarge : ∀ ψ : CNF ℕ, M ≤ (encCNF ψ).length →
      3 * errCount V p ψ < 2 ^ (p.eval (encCNF ψ).length) := by
    intro ψ hlen
    by_contra hge
    exact hM (encCNF ψ).length hlen ⟨ψ, rfl, Nat.le_of_not_lt hge⟩
  let allShort : List (List Bool) := (List.range M).flatMap Cslib.BitString.enumList
  let satSmall : List (List Bool) :=
    allShort.filter fun w =>
      let ψ := cnfDecoder.decode w
      decide (encCNF ψ = w ∧ ψ ∈ SAT)
  let V' (x : CNF ℕ × List Bool) : Bool :=
    if decide ((encCNF x.1).length < M) then decide (encCNF x.1 ∈ satSmall) else V x
  have hmem_short : ∀ w : List Bool, w.length < M → w ∈ allShort := by
    intro w hw
    exact List.mem_flatMap.2 ⟨w.length, List.mem_range.2 hw, Cslib.BitString.mem_enumList.2 rfl⟩
  have hV'_poly : ComputableInPolyTime V' encPSAT encBool := by
    have henc : ComputableInPolyTime (fun x : CNF ℕ × List Bool => encCNF x.1) encPSAT encBits :=
      (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.fst encCNF encBits)
    have _ := ComputableInPolyTime.decide_mem (ComputableInPolyTime.const satSmall) henc
    polytime [V']
  have hV'_dec : DecidesWithBoundedError encCNF p V' SAT := by
    intro ψ
    by_cases hlt : (encCNF ψ).length < M
    · have hiff : encCNF ψ ∈ satSmall ↔ ψ ∈ SAT := by
        simp only [satSmall, List.mem_filter, decide_eq_true_eq, cnfDecoder.decode_enc,
          true_and, and_iff_right_iff_imp]
        intro _
        exact hmem_short (encCNF ψ) hlt
      constructor
      · intro hsat
        have hmem : encCNF ψ ∈ satSmall := hiff.2 hsat
        have heq : ∀ r : Fin (p.eval (encCNF ψ).length) → Bool, V' (ψ, List.ofFn r) = true :=
          fun _ => by simp [V', hlt, hmem]
        simp [BoundedErrorAt, heq]
      · intro hnsat
        have hnotmem : encCNF ψ ∉ satSmall := fun h => hnsat (hiff.1 h)
        have heq : ∀ r : Fin (p.eval (encCNF ψ).length) → Bool, V' (ψ, List.ofFn r) = false :=
          fun _ => by simp [V', hlt, hnotmem]
        simp [BoundedErrorAt, heq]
    · have hge := hlarge ψ (Nat.le_of_not_lt hlt)
      have hV'eq : ∀ r : Fin (p.eval (encCNF ψ).length) → Bool,
          V' (ψ, List.ofFn r) = V (ψ, List.ofFn r) :=
        fun _ => by simp [V', hlt]
      constructor
      · intro hsat
        have hsum := accCount_add_errCount_of_mem_SAT V p hsat
        have hacc : 2 * 2 ^ (p.eval (encCNF ψ).length) ≤ 3 * accCount V p ψ := by omega
        simpa only [BoundedErrorAt, accCount, hV'eq] using hacc
      · intro hnsat
        have herr := errCount_eq_accCount_of_notMem_SAT V p hnsat
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (BitString (p.eval (encCNF ψ).length))))
          (p := fun rV => V (ψ, List.ofFn rV) = true)
        have htot : accCount V p ψ + ((univ : Finset (BitString (p.eval (encCNF ψ).length))).filter
            fun rV => V (ψ, List.ofFn rV) = false).card = 2 ^ (p.eval (encCNF ψ).length) := by
          simpa only [accCount, Finset.card_univ, Cslib.BitString.card, Bool.not_eq_true] using
            hpart
        have hrej : 2 * 2 ^ (p.eval (encCNF ψ).length) ≤
            3 * ((univ : Finset (BitString (p.eval (encCNF ψ).length))).filter fun rV =>
              V (ψ, List.ofFn rV) = false).card := by omega
        simpa only [BoundedErrorAt, hV'eq] using hrej
  exact hSAT ⟨p, V', hV'_poly, hV'_dec⟩

private def coinSplitEquiv (a c : ℕ) :
    BitString (1 + a + c + 2) ≃ Bool × BitString a × BitString c × (Bool × Bool) where
  toFun r :=
    (r ⟨0, by omega⟩,
     fun i => r ⟨1 + i.val, by omega⟩,
     fun j => r ⟨1 + a + j.val, by omega⟩,
     (r ⟨1 + a + c, by omega⟩, r ⟨1 + a + c + 1, by omega⟩))
  invFun q idx :=
    if h0 : idx.val = 0 then q.1
    else if h1 : idx.val < 1 + a then q.2.1 ⟨idx.val - 1, by omega⟩
    else if h2 : idx.val < 1 + a + c then q.2.2.1 ⟨idx.val - (1 + a), by omega⟩
    else if idx.val = 1 + a + c then q.2.2.2.1
    else q.2.2.2.2
  left_inv r := by
    funext idx
    have hlt := idx.isLt
    dsimp only
    split_ifs <;>
      exact congrArg r (Fin.ext (by
        dsimp only
        omega))
  right_inv q := by
    rcases q with ⟨b, r1, r2, s0, s1⟩
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext i
      have h1 : 1 + i.val < 1 + a := by omega
      simp [h1]
    · funext j
      have h1 : ¬ 1 + a + j.val < 1 + a := by omega
      have h2 : 1 + a + j.val < 1 + a + c := by omega
      simp [h1, h2]
    · have h1 : ¬ 1 + a + c < 1 + a := by omega
      simp [h1]
    · have h1 : ¬ 1 + a + c + 1 < 1 + a := by omega
      have h2 : ¬ 1 + a + c + 1 < 1 + a + c := by omega
      simp [h1, h2]

private theorem coinSplit_getD_zero {a c : ℕ} (r : BitString (1 + a + c + 2)) :
    (List.ofFn r).getD 0 false = (coinSplitEquiv a c r).1 := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

private theorem coinSplit_R1 {a c : ℕ} (r : BitString (1 + a + c + 2)) :
    ((List.ofFn r).drop 1).take a = List.ofFn (coinSplitEquiv a c r).2.1 := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, coinSplitEquiv,
      Equiv.coe_fn_mk]

private theorem coinSplit_R2 {a c : ℕ} (r : BitString (1 + a + c + 2)) :
    ((List.ofFn r).drop (1 + a)).take c = List.ofFn (coinSplitEquiv a c r).2.2.1 := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, coinSplitEquiv,
      Equiv.coe_fn_mk]

private theorem coinSplit_s0 {a c : ℕ} (r : BitString (1 + a + c + 2)) :
    (List.ofFn r).getD (1 + a + c) false = (coinSplitEquiv a c r).2.2.2.1 := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

private theorem coinSplit_s1 {a c : ℕ} (r : BitString (1 + a + c + 2)) :
    (List.ofFn r).getD (1 + a + c + 1) false = (coinSplitEquiv a c r).2.2.2.2 := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

private def selectSlot (s0 s1 : Bool) (t : CNF ℕ × (CNF ℕ × CNF ℕ)) : CNF ℕ :=
  if !s0 && !s1 then t.1
  else if !s0 && s1 then t.2.1
  else if s0 && !s1 then t.2.2
  else t.1

private theorem card_selectSlot_ge_one {P : CNF ℕ → Prop} [DecidablePred P]
    {t : CNF ℕ × (CNF ℕ × CNF ℕ)} (ht : P t.1 ∨ P t.2.1 ∨ P t.2.2) :
    1 ≤ ((univ : Finset (Bool × Bool)).filter fun s => P (selectSlot s.1 s.2 t)).card := by
  rcases ht with h1 | h2 | h3
  · exact Finset.card_pos.2 ⟨(false, false), by simp [selectSlot, h1]⟩
  · exact Finset.card_pos.2 ⟨(false, true), by simp [selectSlot, h2]⟩
  · exact Finset.card_pos.2 ⟨(true, false), by simp [selectSlot, h3]⟩

private theorem stage2_accept_pool_good (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (b : Bool) (L k₂ p₂ : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂))
    (hd0 : estV V p b k₂ p₂ (List.ofFn (P ⟨0, by omega⟩)) φ = true)
    (k : ℕ) (hk : k ≤ φ.distinctVars.length)
    (hno : ∀ j < k,
      let R₂ := List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)
      let α := randWalkPrefix V p b k₂ p₂ R₂ φ j
      estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1))
        (pinCNF φ (α ++ [true])) = true ∨
      estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 2))
        (pinCNF φ (α ++ [false])) = true) :
    let R₂ := List.ofFn ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P)
    let α := randWalkPrefix V p b k₂ p₂ R₂ φ k
    ∃ t : Fin (2 * L + 1),
      stage2Query V p b L k₂ p₂ φ P t = pinCNF φ α ∧
      estV V p b k₂ p₂ (List.ofFn (P t)) (pinCNF φ α) = true := by
  intro R₂
  have hdv : φ.distinctVars.length ≤ L := (length_distinctVars_le_encCNF φ).trans hφ
  cases k with
  | zero =>
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · simp [stage2Query, randWalkPrefix, pinCNF_nil]
    · simpa only [randWalkPrefix, List.range_zero, List.foldl_nil, pinCNF_nil] using hd0
  | succ j =>
    have hjL : j < L := lt_of_lt_of_le (Nat.lt_of_succ_le hk) hdv
    have hstep := randWalkPrefix_succ V p b k₂ p₂ R₂ φ j
    have hor := hno j (by omega)
    dsimp only at hor
    have ht1 : 2 * j + 1 < 2 * L + 1 := by omega
    have ht2 : 2 * j + 2 < 2 * L + 1 := by omega
    have hs1 : Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1) =
        List.ofFn (P ⟨2 * j + 1, ht1⟩) := by
      simpa [R₂] using Cslib.BitString.listBlock_ofFn
        ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P) ⟨2 * j + 1, ht1⟩
    have hs2 : Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 2) =
        List.ofFn (P ⟨2 * j + 2, ht2⟩) := by
      simpa [R₂] using Cslib.BitString.listBlock_ofFn
        ((blocksEquiv (2 * L + 1) (k₂ * p₂)).symm P) ⟨2 * j + 2, ht2⟩
    rw [hs1, hs2] at hor
    rw [hs1] at hstep
    cases hdt : estV V p b k₂ p₂ (List.ofFn (P ⟨2 * j + 1, ht1⟩))
        (pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ j ++ [true]))
    · have hdf : estV V p b k₂ p₂ (List.ofFn (P ⟨2 * j + 2, ht2⟩))
          (pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ j ++ [false])) = true := by
        rcases hor with ht | hf
        · exact absurd (hdt.symm.trans ht) (by decide)
        · exact hf
      refine ⟨⟨2 * j + 2, ht2⟩, ?_, ?_⟩
      · simpa only [Bool.cond_false, R₂, hstep, hdt] using
          stage2Query_child V p b L k₂ p₂ φ P j false ht2
      · simpa only [hstep, hdt] using hdf
    · refine ⟨⟨2 * j + 1, ht1⟩, ?_, ?_⟩
      · simpa only [Bool.cond_true, R₂, hstep, hdt] using
          stage2Query_child V p b L k₂ p₂ φ P j true ht1
      · simp only [hstep, hdt]

private theorem range_find?_eq_some_lt_false {n i : ℕ} {P : ℕ → Bool}
    (h : (List.range n).find? P = some i) {j : ℕ} (hj : j < i) : P j = false := by
  obtain ⟨_, k, hk, hk_eq, hlt⟩ := List.find?_eq_some_iff_getElem.1 h
  rw [List.getElem_range] at hk_eq
  have hj_lt : j < k := by omega
  simpa [List.getElem_range] using hlt j hj_lt

private def randTripleOf (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    (k₁ p₁ k₂ p₂ m : ℕ) (b : Bool) (R₁ R₂ : List Bool) : CNF ℕ × (CNF ℕ × CNF ℕ) :=
  let x := (m, b, R₁)
  let φ := padToLen m (F₂₀ x)
  let pb := k₂ * p₂
  let β := randWalk V p b k₂ p₂ R₂ φ
  if !estV V p b k₂ p₂ (Cslib.BitString.listBlock pb R₂ 0) φ then
    (φ, φ, φ)
  else
    match (List.range φ.distinctVars.length).find? fun i =>
      let α := β.take i
      !estV V p b k₂ p₂ (Cslib.BitString.listBlock pb R₂ (2 * i + 1)) (pinCNF φ (α ++ [true])) &&
      !estV V p b k₂ p₂ (Cslib.BitString.listBlock pb R₂ (2 * i + 2)) (pinCNF φ (α ++ [false])) with
    | some i =>
      let α := β.take i
      (pinCNF φ α, pinCNF φ (α ++ [false]), pinCNF φ (α ++ [true]))
    | none =>
      if !pinEval (φ, β) then
        (pinCNF φ β, pinCNF φ β, pinCNF φ β)
      else
        let cert := SAT.padCertificate (F₂₀ x) ((F₂₀ x).vars.map (pinAssign φ β))
        extractTriple (estV V p b k₁ p₁ R₁) φ m (decodeWit m (backWit (x, cert)))

private theorem randTripleOf_lengths (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    {k₁ p₁ k₂ p₂ m L : ℕ} {b : Bool} {R₁ R₂ : List Bool}
    (hhiF : (encCNF (padToLen m (F₂₀ (m, b, R₁)))).length ≤ L) :
    let (φ₁, φ₂, φ₃) := randTripleOf V p F₂₀ backWit k₁ p₁ k₂ p₂ m b R₁ R₂
    m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ pinBound L ∧
    m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ pinBound L ∧
    m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ pinBound L := by
  let φ := padToLen m (F₂₀ (m, b, R₁))
  have hloF : m ≤ (encCNF φ).length := le_length_encCNF_padToLen m _
  have hmL : m ≤ L := hloF.trans hhiF
  dsimp only [randTripleOf]
  cases estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ 0) φ
  · simp only [Bool.not_false, ite_true]
    have hhi := hhiF.trans (le_pinBound L)
    exact ⟨hloF, hhi, hloF, hhi, hloF, hhi⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases List.find? _ _ with
    | some i =>
      obtain ⟨a0, b0⟩ := length_encCNF_pinCNF_bounds φ _
      obtain ⟨a1, b1⟩ := length_encCNF_pinCNF_bounds φ _
      obtain ⟨a2, b2⟩ := length_encCNF_pinCNF_bounds φ _
      exact ⟨hloF.trans a0, b0.trans (pinBound_mono hhiF),
        hloF.trans a1, b1.trans (pinBound_mono hhiF),
        hloF.trans a2, b2.trans (pinBound_mono hhiF)⟩
    | none =>
      dsimp only
      cases pinEval (φ, randWalk V p b k₂ p₂ R₂ φ)
      · simp only [Bool.not_false, ite_true]
        obtain ⟨a0, b0⟩ := length_encCNF_pinCNF_bounds φ _
        exact ⟨hloF.trans a0, b0.trans (pinBound_mono hhiF),
          hloF.trans a0, b0.trans (pinBound_mono hhiF),
          hloF.trans a0, b0.trans (pinBound_mono hhiF)⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        exact extractTriple_lengths _ φ hmL hloF hhiF _

private theorem estV_branch_or_of_step_false (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (bstar : Bool) {k₂ p₂ : ℕ} (R₂ : List Bool) (φ : CNF ℕ)
    {j : ℕ} (hj : j ≤ φ.distinctVars.length)
    (hbj : ((!estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1))
        (pinCNF φ ((randWalk V p bstar k₂ p₂ R₂ φ).take j ++ [true]))) &&
      (!estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 2))
        (pinCNF φ ((randWalk V p bstar k₂ p₂ R₂ φ).take j ++ [false])))) = false) :
    let α := randWalkPrefix V p bstar k₂ p₂ R₂ φ j
    estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1))
      (pinCNF φ (α ++ [true])) = true ∨
    estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 2))
      (pinCNF φ (α ++ [false])) = true := by
  dsimp only
  rw [← take_randWalkPrefix V p bstar k₂ p₂ R₂ φ hj]
  cases h1 : estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 1))
      (pinCNF φ ((randWalk V p bstar k₂ p₂ R₂ φ).take j ++ [true]))
  · cases h2 : estV V p bstar k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * j + 2))
        (pinCNF φ ((randWalk V p bstar k₂ p₂ R₂ φ).take j ++ [false]))
    · simp [h1, h2] at hbj
    · exact Or.inr h2
  · exact Or.inl h1

open scoped Classical in
private theorem randTripleOf_good (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    {k₁ p₁ k₂ p₂ m L : ℕ} (hk₁_pos : 0 < k₁) (hk₂_pos : 0 < k₂) {bstar : Bool}
    {R₁ : BitString (k₁ * p₁)}
    {R₂ : BitString ((2 * L + 1) * (k₂ * p₂))}
    (hφ_le : (encCNF (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))).length ≤ L)
    (hF₂₀_sat : F₂₀ (m, bstar, List.ofFn R₁) ∈ SAT)
    (hback : ∀ cert, SAT.npRelation.IsWitness (F₂₀ (m, bstar, List.ofFn R₁)) cert →
      witCheck (estV V p bstar k₁ p₁ (List.ofFn R₁)) m
        (decodeWit m (backWit ((m, bstar, List.ofFn R₁), cert))) = true)
    (hR₁ : ∀ θ : CNF ℕ, (encCNF θ).length ≤ pinBound m →
      GoodEst V p k₁ p₁ (List.ofFn R₁) θ)
    (hR₂ : ∀ t : Fin (2 * L + 1),
      GoodEst V p k₂ p₂ (List.ofFn (blocksEquiv (2 * L + 1) (k₂ * p₂) R₂ t))
        (stage2Query V p bstar L k₂ p₂ (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))
          (blocksEquiv (2 * L + 1) (k₂ * p₂) R₂) t)) :
    let t := randTripleOf V p F₂₀ backWit k₁ p₁ k₂ p₂ m bstar (List.ofFn R₁) (List.ofFn R₂)
    2 ^ (p.eval (encCNF t.1).length) < 6 * errCount V p t.1 ∨
    2 ^ (p.eval (encCNF t.2.1).length) < 6 * errCount V p t.2.1 ∨
    2 ^ (p.eval (encCNF t.2.2).length) < 6 * errCount V p t.2.2 := by
  let numPools := 2 * L + 1
  let poolBits := k₂ * p₂
  let x := (m, bstar, List.ofFn R₁)
  let φ := padToLen m (F₂₀ x)
  have hF₂_sat : φ ∈ SAT := (padToLen_mem_SAT_iff m (F₂₀ x)).2 hF₂₀_sat
  have hdv_le : φ.distinctVars.length ≤ L := (length_distinctVars_le_encCNF φ).trans hφ_le
  let P := blocksEquiv numPools poolBits R₂
  have hR₂_eq : List.ofFn ((blocksEquiv numPools poolBits).symm P) = List.ofFn R₂ := by
    simp only [P, (blocksEquiv _ _).symm_apply_apply]
  have hslice_eq : ∀ t : Fin numPools,
      Cslib.BitString.listBlock poolBits (List.ofFn R₂) t.val = List.ofFn (P t) :=
    fun t => Cslib.BitString.listBlock_ofFn R₂ t
  have hpool0_eq :
      Cslib.BitString.listBlock poolBits (List.ofFn R₂) 0 = List.ofFn (P ⟨0, by omega⟩) :=
    hslice_eq ⟨0, by omega⟩
  let β := randWalk V p bstar k₂ p₂ (List.ofFn R₂) φ
  dsimp only [randTripleOf]
  cases hd0 : estV V p bstar k₂ p₂ (Cslib.BitString.listBlock poolBits (List.ofFn R₂) 0) φ
  · simp only [Bool.not_false, ite_true]
    have hg0 := hR₂ ⟨0, by omega⟩
    simp only [stage2Query, ↓reduceIte] at hg0
    rw [← hpool0_eq] at hg0
    exact Or.inl (err_gt_sixth_of_goodEst_ne V p hk₂_pos hg0
      (show estV V p bstar k₂ p₂ (Cslib.BitString.listBlock poolBits (List.ofFn R₂) 0) φ ≠
        decide (φ ∈ SAT) by simp [hd0, hF₂_sat]))
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hfind : (List.range φ.distinctVars.length).find? fun i =>
        let α := β.take i
        !estV V p bstar k₂ p₂ (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 1))
          (pinCNF φ (α ++ [true])) &&
        !estV V p bstar k₂ p₂ (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 2))
          (pinCNF φ (α ++ [false])) with
    | some i =>
      have hi : i < φ.distinctVars.length := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      have hiL : i < L := lt_of_lt_of_le hi hdv_le
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      have htake_eq : β.take i = randWalkPrefix V p bstar k₂ p₂ (List.ofFn R₂) φ i :=
        take_randWalkPrefix V p bstar k₂ p₂ (List.ofFn R₂) φ hi.le
      obtain ⟨tcur, hqcur, hcurT⟩ := stage2_accept_pool_good V p bstar L k₂ p₂ hφ_le P
        (by rwa [← hpool0_eq]) i hi.le fun j hj => by
          dsimp only
          rw [hR₂_eq]
          exact estV_branch_or_of_step_false V p bstar (List.ofFn R₂) φ (lt_trans hj hi).le
            (range_find?_eq_some_lt_false hfind hj)
      rw [hR₂_eq, ← htake_eq] at hqcur hcurT
      have hg_cur : GoodEst V p k₂ p₂ (List.ofFn (P tcur)) (pinCNF φ (β.take i)) := by
        have h := hR₂ tcur
        rwa [hqcur] at h
      have hgood_ch (bit : Bool) :
          GoodEst V p k₂ p₂
            (Cslib.BitString.listBlock poolBits (List.ofFn R₂)
              (cond bit (2 * i + 1) (2 * i + 2)))
            (pinCNF φ (β.take i ++ [bit])) := by
        have hidx : cond bit (2 * i + 1) (2 * i + 2) < numPools := by
          cases bit <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
        have h := hR₂ ⟨cond bit (2 * i + 1) (2 * i + 2), hidx⟩
        rw [stage2Query_child V p bstar L k₂ p₂ φ P i bit hidx, hR₂_eq, ← htake_eq] at h
        rwa [hslice_eq ⟨cond bit (2 * i + 1) (2 * i + 2), hidx⟩]
      have hg_t : GoodEst V p k₂ p₂
          (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 1))
          (pinCNF φ (β.take i ++ [true])) := hgood_ch true
      have hg_f : GoodEst V p k₂ p₂
          (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 2))
          (pinCNF φ (β.take i ++ [false])) := hgood_ch false
      by_cases hsat : pinCNF φ (β.take i) ∈ SAT
      · rcases (pinCNF_mem_SAT_iff_or φ (β.take i)).1 hsat with hsf | hst
        · exact Or.inr (Or.inl (err_gt_sixth_of_goodEst_ne V p hk₂_pos hg_f
            (show estV V p bstar k₂ p₂
              (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 2))
              (pinCNF φ (β.take i ++ [false])) ≠
              decide (pinCNF φ (β.take i ++ [false]) ∈ SAT) by simp [hpred.2, hsf])))
        · exact Or.inr (Or.inr (err_gt_sixth_of_goodEst_ne V p hk₂_pos hg_t
            (show estV V p bstar k₂ p₂
              (Cslib.BitString.listBlock poolBits (List.ofFn R₂) (2 * i + 1))
              (pinCNF φ (β.take i ++ [true])) ≠
              decide (pinCNF φ (β.take i ++ [true]) ∈ SAT) by simp [hpred.1, hst])))
      · exact Or.inl (err_gt_sixth_of_goodEst_ne V p hk₂_pos hg_cur
          (show estV V p bstar k₂ p₂ (List.ofFn (P tcur)) (pinCNF φ (β.take i)) ≠
            decide (pinCNF φ (β.take i) ∈ SAT) by
            simpa only [decide_eq_false hsat, ne_eq, Bool.not_eq_false] using hcurT))
    | none =>
      cases hev : pinEval (φ, β)
      · simp only [Bool.not_false, ite_true]
        obtain ⟨tcur, hqcur, hcurT⟩ := stage2_accept_pool_good V p bstar L k₂ p₂ hφ_le P
          (by rwa [← hpool0_eq]) φ.distinctVars.length le_rfl fun j hj => by
            dsimp only
            rw [hR₂_eq]
            exact estV_branch_or_of_step_false V p bstar (List.ofFn R₂) φ hj.le
              (Bool.eq_false_iff.2 (List.find?_eq_none.1 hfind j (List.mem_range.2 hj)))
        rw [hR₂_eq] at hqcur hcurT
        have hg_cur : GoodEst V p k₂ p₂ (List.ofFn (P tcur)) (pinCNF φ β) := by
          have h := hR₂ tcur
          rwa [hqcur] at h
        have hlenβ : φ.distinctVars.length ≤ β.length :=
          le_of_eq (length_randWalkPrefix V p bstar k₂ p₂ (List.ofFn R₂) φ _).symm
        have hnsat : pinCNF φ β ∉ SAT := by
          rw [pinCNF_mem_SAT_iff_pinEval hlenβ]
          simp [hev]
        exact Or.inl (err_gt_sixth_of_goodEst_ne V p hk₂_pos hg_cur
          (show estV V p bstar k₂ p₂ (List.ofFn (P tcur)) (pinCNF φ β) ≠
            decide (pinCNF φ β ∈ SAT) by
            simp only [decide_eq_false hnsat, ne_eq, Bool.not_eq_false]
            exact hcurT))
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hF₂₀_eval : (F₂₀ x).eval (pinAssign φ β) = true := by
          rwa [← eval_padToLen _ m (F₂₀ x)]
        let cert := SAT.padCertificate (F₂₀ x) ((F₂₀ x).vars.map (pinAssign φ β))
        have hwit := hback cert (SAT.isWitness_padCertificate hF₂₀_eval)
        have hdef := extractTriple_defeats (estV V p bstar k₁ p₁ (List.ofFn R₁)) φ hwit
        have hlen3 := extractTriple_mem_pinBound (estV V p bstar k₁ p₁ (List.ofFn R₁)) φ hwit
        rcases hdef with hd1 | hd2 | hd3
        · exact Or.inl (err_gt_sixth_of_goodEst_ne V p hk₁_pos (hR₁ _ hlen3.1) hd1)
        · exact Or.inr (Or.inl (err_gt_sixth_of_goodEst_ne V p hk₁_pos (hR₁ _ hlen3.2.1) hd2))
        · exact Or.inr (Or.inr (err_gt_sixth_of_goodEst_ne V p hk₁_pos (hR₁ _ hlen3.2.2) hd3))

open scoped Classical in
private theorem randSampler_count_bound {a c qm : ℕ} (hq : qm = 1 + a + c + 2)
    (bstar : Bool) (P_err : CNF ℕ → Prop)
    (triple : Bool → List Bool → List Bool → CNF ℕ × (CNF ℕ × CNF ℕ))
    (S_at : List Bool → CNF ℕ)
    (hS : ∀ (r : BitString (1 + a + c + 2)),
      let pr := coinSplitEquiv a c r
      S_at (List.ofFn r) = selectSlot pr.2.2.2.1 pr.2.2.2.2
        (triple pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
    (G₁ : Finset (BitString a)) (G₂ : BitString a → Finset (BitString c))
    (hG₁ : 23 * 2 ^ a ≤ 24 * G₁.card)
    (hG₂ : ∀ R₁, 23 * 2 ^ c ≤ 24 * (G₂ R₁).card)
    (hgood : ∀ R₁ ∈ G₁, ∀ R₂ ∈ G₂ R₁,
      let t := triple bstar (List.ofFn R₁) (List.ofFn R₂)
      P_err t.1 ∨ P_err t.2.1 ∨ P_err t.2.2) :
    5 * 2 ^ qm ≤
      48 * ((univ : Finset (BitString qm)).filter fun r => P_err (S_at (List.ofFn r))).card := by
  subst hq
  let goodCoins := (univ : Finset (BitString (1 + a + c + 2))).filter fun r =>
    P_err (S_at (List.ofFn r))
  let goodProd := (univ : Finset (Bool × BitString a × BitString c × (Bool × Bool))).filter
    fun pr =>
      P_err (selectSlot pr.2.2.2.1 pr.2.2.2.2 (triple pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
  have hcard_eq : goodCoins.card = goodProd.card := by
    refine Finset.card_equiv (coinSplitEquiv a c) fun r => ?_
    simp only [goodCoins, goodProd, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hS r]
  let goodTriples : Finset (BitString a × BitString c) :=
    (G₁.sigma G₂).map ⟨fun x => (x.1, x.2), fun x y h => by
      cases x
      cases y
      simp_all⟩
  have hcard_triples : goodTriples.card = ∑ R₁ ∈ G₁, (G₂ R₁).card := by
    simp [goodTriples]
  have hsel_ex : ∀ p1 : BitString a × BitString c, p1 ∈ goodTriples →
      ∃ s : Bool × Bool, (bstar, p1.1, p1.2, s) ∈ goodProd := by
    intro p1 hp1
    simp only [goodTriples, Finset.mem_map, Finset.mem_sigma] at hp1
    obtain ⟨⟨R₁, R₂⟩, ⟨hR₁, hR₂⟩, hp1eq⟩ := hp1
    have h1 : p1.1 = R₁ := congrArg Prod.fst hp1eq.symm
    have h2 : p1.2 = R₂ := congrArg Prod.snd hp1eq.symm
    rw [h1, h2]
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (card_selectSlot_ge_one (ht := hgood R₁ hR₁ R₂ hR₂))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact ⟨s, by simp [goodProd, hs]⟩
  choose sel hsel using hsel_ex
  let f (p1 : BitString a × BitString c) : Bool × BitString a × BitString c × (Bool × Bool) :=
    if h : p1 ∈ goodTriples then (bstar, p1.1, p1.2, sel p1 h)
    else (bstar, p1.1, p1.2, (false, false))
  have hcard_ge : goodTriples.card ≤ goodProd.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p1 hp1
      have hp1' : p1 ∈ goodTriples := Finset.mem_coe.1 hp1
      have hf : f p1 = (bstar, p1.1, p1.2, sel p1 hp1') := by simp [f, hp1']
      rw [Finset.mem_coe, hf]
      exact hsel p1 hp1'
    · intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ goodTriples := Finset.mem_coe.1 hp1
      have hp2' : p2 ∈ goodTriples := Finset.mem_coe.1 hp2
      have hf1 : f p1 = (bstar, p1.1, p1.2, sel p1 hp1') := by simp [f, hp1']
      have hf2 : f p2 = (bstar, p2.1, p2.2, sel p2 hp2') := by simp [f, hp2']
      rw [hf1, hf2] at heq
      exact Prod.ext (congrArg (fun x => x.2.1) heq) (congrArg (fun x => x.2.2.1) heq)
  have h1 : 24 * (23 * 2 ^ c) * G₁.card ≤ 24 * 24 * goodTriples.card := by
    rw [hcard_triples, Finset.mul_sum]
    calc 24 * (23 * 2 ^ c) * G₁.card
        = ∑ _R₁ ∈ G₁, 24 * (23 * 2 ^ c) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R₁ ∈ G₁, 24 * (24 * (G₂ R₁).card) :=
          Finset.sum_le_sum fun R₁ _ => Nat.mul_le_mul_left 24 (hG₂ R₁)
      _ = ∑ R₁ ∈ G₁, 24 * 24 * (G₂ R₁).card :=
          Finset.sum_congr rfl fun _ _ => by ring
  have h2 : 23 * 2 ^ a * (23 * 2 ^ c) ≤ 24 * G₁.card * (23 * 2 ^ c) :=
    Nat.mul_le_mul_right _ hG₁
  have h3 : 576 * goodTriples.card ≤ 576 * goodCoins.card := by
    rw [hcard_eq]
    exact Nat.mul_le_mul_left 576 hcard_ge
  have h2q : 2 ^ (1 + a + c + 2) = 8 * (2 ^ a * 2 ^ c) := by
    rw [pow_add, pow_add, pow_add]
    ring
  change 5 * 2 ^ (1 + a + c + 2) ≤ 48 * goodCoins.card
  rw [h2q]
  nlinarith

private def randSamplerOf (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    (lenR₁Poly lenR₂Poly k₁Poly p₁Poly k₂Poly p₂Poly : Polynomial ℕ)
    (mr : ℕ × List Bool) : CNF ℕ :=
  let m := mr.1
  let r := mr.2
  let b := r.getD 0 false
  let l1 := lenR₁Poly.eval m
  let l2 := lenR₂Poly.eval m
  let R₁ := (r.drop 1).take l1
  let R₂ := (r.drop (1 + l1)).take l2
  let s0 := r.getD (1 + l1 + l2) false
  let s1 := r.getD (1 + l1 + l2 + 1) false
  selectSlot s0 s1 (randTripleOf V p F₂₀ backWit
    (k₁Poly.eval m) (p₁Poly.eval m) (k₂Poly.eval m) (p₂Poly.eval m) m b R₁ R₂)

private theorem computableInPolyTime_randSamplerOf (V : CNF ℕ × List Bool → Bool)
    (p : Polynomial ℕ) (hV : ComputableInPolyTime V encPSAT encBool)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    (hF₂₀ : ComputableInPolyTime F₂₀ (encProd encUnary (encProd encBool encBits)) encCNF)
    (hback : ComputableInPolyTime backWit
      (encProd (encProd encUnary (encProd encBool encBits)) encBits) encBits)
    (lenR₁Poly lenR₂Poly k₁Poly p₁Poly k₂Poly p₂Poly : Polynomial ℕ) :
    ComputableInPolyTime
      (randSamplerOf V p F₂₀ backWit lenR₁Poly lenR₂Poly k₁Poly p₁Poly k₂Poly p₂Poly)
      (encProd encUnary encBits) encCNF := by
  let encMR := encProd encUnary encBits
  let instOf (mr : ℕ × List Bool) : ℕ × Bool × List Bool :=
    (mr.1, mr.2.getD 0 false, (mr.2.drop 1).take (lenR₁Poly.eval mr.1))
  let R₂Of (mr : ℕ × List Bool) : List Bool :=
    (mr.2.drop (1 + lenR₁Poly.eval mr.1)).take (lenR₂Poly.eval mr.1)
  have _ := SAT.computableInPolyTime_distinctVars
  have _ := SAT.computableInPolyTime_vars
  have hφ₀ : ComputableInPolyTime (fun mr => F₂₀ (instOf mr)) encMR encCNF := by polytime [instOf]
  have hφ : ComputableInPolyTime (fun mr => padToLen mr.1 (F₂₀ (instOf mr))) encMR encCNF := by
    polytime
  have hβ : ComputableInPolyTime
      (fun mr => randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
        (R₂Of mr) (padToLen mr.1 (F₂₀ (instOf mr)))) encMR encBits :=
    computableInPolyTime_randWalk V p hV (by polytime) (by polytime) (by polytime)
      (by polytime [R₂Of]) hφ
  let findBr (mr : ℕ × List Bool) : Option ℕ :=
    let φ := padToLen mr.1 (F₂₀ (instOf mr))
    let k₂ := k₂Poly.eval mr.1
    let p₂ := p₂Poly.eval mr.1
    let pb := k₂ * p₂
    let β := randWalk V p (mr.2.getD 0 false) k₂ p₂ (R₂Of mr) φ
    (List.range φ.distinctVars.length).find? fun i =>
      let α := β.take i
      !estV V p (mr.2.getD 0 false) k₂ p₂ (Cslib.BitString.listBlock pb (R₂Of mr) (2 * i + 1))
        (pinCNF φ (α ++ [true])) &&
      !estV V p (mr.2.getD 0 false) k₂ p₂ (Cslib.BitString.listBlock pb (R₂Of mr) (2 * i + 2))
        (pinCNF φ (α ++ [false]))
  have hfind : ComputableInPolyTime findBr encMR (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (by polytime) ?_
    have _ := hφ.comp (ComputableInPolyTime.fst encMR encUnary)
    have _ := hβ.comp (ComputableInPolyTime.fst encMR encUnary)
    polytime [Cslib.BitString.listBlock, R₂Of]
  have hcert : ComputableInPolyTime (fun mr =>
      SAT.padCertificate (F₂₀ (instOf mr)) ((F₂₀ (instOf mr)).vars.map
        (pinAssign (padToLen mr.1 (F₂₀ (instOf mr)))
          (randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
            (R₂Of mr) (padToLen mr.1 (F₂₀ (instOf mr))))))) encMR encBits := by
    have hmap : ComputableInPolyTime (fun mr =>
        (F₂₀ (instOf mr)).vars.map (pinAssign (padToLen mr.1 (F₂₀ (instOf mr)))
          (randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
            (R₂Of mr) (padToLen mr.1 (F₂₀ (instOf mr)))))) encMR encBits :=
      ComputableInPolyTime.mapToBitsWithInput (SAT.computableInPolyTime_vars.comp hφ₀)
        (computableInPolyTime_pinAssign (hφ.comp (ComputableInPolyTime.fst encMR encNat))
          (hβ.comp (ComputableInPolyTime.fst encMR encNat))
          (ComputableInPolyTime.snd encMR encNat))
    exact SAT.computableInPolyTime_padCertificate hφ₀ hmap
  have hD_mr : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × CNF ℕ =>
        estV V p (q.1.2.getD 0 false) (k₁Poly.eval q.1.1) (p₁Poly.eval q.1.1)
          ((q.1.2.drop 1).take (lenR₁Poly.eval q.1.1)) q.2)
      (encProd encMR encCNF) encBool :=
    computableInPolyTime_estV V p hV (by polytime) (by polytime) (by polytime) (by polytime)
      (ComputableInPolyTime.snd encMR encCNF)
  have hdec : ComputableInPolyTime (fun mr =>
      decodeWit mr.1 (backWit (instOf mr, SAT.padCertificate (F₂₀ (instOf mr))
        ((F₂₀ (instOf mr)).vars.map (pinAssign (padToLen mr.1 (F₂₀ (instOf mr)))
          (randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
            (R₂Of mr) (padToLen mr.1 (F₂₀ (instOf mr)))))))))
      encMR (encProd encCNF encBits) :=
    computableInPolyTime_decodeWit (ComputableInPolyTime.fst encUnary encBits)
      (hback.comp ((by polytime [instOf] : ComputableInPolyTime instOf encMR
        (encProd encUnary (encProd encBool encBits))).prod hcert))
  have _ := computableInPolyTime_extractTriple
    (D := fun mr θ => estV V p (mr.2.getD 0 false) (k₁Poly.eval mr.1) (p₁Poly.eval mr.1)
      ((mr.2.drop 1).take (lenR₁Poly.eval mr.1)) θ)
    hD_mr hφ (ComputableInPolyTime.fst encUnary encBits) hdec
  have hbr_some : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        let φ := padToLen q.1.1 (F₂₀ (instOf q.1))
        let β := randWalk V p (q.1.2.getD 0 false) (k₂Poly.eval q.1.1) (p₂Poly.eval q.1.1)
          (R₂Of q.1) φ
        (pinCNF φ (β.take q.2), pinCNF φ (β.take q.2 ++ [false]),
          pinCNF φ (β.take q.2 ++ [true])))
      (encProd encMR encUnary) (encProd encCNF (encProd encCNF encCNF)) := by
    have _ := hφ.comp (ComputableInPolyTime.fst encMR encUnary)
    have _ := hβ.comp (ComputableInPolyTime.fst encMR encUnary)
    polytime
  have hnone : ComputableInPolyTime
      (fun mr : ℕ × List Bool =>
        let φ := padToLen mr.1 (F₂₀ (instOf mr))
        let β := randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
          (R₂Of mr) φ
        if !pinEval (φ, β) then (pinCNF φ β, pinCNF φ β, pinCNF φ β)
        else extractTriple
          (estV V p (mr.2.getD 0 false) (k₁Poly.eval mr.1) (p₁Poly.eval mr.1)
            ((mr.2.drop 1).take (lenR₁Poly.eval mr.1))) φ mr.1
          (decodeWit mr.1 (backWit (instOf mr, SAT.padCertificate (F₂₀ (instOf mr))
            ((F₂₀ (instOf mr)).vars.map (pinAssign φ β))))))
      encMR (encProd encCNF (encProd encCNF encCNF)) := by polytime
  have hcond : ComputableInPolyTime (fun mr : ℕ × List Bool =>
      !estV V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
        (Cslib.BitString.listBlock (k₂Poly.eval mr.1 * p₂Poly.eval mr.1) (R₂Of mr) 0)
        (padToLen mr.1 (F₂₀ (instOf mr)))) encMR encBool := by
    polytime [Cslib.BitString.listBlock, R₂Of]
  have htriple : ComputableInPolyTime
      (fun mr => randTripleOf V p F₂₀ backWit
        (k₁Poly.eval mr.1) (p₁Poly.eval mr.1) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
        mr.1 (mr.2.getD 0 false) ((mr.2.drop 1).take (lenR₁Poly.eval mr.1)) (R₂Of mr))
      encMR (encProd encCNF (encProd encCNF encCNF)) := by
    refine (hcond.ite
      (by polytime : ComputableInPolyTime
        (fun mr => (padToLen mr.1 (F₂₀ (instOf mr)), padToLen mr.1 (F₂₀ (instOf mr)),
          padToLen mr.1 (F₂₀ (instOf mr)))) encMR (encProd encCNF (encProd encCNF encCNF)))
      (hfind.optionElimWithInput
        (body := fun mr i =>
          let φ := padToLen mr.1 (F₂₀ (instOf mr))
          let β := randWalk V p (mr.2.getD 0 false) (k₂Poly.eval mr.1) (p₂Poly.eval mr.1)
            (R₂Of mr) φ
          (pinCNF φ (β.take i), pinCNF φ (β.take i ++ [false]),
            pinCNF φ (β.take i ++ [true]))) hnone hbr_some)).of_enc_eq fun mr => ?_
    dsimp only [randTripleOf, findBr, instOf, R₂Of]
    cases List.find? _ _ <;> rfl
  have hsel : ComputableInPolyTime
      (fun p : (CNF ℕ × CNF ℕ × CNF ℕ) × (Bool × Bool) => selectSlot p.2.1 p.2.2 p.1)
      (encProd (encProd encCNF (encProd encCNF encCNF)) (encProd encBool encBool)) encCNF := by
    polytime [selectSlot]
  exact (hsel.comp (htriple.prod (by polytime : ComputableInPolyTime
    (fun mr : ℕ × List Bool =>
      (mr.2.getD (1 + lenR₁Poly.eval mr.1 + lenR₂Poly.eval mr.1) false,
        mr.2.getD (1 + lenR₁Poly.eval mr.1 + lenR₂Poly.eval mr.1 + 1) false))
    encMR (encProd encBool encBool)))).of_enc_eq fun _ => rfl

open scoped Classical in
private theorem randSampler_transfer_at (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)
    (F₂₀ : ℕ × Bool × List Bool → CNF ℕ)
    (backWit : (ℕ × Bool × List Bool) × List Bool → List Bool)
    {m L qm : ℕ}
    (S_at : List Bool → CNF ℕ)
    (hF₂_le : ∀ (b : Bool) (R₁ : List Bool),
      R₁.length = 128 * (pinBound m + 6) * p.eval (pinBound m) →
      (encCNF (padToLen m (F₂₀ (m, b, R₁)))).length ≤ L)
    (hF₂₀_sat_of : ∀ (b : Bool) (R₁ : List Bool) (ψ : CNF ℕ) (α : List Bool),
      (encCNF ψ).length = m → α.length ≤ m →
      witCheck (estV V p b (128 * (pinBound m + 6)) (p.eval (pinBound m)) R₁) m (ψ, α) = true →
      F₂₀ (m, b, R₁) ∈ SAT)
    (hback_of : ∀ (b : Bool) (R₁ : List Bool) (cert : List Bool),
      SAT.npRelation.IsWitness (F₂₀ (m, b, R₁)) cert →
      witCheck (estV V p b (128 * (pinBound m + 6)) (p.eval (pinBound m)) R₁) m
        (decodeWit m (backWit ((m, b, R₁), cert))) = true)
    (hq : qm = 1 + 128 * (pinBound m + 6) * p.eval (pinBound m) +
      (2 * L + 1) * (128 * (L + 6) * p.eval (pinBound L)) + 2)
    (hS : ∀ r : BitString (1 + 128 * (pinBound m + 6) * p.eval (pinBound m) +
      (2 * L + 1) * (128 * (L + 6) * p.eval (pinBound L)) + 2),
      let a := 128 * (pinBound m + 6) * p.eval (pinBound m)
      let c := (2 * L + 1) * (128 * (L + 6) * p.eval (pinBound L))
      let pr := coinSplitEquiv a c r
      S_at (List.ofFn r) = selectSlot pr.2.2.2.1 pr.2.2.2.2
        (randTripleOf V p F₂₀ backWit (128 * (pinBound m + 6)) (p.eval (pinBound m))
          (128 * (L + 6)) (p.eval (pinBound L)) m pr.1 (List.ofFn pr.2.1) (List.ofFn pr.2.2.1)))
    (hex : ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ 2 ^ (p.eval m) ≤ 3 * errCount V p ψ) :
    5 * 2 ^ qm ≤ 48 * ((univ : Finset (BitString qm)).filter fun r =>
      let θ := S_at (List.ofFn r)
      2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ).card := by
  obtain ⟨ψ, hψlen, hψerr⟩ := hex
  let bstar : Bool := decide (ψ ∈ SAT)
  let m' := pinBound m
  let k₁ := 128 * (m' + 6)
  let p₁ := p.eval m'
  let k₂ := 128 * (L + 6)
  let p₂ := p.eval (pinBound L)
  let numPools := 2 * L + 1
  let poolBits := k₂ * p₂
  let a := k₁ * p₁
  let c := numPools * poolBits
  let G₁ : Finset (BitString a) :=
    univ.filter fun R₁ => ∀ θ : CNF ℕ, (encCNF θ).length ≤ m' → GoodEst V p k₁ p₁ (List.ofFn R₁) θ
  let G₂ (R₁ : BitString a) : Finset (BitString c) :=
    univ.filter fun R₂ => ∀ t : Fin numPools,
      GoodEst V p k₂ p₂ (List.ofFn (blocksEquiv numPools poolBits R₂ t))
        (stage2Query V p bstar L k₂ p₂ (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))
          (blocksEquiv numPools poolBits R₂) t)
  have hcompl_card : ∀ {n : ℕ} {P Q : BitString n → Prop} [DecidablePred P] [DecidablePred Q],
      (∀ x, ¬ P x ↔ Q x) → 24 * ((univ : Finset (BitString n)).filter Q).card ≤ 2 ^ n →
      23 * 2 ^ n ≤ 24 * ((univ : Finset (BitString n)).filter P).card := by
    intro n P Q _ _ hiff hbad
    have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n))) P
    have hneg : ((univ : Finset (BitString n)).filter fun x => ¬ P x).card =
        ((univ : Finset (BitString n)).filter Q).card :=
      congrArg Finset.card (Finset.filter_congr fun x _ => hiff x)
    have htot : ((univ : Finset (BitString n)).filter P).card +
        ((univ : Finset (BitString n)).filter Q).card = 2 ^ n := by
      rw [← hneg]
      simpa only [Finset.card_univ, Cslib.BitString.card] using hpart
    omega
  have hG₁ : 23 * 2 ^ a ≤ 24 * G₁.card :=
    hcompl_card (fun _ => by simp only [not_forall, exists_prop, m', k₁, p₁])
      (card_bad_R1_le V p m)
  have hG₂ : ∀ R₁, 23 * 2 ^ c ≤ 24 * (G₂ R₁).card := fun R₁ =>
    hcompl_card (fun _ => by simp only [not_forall, k₂, p₂, numPools, poolBits])
      (card_bad_R2_le V p bstar L (hF₂_le bstar (List.ofFn R₁) (List.length_ofFn)))
  have hbound := randSampler_count_bound hq bstar
    (fun θ => 2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ)
    (fun b R₁ R₂ => randTripleOf V p F₂₀ backWit k₁ p₁ k₂ p₂ m b R₁ R₂)
    S_at hS G₁ G₂ hG₁ hG₂ (by
      intro R₁ hR₁ R₂ hR₂
      simp only [G₁, Finset.mem_filter, Finset.mem_univ, true_and] at hR₁
      simp only [G₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR₂
      have hF₂len : (encCNF (padToLen m (F₂₀ (m, bstar, List.ofFn R₁)))).length ≤ L :=
        hF₂_le bstar (List.ofFn R₁) (List.length_ofFn)
      have hψ_le : (encCNF ψ).length ≤ m' := hψlen.symm ▸ le_pinBound m
      have hψerr' : 2 ^ (p.eval (encCNF ψ).length) ≤ 3 * errCount V p ψ := hψlen.symm ▸ hψerr
      have hD₁_err : estV V p bstar k₁ p₁ (List.ofFn R₁) ψ ≠ decide (ψ ∈ SAT) :=
        estV_ne_of_goodEst_of_err_ge_third V p (by omega) (hR₁ ψ hψ_le) hψerr'
      obtain ⟨α, hαlen, hwit⟩ :=
        exists_witCheck_of_err (estV V p bstar k₁ p₁ (List.ofFn R₁)) hψlen hD₁_err
      have hF₂₀_sat : F₂₀ (m, bstar, List.ofFn R₁) ∈ SAT :=
        hF₂₀_sat_of bstar (List.ofFn R₁) ψ α hψlen hαlen hwit
      exact randTripleOf_good V p F₂₀ backWit (by omega) (by omega)
        hF₂len hF₂₀_sat (hback_of bstar (List.ofFn R₁)) hR₁ hR₂)
  exact hbound.trans_eq (congrArg (48 * ·) (congrArg Finset.card (by
    ext r
    simp)))

open scoped Classical in
/-- Split-coin `5 / 48` randomized `SAT` defeater (Gutfreund, Shaltiel, and Ta-Shma, CCC 2005 /
*Comput. Complexity* 2007, Theorem 4.3): assuming `SAT ∉ BPP encCNF`, every polynomial-time
randomized verifier `V` with coin polynomial `p` admits a polynomial-time sampler `S` outputting
formulas of encoded length in `[m, s(m)]` such that at every length `m` where `V` has error at
least `1 / 3` on some formula of encoded length `m` (and hence at infinitely many lengths `m`),
at least a `5 / 48` fraction of coin strings yield a formula on which `V` has error strictly
greater than `1 / 6`. -/
theorem gsts_randomized_sat_defeater_of_SAT_notMem_BPP (hSAT : SAT ∉ BPP encCNF)
    (p : Polynomial ℕ) (V : CNF ℕ × List Bool → Bool)
    (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ (q s : Polynomial ℕ) (S : ℕ × List Bool → CNF ℕ),
      ComputableInPolyTime S (encProd encUnary Turing.MultiTapeTM.encBits) encCNF ∧
      (∀ m r, r.length = q.eval m →
        m ≤ (encCNF (S (m, r))).length ∧ (encCNF (S (m, r))).length ≤ s.eval m) ∧
      (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
          2 ^ (p.eval m) ≤ 3 * ((univ : Finset (BitString (p.eval m))).filter fun rV =>
            V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT)).card) →
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card) ∧
      ∃ᶠ m in atTop,
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card := by
  let k₁Poly : Polynomial ℕ := Polynomial.C 128 * (pinBoundPoly + Polynomial.C 6)
  let p₁Poly : Polynomial ℕ := p.comp pinBoundPoly
  let lenR₁Poly : Polynomial ℕ := k₁Poly * p₁Poly
  have hk₁_eq : ∀ m, k₁Poly.eval m = 128 * (pinBound m + 6) := fun m => by
    simp only [k₁Poly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      ← pinBound_eq_eval]
  have hp₁_eq : ∀ m, p₁Poly.eval m = p.eval (pinBound m) := fun m => by
    simp only [p₁Poly, Polynomial.eval_comp, ← pinBound_eq_eval]
  have hlenR₁_eq : ∀ m, lenR₁Poly.eval m = 128 * (pinBound m + 6) * p.eval (pinBound m) :=
    fun m => by
      simp only [lenR₁Poly, Polynomial.eval_mul, hk₁_eq, hp₁_eq]
  let encInst : ℕ × Bool × List Bool ↪ List Bool := encProd encUnary (encProd encBool encBits)
  let D₁ (x : ℕ × Bool × List Bool) (θ : CNF ℕ) : Bool :=
    estV V p x.2.1 (k₁Poly.eval x.1) (p₁Poly.eval x.1) x.2.2 θ
  have hD₁_poly : ComputableInPolyTime (fun q : (ℕ × Bool × List Bool) × CNF ℕ => D₁ q.1 q.2)
      (encProd encInst encCNF) encBool := by
    polytime [D₁]
  let R2 : NPRelation encInst :=
    { certLength := Polynomial.C 3 * Polynomial.X
      verifier := fun q => witCheck (D₁ q.1) q.1.1 (decodeWit q.1.1 q.2)
      computableInPolyTime_verifier := computableInPolyTime_witCheck
        (D := fun q : (ℕ × Bool × List Bool) × List Bool => D₁ q.1)
        (hD₁_poly.comp (g := fun r : ((ℕ × Bool × List Bool) × List Bool) × CNF ℕ =>
          (r.1.1, r.2)) (by polytime)) (by polytime) (by polytime) }
  obtain ⟨red2⟩ := CookLevin.SAT_levinHard encInst R2
  let F₂₀ := red2.toFun
  let F₂ (x : ℕ × Bool × List Bool) : CNF ℕ := padToLen x.1 (F₂₀ x)
  have hF₂ : ComputableInPolyTime F₂ encInst encCNF := by
    have _ := red2.computableInPolyTime_toFun
    polytime [F₂]
  obtain ⟨PF, hPF⟩ := hF₂.exists_polynomial_eval_length_le Polynomial.X
  let LPoly : Polynomial ℕ :=
    PF.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + lenR₁Poly)
  have hF₂_le : ∀ (m : ℕ) (b : Bool) (R₁ : List Bool), R₁.length ≤ lenR₁Poly.eval m →
      (encCNF (F₂ (m, b, R₁))).length ≤ LPoly.eval m := by
    intro m b R₁ hR₁
    have h1 := hPF (m, b, R₁)
    simp only [Polynomial.eval_X] at h1
    have hlen : (encInst (m, b, R₁)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + lenR₁Poly).eval m := by
      enc_len [encInst, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    simpa only [LPoly, Polynomial.eval_comp] using h1.trans (polynomial_eval_mono PF hlen)
  let L'Poly : Polynomial ℕ := pinBoundPoly.comp LPoly
  let k₂Poly : Polynomial ℕ := Polynomial.C 128 * (LPoly + Polynomial.C 6)
  let p₂Poly : Polynomial ℕ := p.comp L'Poly
  let lenR₂Poly : Polynomial ℕ := (Polynomial.C 2 * LPoly + Polynomial.C 1) * (k₂Poly * p₂Poly)
  let q : Polynomial ℕ := Polynomial.C 1 + lenR₁Poly + lenR₂Poly + Polynomial.C 2
  let s : Polynomial ℕ := L'Poly
  let S := randSamplerOf V p F₂₀ red2.backwardWitness
    lenR₁Poly lenR₂Poly k₁Poly p₁Poly k₂Poly p₂Poly
  have hk₂_eq : ∀ m, k₂Poly.eval m = 128 * (LPoly.eval m + 6) := fun m => by
    simp only [k₂Poly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  have hp₂_eq : ∀ m, p₂Poly.eval m = p.eval (pinBound (LPoly.eval m)) := fun m => by
    simp only [p₂Poly, L'Poly, Polynomial.eval_comp, ← pinBound_eq_eval]
  have hlenR₂_eq : ∀ m, lenR₂Poly.eval m =
      (2 * LPoly.eval m + 1) * (128 * (LPoly.eval m + 6) * p.eval (pinBound (LPoly.eval m))) :=
    fun m => by
      simp only [lenR₂Poly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        hk₂_eq, hp₂_eq]
  have hq_eq : ∀ m, q.eval m = 1 + lenR₁Poly.eval m + lenR₂Poly.eval m + 2 := fun m => by
    simp only [q, Polynomial.eval_add, Polynomial.eval_C]
  have hs_eq : ∀ m, s.eval m = pinBound (LPoly.eval m) := fun m => by
    simp only [s, L'Poly, Polynomial.eval_comp, ← pinBound_eq_eval]
  have hS_poly : ComputableInPolyTime S (encProd encUnary encBits) encCNF :=
    computableInPolyTime_randSamplerOf V p hV F₂₀ red2.backwardWitness
      red2.computableInPolyTime_toFun red2.computableInPolyTime_backwardWitness
      lenR₁Poly lenR₂Poly k₁Poly p₁Poly k₂Poly p₂Poly
  have hS_len : ∀ m r, r.length = q.eval m →
      m ≤ (encCNF (S (m, r))).length ∧ (encCNF (S (m, r))).length ≤ s.eval m := by
    intro m r _
    have hhiF := hF₂_le m (r.getD 0 false) ((r.drop 1).take (lenR₁Poly.eval m))
      (List.length_take_le _ _)
    have h := randTripleOf_lengths V p F₂₀ red2.backwardWitness
      (k₁ := k₁Poly.eval m) (p₁ := p₁Poly.eval m) (k₂ := k₂Poly.eval m) (p₂ := p₂Poly.eval m)
      (R₂ := (r.drop (1 + lenR₁Poly.eval m)).take (lenR₂Poly.eval m)) hhiF
    rw [hs_eq]
    dsimp only [S, randSamplerOf, selectSlot]
    split_ifs
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2.1⟩
    · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · exact ⟨h.1, h.2.1⟩
  have hS_transfer : ∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
      2 ^ (p.eval m) ≤ 3 * errCount V p ψ) →
      5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
        let θ := S (m, List.ofFn r)
        2 ^ (p.eval (encCNF θ).length) < 6 * errCount V p θ).card := by
    intro m hex
    have hD₁_eq : ∀ b R₁, D₁ (m, b, R₁) =
        estV V p b (128 * (pinBound m + 6)) (p.eval (pinBound m)) R₁ := fun b R₁ =>
      funext fun θ => by simp only [D₁, hk₁_eq, hp₁_eq]
    refine randSampler_transfer_at V p F₂₀ red2.backwardWitness (L := LPoly.eval m)
      (fun r => S (m, r))
      (fun b R₁ hlen => hF₂_le m b R₁ (by rw [hlen, hlenR₁_eq]))
      (fun b R₁ ψ α hψlen hαlen hwit => by
        have hlen_enc : m ≤ (encInst (m, b, R₁)).length := by enc_len [encInst]
        have hx : (m, b, R₁) ∈ R2.language := by
          refine ⟨encodeWit m ψ α ++ List.replicate
            (3 * (encInst (m, b, R₁)).length - 3 * m) false, ?_, ?_⟩
          · simp only [R2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              List.length_append, List.length_replicate, length_encodeWit hψlen hαlen]
            omega
          · simpa only [R2, decodeWit_encodeWit_append hψlen hαlen, hD₁_eq] using hwit
        rw [← SAT.language_npRelation]
        exact (red2.mem_language_iff _).1 hx)
      (fun b R₁ cert hcert => by
        have hw := (red2.isWitness_backwardWitness (m, b, R₁) cert hcert).2
        simpa only [R2, hD₁_eq] using hw)
      (by rw [hq_eq, hlenR₁_eq, hlenR₂_eq])
      (fun r => by
        simp only [S, randSamplerOf, hlenR₁_eq, hlenR₂_eq, hk₁_eq, hp₁_eq, hk₂_eq, hp₂_eq,
          coinSplit_getD_zero, coinSplit_R1, coinSplit_R2, coinSplit_s0, coinSplit_s1])
      hex
  have hS_transfer' : ∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
      2 ^ (p.eval m) ≤ 3 * ((univ : Finset (BitString (p.eval m))).filter fun rV =>
        V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT)).card) →
      5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
        let θ := S (m, List.ofFn r)
        2 ^ (p.eval (encCNF θ).length) <
          6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
            V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card := by
    intro m ⟨ψ, hψlen, hψerr⟩
    have hψerr' : 2 ^ (p.eval m) ≤ 3 * errCount V p ψ := by
      subst hψlen
      exact hψerr
    exact hS_transfer m ⟨ψ, hψlen, hψerr'⟩
  have hfreq : ∃ᶠ m in atTop,
      5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
        let θ := S (m, List.ofFn r)
        2 ^ (p.eval (encCNF θ).length) <
          6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
            V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card :=
    (frequently_exists_bpp_err_of_SAT_notMem_BPP hSAT p V hV).mono hS_transfer
  exact ⟨q, s, S, hS_poly, hS_len, hS_transfer', hfreq⟩

end Cslib.Complexity

end
