/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# `PromiseMA` and input-length-clocked `MAWithAdvice`

Defines promise Merlin–Arthur (`PromiseMA`) and exact-length semantic advice for Merlin–Arthur
(`MAWithAdvice`) [Santhanam2009], clocking proof length, coin length, and verifier time/space
strictly in `poly(|x|)` via `encMAWithAdviceInput` (delimited `(x, y ++ r)` before unframed
advice `a`), together with exact zero-advice recovery (`MAWithAdvice_zero_eq_MA`) and
superpolynomial dummy-advice non-inflation (`mem_MA_of_zeroAdvice_superpoly`,
`mem_P_of_det_zeroAdvice_superpoly`).

**Model boundary for superpolynomial `length`:** Because `encMAWithAdviceInput` places `(x, yr)`
sequentially before unframed advice `a` on a sequential multi-tape Turing machine, clocking time
strictly in `poly(|(x, yr)|)` restricts any verifier in `MAWithAdvice length` to inspect at most a
`poly(|x|)`-bit prefix of `adv |x|`—even for arbitrary high-entropy advice. Consequently,
`MAWithAdvice length` faithfully models Santhanam's semantic-advice class [Santhanam2009] for
`PolynomiallyBounded length` (every polynomially bounded advice string is readable in full), while
for superpolynomial `length` it collapses to `MA/poly` rather than random-access `MA/exp`.

## Main definitions

* `Cslib.Complexity.PromiseProblem.IsMerlinArthurVerifier`, `Cslib.Complexity.PromiseMA`:
  promise Merlin–Arthur verifiers and class.
* `Cslib.Complexity.encMAWithAdviceInput`: framed `(x, yr)` paired before unframed advice `a`.
* `Cslib.Complexity.IsMerlinArthurAdviceVerifier`, `Cslib.Complexity.MAWithAdvice`: exact-length
  semantic advice for Merlin–Arthur clocked strictly in `poly(|(x, yr)|)`.

## Main results

* `Cslib.Complexity.ofSet_mem_PromiseMA`,
  `Cslib.Complexity.promiseClass_MA_subset_PromiseMA`: embeddings of total `MA` into `PromiseMA`.
* `Cslib.Complexity.MA_subset_MAWithAdvice`, `Cslib.Complexity.MAWithAdvice_zero_eq_MA`,
  `Cslib.Complexity.PWithInputClockedAdvice_subset_MAWithAdvice`,
  `Cslib.Complexity.PWithAdvice_subset_MAWithAdvice`: basic inclusions and zero-advice recovery.
* `Cslib.Complexity.mem_MA_of_zeroAdvice_superpoly`,
  `Cslib.Complexity.mem_P_of_det_zeroAdvice_superpoly`: superpolynomial zero-information dummy
  advice does not inflate `MA` (or deterministic `P`).

## References

* [R. Santhanam, *Circuit Lower Bounds for Merlin–Arthur Classes*, SICOMP 2009][Santhanam2009]
-/

public section

namespace Cslib.Complexity

open Cslib Polynomial
open _root_.Turing.MultiTapeTM

/-! ### 1. `PromiseMA` and `MAWithAdvice` -/

section PromiseMA

variable {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} {A : Set α}

/-- `V` is a Merlin–Arthur verifier for the promise problem `Q`, with proofs of length `q` and
random strings of length `p`, evaluated at the length of the encoded instance: on yes-instances
some proof makes at least two thirds of the random strings accept; on no-instances every proof
makes at least two thirds of the random strings reject. Nothing is required outside the promise. -/
@[expose] def PromiseProblem.IsMerlinArthurVerifier (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)

/-- **Promise Merlin–Arthur (`PromiseMA`)** [Santhanam][Santhanam2009]: the promise problems with
polynomial-time Merlin–Arthur verifiers whose completeness and soundness conditions are imposed
only on `Q.yes` and `Q.no`. -/
@[expose] def PromiseMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ Q.IsMerlinArthurVerifier enc q p V}

/-- A decision problem, viewed as a promise problem via `PromiseProblem.ofSet`, lies in `PromiseMA`
if and only if it lies in `MA`. -/
@[simp] theorem ofSet_mem_PromiseMA : PromiseProblem.ofSet A ∈ PromiseMA enc ↔ A ∈ MA enc :=
  Iff.rfl

/-- Every promise problem separated by a total `MA` problem lies in `PromiseMA`. -/
theorem promiseClass_MA_subset_PromiseMA : promiseClass (MA enc) ⊆ PromiseMA enc := by
  rintro Q ⟨B, ⟨q, p, V, hV, hB⟩, hyes, hno⟩
  exact ⟨q, p, V, hV, fun a => ⟨fun ha => (hB a).1 (hyes ha),
    fun ha => (hB a).2 (Set.disjoint_right.1 hno ha)⟩⟩

end PromiseMA

section MAWithAdvice

/-- Input encoding for advice-taking Merlin–Arthur verifiers `V ((x, yr), a)`: the framed pair
`(x, yr)` (input `x` framed before concatenated proof-and-coins `yr`) precedes the unframed advice
string `a`, so a machine clocked in `poly(|(x, yr)|)` accesses `(x, yr)` and any `poly(|x|)`
advice prefix in time independent of `a.length`. -/
abbrev encMAWithAdviceInput : (List Bool × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd encBits encBits) encBits

/-- `V ((x, y ++ r), a)` is a Merlin–Arthur verifier with semantic advice `adv` for `L`: Merlin's
proof length `q.eval x.length` and Arthur's coin length `p.eval x.length` are evaluated strictly at
the input length `x.length` (never at `x.length + (adv x.length).length`), and completeness
(`≥ 2 / 3`) and soundness (`≥ 2 / 3` rejection for every proof) are required only on actual
advice-input pairs `(adv x.length, x)`. -/
@[expose] def IsMerlinArthurAdviceVerifier (adv : ℕ → List Bool) (q p : Polynomial ℕ)
    (V : (List Bool × List Bool) × List Bool → Bool) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    (x ∈ L → ∃ y : Fin (q.eval x.length) → Bool,
        BoundedErrorAt encBits p
          (fun z => V ((z.1, List.ofFn y ++ z.2), adv z.1.length)) x true) ∧
      (x ∉ L → ∀ y : Fin (q.eval x.length) → Bool,
        BoundedErrorAt encBits p
          (fun z => V ((z.1, List.ofFn y ++ z.2), adv z.1.length)) x false)

/-- **Merlin–Arthur with exact-length semantic advice** `length : ℕ → ℕ`
([Santhanam][Santhanam2009]): a language `L` lies in `MAWithAdvice length` when there
exist an advice family `adv` with `(adv n).length = length n`, proof-length and coin-length
polynomials `q, p` evaluated strictly at `|x|`, and a deterministic verifier `V ((x, yr), a)`
computed on `encMAWithAdviceInput` in time and space polynomial in `|(x, yr)|` (hence strictly
`poly(|x|)` on every valid `|yr| = q(|x|) + p(|x|)`, completely independent of `length |x|`),
satisfying completeness and soundness on actual advice-input pairs `(adv |x|, x)`.

**Sequential-tape model boundary:** Because `encMAWithAdviceInput` places `(x, yr)` sequentially
before unframed advice `a`, a verifier clocked in `poly(|(x, yr)|)` can read at most a
`poly(|x|)`-bit prefix of `adv |x|`. Thus `MAWithAdvice length` faithfully models Santhanam's
semantic-advice class [Santhanam2009] for `PolynomiallyBounded length` (every polynomially bounded
advice string is readable in full), while for superpolynomial `length` it collapses to `MA/poly`
rather than random-access `MA/exp` (in particular, superpolynomial zero-information dummy advice
cannot inflate `MA`, as witnessed by `mem_MA_of_zeroAdvice_superpoly`). -/
@[expose] def MAWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length = length n) ∧
    ∃ (q p : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool)
      (t s : ℕ → ℕ), PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpace V encMAWithAdviceInput encBool
        (fun z => t (encProd encBits encBits z.1).length)
        (fun z => s (encProd encBits encBits z.1).length) ∧
      IsMerlinArthurAdviceVerifier adv q p V L}

/-- Overriding a unary polynomial-time function on finitely many inputs `< N` remains unary
polynomial-time. -/
private theorem computableInPolyTime_override_lt (f g : ℕ → ℕ)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ∀ N : ℕ, ComputableInPolyTime (fun n => if n < N then f n else g n) encUnary encUnary
  | 0 => by simpa only [Nat.not_lt_zero, ↓reduceIte] using hg
  | N + 1 => by
    have ih := computableInPolyTime_override_lt f g hg N
    have heq : (fun n => if n < N + 1 then f n else g n) =
        (fun n => if decide (n = N) then f N else if n < N then f n else g n) := by
      funext n
      by_cases hlt : n < N
      · have hne : n ≠ N := by omega
        have hlt' : n < N + 1 := by omega
        simp only [hlt, hne, hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases hEq : n = N
        · subst hEq
          simp only [Nat.lt_succ_self, decide_true, ↓reduceIte]
        · have hnot : ¬ n < N + 1 := by omega
          simp only [hlt, hEq, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    exact (ComputableInPolyTime.decide_eq' .id' (.const N)).ite' (.const (f N)) ih

/-- Ignoring advice embeds `MA` into `MAWithAdvice length` for every length function. -/
theorem MA_subset_MAWithAdvice (length : ℕ → ℕ) : MA encBits ⊆ MAWithAdvice length := by
  rintro L ⟨q, p, V, hV, hL⟩
  let V' : (List Bool × List Bool) × List Bool → Bool := fun z => V z.1
  have hV'_poly : ComputableInPolyTime V' encMAWithAdviceInput encBool :=
    hV.comp (ComputableInPolyTime.fst _ _)
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix (encA := encProd encBits encBits) (encB := encBool)
      (cap := fun _ => 0) (.const 0) hV'_poly (fun _ _ => rfl)
  exact ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    q, p, V', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, hL⟩

/-- Zero-length semantic advice recovers ordinary `MA` on bit strings. -/
theorem MAWithAdvice_zero_eq_MA : MAWithAdvice (fun _ => 0) = MA encBits := by
  ext L
  refine ⟨?_, fun hL => MA_subset_MAWithAdvice (fun _ => 0) hL⟩
  rintro ⟨adv, hadv, q, p, V, t, _, ht, _, hV, hMA⟩
  have hV_poly := computableInPolyTime_of_inputClocked ht hV
  refine ⟨q, p, fun z => V (z, []), by polytime, fun w => ?_⟩
  have hnil : adv w.length = [] := List.length_eq_zero_iff.mp (hadv w.length)
  obtain ⟨hyes, hno⟩ := hMA w
  refine ⟨fun hw => ?_, fun hw y => ?_⟩
  · obtain ⟨y, hy⟩ := hyes hw
    exact ⟨y, hy.congr fun _ => by simp only [hnil]; rfl⟩
  · exact (hno hw y).congr fun _ => by simp only [hnil]; rfl

/-- Input-length-clocked deterministic polynomial time with exact-length advice lies in
`MAWithAdvice` unconditionally for every advice length `length : ℕ → ℕ` (including superpolynomial
schedules). -/
theorem PWithInputClockedAdvice_subset_MAWithAdvice (length : ℕ → ℕ) :
    PWithInputClockedAdvice encBits length ⊆ MAWithAdvice length := by
  rintro L ⟨adv, hadv, v, t, _, ht, _, hv, hL⟩
  obtain ⟨ct, dt, ht_le⟩ := polynomiallyBounded_iff_le.mp ht
  have hv_poly := computableInPolyTime_of_inputClocked ht hv
  let cap : List Bool × List Bool → ℕ := fun z => ct * (z.1.length + 1) ^ dt
  have hcap : ComputableInPolyTime cap (encProd encBits encBits) encUnary := by
    polytime [cap]
  let V' : (List Bool × List Bool) × List Bool → Bool :=
    fun (xyr, a) => v (xyr.1, a.take (cap xyr + 1))
  have hV'_poly : ComputableInPolyTime V' encMAWithAdviceInput encBool := by
    polytime [V']
  obtain ⟨k, State, hfin, tm, t', s', ht', hs', htm'⟩ :=
    computableInTimeAndSpace_boundedPrefix (encA := encProd encBits encBits) (encB := encBool)
      hcap hV'_poly fun z raw => by
        simp only [V', List.take_take, Nat.min_self]
  refine ⟨adv, hadv, 0, 0, V', t', s', ht', hs', ⟨k, State, hfin, tm, htm'⟩, fun x => ?_⟩
  have hLx : x ∈ L ↔ v (x, adv x.length) = true := by simpa only [encBits_apply] using hL x
  have hV'_eval : V' ((x, []), adv x.length) = v (x, adv x.length) :=
    inputClocked_eq_take_of_le hv x (adv x.length) ((ht_le x.length).trans (Nat.le_succ _))
  constructor
  · intro hxL
    refine ⟨fun _ => false, ?_⟩
    simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, List.ofFn_zero,
      List.append_nil, hV'_eval, hLx.1 hxL, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    omega
  · intro hxL y
    have hvfalse : v (x, adv x.length) = false :=
      Bool.eq_false_iff.2 fun h => hxL (hLx.2 h)
    simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, List.ofFn_zero,
      List.append_nil, hV'_eval, hvfalse, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    omega

/-- Deterministic polynomial time with polynomially bounded exact-length advice lies in
`MAWithAdvice`. The `PolynomiallyBounded length` hypothesis is necessary because `PWithAdvice`
clocks in the complete encoded pair length `poly(|x| + length |x|)`, whereas `MAWithAdvice` clocks
strictly in `poly(|x|)`. -/
theorem PWithAdvice_subset_MAWithAdvice {length : ℕ → ℕ} (hlen : PolynomiallyBounded length) :
    PWithAdvice length ⊆ MAWithAdvice length :=
  PWithAdvice_eq_PWithInputClockedAdvice hlen ▸ PWithInputClockedAdvice_subset_MAWithAdvice length

/-- Given an advice verifier `V` clocked in polynomial time `t(|(x, yr)|)` and a superpolynomial
advice length `length`, produces a polynomial-time advice generator `g` whose output agrees with
`List.replicate (length |x|) false` on every `(x, yr)` with `|yr| = bound.eval |x|`. -/
private theorem exists_polyTime_zeroAdvice_cap {length : ℕ → ℕ}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (bound : Polynomial ℕ)
    {V : (List Bool × List Bool) × List Bool → Bool} {t s : ℕ → ℕ}
    (ht : PolynomiallyBounded t)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length)) :
    ∃ g : List Bool × List Bool → List Bool,
      ComputableInPolyTime (fun z => V (z, g z)) (encProd encBits encBits) encBool ∧
      ∀ x yr : List Bool, yr.length = bound.eval x.length →
        V ((x, yr), List.replicate (length x.length) false) = V ((x, yr), g (x, yr)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  let Bpoly : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C 2 * Polynomial.X + 1 + bound + 1) ^ d
  have hBpoly_eval (n : ℕ) : Bpoly.eval n = c * (2 * n + 1 + bound.eval n + 1) ^ d := by
    simp [Bpoly]
  obtain ⟨N, hN⟩ := hsuper Bpoly.eval (PolynomiallyBounded.polynomial_eval Bpoly)
  let capLen : ℕ → ℕ := fun n => if n < N then length n else Bpoly.eval n
  have hcapLen : ComputableInPolyTime capLen encUnary encUnary :=
    computableInPolyTime_override_lt length Bpoly.eval (ComputableInPolyTime.unary_eval Bpoly) N
  let g : List Bool × List Bool → List Bool := fun z => List.replicate (capLen z.1.length) false
  have hg : ComputableInPolyTime g (encProd encBits encBits) encBits := by
    have _ : ComputableInPolyTime (fun z : List Bool × List Bool => capLen z.1.length)
        (encProd encBits encBits) encUnary :=
      hcapLen.comp (by polytime)
    polytime [g]
  have hV_poly := computableInPolyTime_of_inputClocked ht hV
  refine ⟨g, by polytime, fun x yr hyr => ?_⟩
  dsimp only [g, capLen]
  split_ifs with hxlt
  · rfl
  · have hge : Bpoly.eval x.length ≤ length x.length := hN x.length (Nat.le_of_not_lt hxlt)
    have htake : (List.replicate (length x.length) false).take (Bpoly.eval x.length) =
        List.replicate (Bpoly.eval x.length) false := by
      rw [List.take_replicate, Nat.min_eq_left hge]
    rw [← htake]
    refine (inputClocked_eq_take_of_le hV (x, yr) _ ?_).symm
    have hlen : (encProd encBits encBits (x, yr)).length =
        2 * x.length + 1 + bound.eval x.length := by
      simp only [length_encProd, encBits_apply, hyr]
    rw [hlen, hBpoly_eval]
    exact hcd _

/-- **No superpolynomial dummy-advice inflation**: if a language `L` is witnessed in
`MAWithAdvice length` using zero-information dummy advice `fun n => List.replicate (length n) false`
for any superpolynomial `length` (eventually dominating every polynomial), then `L ∈ MA encBits`.
This rules out the pair-length clocking defect in which dummy quasipolynomial
advice would inflate `MA` to `MAQP ⊇ DTIME(2^{O(log² n)})`. -/
theorem mem_MA_of_zeroAdvice_superpoly {length : ℕ → ℕ} {L : Set (List Bool)}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (q p : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool)
    (t s : ℕ → ℕ) (ht : PolynomiallyBounded t)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    (hMA : IsMerlinArthurAdviceVerifier (fun n => List.replicate (length n) false) q p V L) :
    L ∈ MA encBits := by
  obtain ⟨g, hVg, hagree⟩ := exists_polyTime_zeroAdvice_cap hsuper (q + p) ht hV
  refine ⟨q, p, fun z => V (z, g z), hVg, fun x => ?_⟩
  constructor
  · intro hxL
    obtain ⟨y, hy⟩ := (hMA x).1 hxL
    exact ⟨y, hy.congr fun r => hagree x (List.ofFn y ++ List.ofFn r)
      (by rw [List.length_append, List.length_ofFn, List.length_ofFn, Polynomial.eval_add]; rfl)⟩
  · intro hxL y
    exact ((hMA x).2 hxL y).congr fun r => hagree x (List.ofFn y ++ List.ofFn r)
      (by rw [List.length_append, List.length_ofFn, List.length_ofFn, Polynomial.eval_add]; rfl)

/-- Deterministic specialization (`q = 0`, `p = 0`) of `mem_MA_of_zeroAdvice_superpoly`: any
language decided by a `0`-proof, `0`-coin `MAWithAdvice length` verifier using zero-information
superpolynomial dummy advice lies in `P encBits`. -/
theorem mem_P_of_det_zeroAdvice_superpoly {length : ℕ → ℕ} {L : Set (List Bool)}
    (hsuper : ∀ P : ℕ → ℕ, PolynomiallyBounded P → ∃ N, ∀ n ≥ N, P n ≤ length n)
    (V : (List Bool × List Bool) × List Bool → Bool)
    (t s : ℕ → ℕ) (ht : PolynomiallyBounded t)
    (hV : ComputableInTimeAndSpace V encMAWithAdviceInput encBool
      (fun z => t (encProd encBits encBits z.1).length)
      (fun z => s (encProd encBits encBits z.1).length))
    (hMA : IsMerlinArthurAdviceVerifier (fun n => List.replicate (length n) false) 0 0 V L) :
    L ∈ P encBits := by
  obtain ⟨g, hVg, hagree⟩ := exists_polyTime_zeroAdvice_cap hsuper 0 ht hV
  have hV0 : ComputableInPolyTime (fun x : List Bool => V ((x, []), g (x, []))) encBits encBool :=
    hVg.comp (ComputableInPolyTime.id'.prod (.const []))
  refine ⟨fun x => V ((x, []), g (x, [])), hV0, fun x => ?_⟩
  dsimp only
  rw [← hagree x [] (by simp)]
  constructor
  · intro hxL
    obtain ⟨y, hy⟩ := (hMA x).1 hxL
    by_contra h
    simp [BoundedErrorAt, h] at hy
  · intro htrue
    by_contra hxL
    have hy := (hMA x).2 hxL (fun _ => false)
    simp [BoundedErrorAt, htrue] at hy

end MAWithAdvice

end Cslib.Complexity
