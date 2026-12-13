/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.RP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PerfectCompleteness
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Q′ and Arthur–Merlin games

If Q′ holds, then `AM ∩ coAM = BPP` and `NP ∩ coAM = RP` ([FennerFortnowNaikRogers2003], 1995
version, Theorem 12). For a problem `L` in `AM ∩ coAM`, take Arthur–Merlin verifiers for `L` and for
its complement with perfect completeness (`Cslib.Complexity.AM_eq_AMOne`), repeated once so that
their soundness error is at most one third. On every random string, one of the two verifiers has an
accepted reply, so "a reply accepted by the first verifier, tagged `true`, or a reply accepted by
the second, tagged `false`" is a total search problem. Under Q′ its first bit is computable, and it
is wrong only on random strings on which the wrong verifier has an accepted reply, which is at most
a third of them. For `NP ∩ coAM` the first verifier is replaced by an NP verifier, which
never accepts on non-members, so the error is one-sided.

Both verifiers read prefixes of one random string, and counting by prefixes
(`Cslib.BitString.mul_two_pow_le_mul_card_filter_take`) transfers their soundness to it. The
source's proof (Appendix C, p. 15) invokes Q to obtain a whole computation; only its first bit is
used, so Q′ suffices, and that is what is assumed here.

Instances are words (`encBits`), as in the source. Q′ is assumed relative to an oracle in `P`,
which includes the unrelativized statement, since the probabilistic classes are unrelativized.

The theorem number cited here is that of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*.

## Main results

* `Cslib.Complexity.PropositionQ'.AM_inter_coAM_eq_BPP`.
* `Cslib.Complexity.PropositionQ'.NP_inter_coAM_eq_RP`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Finset

variable {O : Set (List Bool)}

/-- **A decider choosing between two kinds of witnesses.** Suppose that on every instance `x`
and random string `r` of length `N`, a witness of length `L₁` accepted by `C₁` or a witness of
length `L₂` accepted by `C₂` exists. Under Q′, a polynomial-time function `D` finds out which: on
such inputs, `D (x, r) = true` only if a `C₁`-witness exists, and `D (x, r) = false` only if a
`C₂`-witness exists. -/
private theorem PropositionQ'.exists_choice (hQ : PropositionQ' O) (hO : O ∈ P encBits)
    {N L₁ L₂ : Polynomial ℕ} {C₁ C₂ : (List Bool × List Bool) × List Bool → Bool}
    (hC₁ : ComputableInPolyTime C₁ (encProd (encProd encBits encBits) encBits) encBool)
    (hC₂ : ComputableInPolyTime C₂ (encProd (encProd encBits encBits) encBits) encBool)
    (htot : ∀ x r : List Bool, r.length = N.eval x.length →
      (∃ m, m.length = L₁.eval x.length ∧ C₁ ((x, r), m) = true) ∨
        ∃ m, m.length = L₂.eval x.length ∧ C₂ ((x, r), m) = true) :
    ∃ D : List Bool × List Bool → Bool,
      ComputableInPolyTime D (encProd encBits encBits) encBool ∧
      ∀ x r : List Bool, r.length = N.eval x.length →
        (D (x, r) = true → ∃ m, m.length = L₁.eval x.length ∧ C₁ ((x, r), m) = true) ∧
        (D (x, r) = false → ∃ m, m.length = L₂.eval x.length ∧ C₂ ((x, r), m) = true) := by
  classical
  -- At `delimit x ++ r`: a `C₁`-witness tagged `true`, or a `C₂`-witness tagged `false`.
  let Sb : List Bool × List Bool → Bool := fun yw =>
    if (dropDelimited yw.1).length = N.eval (undelimit yw.1).length then
      !yw.2.isEmpty && if yw.2.headD false then
        decide (yw.2.tail.length = L₁.eval (undelimit yw.1).length) &&
          C₁ ((undelimit yw.1, dropDelimited yw.1), yw.2.tail)
      else
        decide (yw.2.tail.length = L₂.eval (undelimit yw.1).length) &&
          C₂ ((undelimit yw.1, dropDelimited yw.1), yw.2.tail)
    else yw.2.isEmpty
  have hS : (fun y w => Sb (y, w) = true) ∈ TFNPWithOracle O encBits := by
    refine ⟨mem_FNPWithOracle.2
        ⟨⟨1 + L₁ + L₂, fun y w hw => ?_⟩, Sb, ?_, fun y w => Iff.rfl⟩, fun y => ?_⟩
    · have hx := Encoding.length_undelimit_le y
      have h1 := L₁.eval_mono hx
      have h2 := L₂.eval_mono hx
      simp only [Sb] at hw
      simp only [encBits_apply, Polynomial.eval_add,
        Polynomial.eval_one]
      have := List.length_tail (l := w)
      split_ifs at hw with hr hb
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq] at hw
        omega
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq] at hw
        omega
      · simp only [List.isEmpty_iff] at hw
        simp [hw]
    · exact ComputableInPolyTime.computableInPolyTimeWithOracle (by unfold Sb; fun_prop) O
    · by_cases hr : (dropDelimited y).length = N.eval (undelimit y).length
      · rcases htot _ _ hr with ⟨m, hm, hC⟩ | ⟨m, hm, hC⟩
        · exact ⟨true :: m, by simp [Sb, hr, hm, hC]⟩
        · exact ⟨false :: m, by simp [Sb, hr, hm, hC]⟩
      · exact ⟨[], by simp [Sb, hr]⟩
  obtain ⟨g, hg, hgS⟩ := propositionQ'_iff_TFNP.1 hQ _ hS
  have hg' := (hg.computableInPolyTime hO).comp' (ComputableInPolyTime.id'.of_enc_eq fun _ => rfl :
    ComputableInPolyTime (fun xr : List Bool × List Bool => delimit xr.1 ++ xr.2)
      (encProd encBits encBits) encBits)
  refine ⟨fun xr => (g (delimit xr.1 ++ xr.2)).headD false,
    (by fun_prop : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits
      encBool).comp' hg', fun x r hr => ?_⟩
  obtain ⟨w, hw, hwg⟩ := hgS (delimit x ++ r)
  simp only [Sb, undelimit_delimit_append, dropDelimited_delimit_append, hr, ↓reduceIte,
    Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw.1
  have hD : (g (delimit x ++ r)).headD false = b := by
    rw [← hwg]
    rfl
  simp only [hD]
  cases b
  · simp only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at hw
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => ⟨w, of_decide_eq_true hw.2.1, hw.2.2⟩⟩
  · simp only [List.headD_cons, List.tail_cons, ↓reduceIte, Bool.and_eq_true] at hw
    exact ⟨fun _ => ⟨w, of_decide_eq_true hw.2.1, hw.2.2⟩, fun h => absurd h (by decide)⟩

/-- **Under Q′, `AM ∩ coAM = BPP`** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 12 (a)),
for Q′ relative to an oracle in `P`, in particular without an oracle. -/
theorem PropositionQ'.AM_inter_coAM_eq_BPP (hQ : PropositionQ' O) (hO : O ∈ P encBits) :
    AM encBits ∩ coAM encBits = BPP encBits := by
  classical
  refine Set.Subset.antisymm ?_ fun L hL => ⟨BPP_subset_AM hL, BPP_subset_AM (compl_mem_BPP hL)⟩
  rintro L ⟨hL, hL'⟩
  obtain ⟨p₁, q₁, V₁, hV₁, h₁⟩ := AM_subset_AMOne hL
  obtain ⟨p₂, q₂, V₂, hV₂, h₂⟩ := AM_subset_AMOne hL'
  let W₁ := arthurMerlinRepeat encBits 1 p₁ q₁ V₁
  let W₂ := arthurMerlinRepeat encBits 1 p₂ q₂ V₂
  have hW₁ : ComputableInPolyTime W₁ (encProd encBits encBits) encBool :=
    computableInPolyTime_arthurMerlinRepeat hV₁ 1 p₁ q₁
  have hW₂ : ComputableInPolyTime W₂ (encProd encBits encBits) encBool :=
    computableInPolyTime_arthurMerlinRepeat hV₂ 1 p₂ q₂
  let P₁ : Polynomial ℕ := 2 * 1 * p₁
  let P₂ : Polynomial ℕ := 2 * 1 * p₂
  let N : Polynomial ℕ := P₁ + P₂
  -- The two verifiers read prefixes of one random string.
  obtain ⟨D, hD, hDC⟩ := hQ.exists_choice hO (N := N) (L₁ := 2 * 1 * q₁) (L₂ := 2 * 1 * q₂)
    (C₁ := fun xrm => W₁ (xrm.1.1, xrm.1.2.take (P₁.eval xrm.1.1.length) ++ xrm.2))
    (C₂ := fun xrm => W₂ (xrm.1.1, xrm.1.2.take (P₂.eval xrm.1.1.length) ++ xrm.2))
    (by fun_prop) (by fun_prop) fun x r hr => by
      by_cases hx : x ∈ L
      · have hf := BitString.ofFn_ofList (n := P₁.eval x.length) (word := r.take (P₁.eval x.length))
          (by simp only [List.length_take, hr, N, Polynomial.eval_add]; omega)
        obtain ⟨m, hm⟩ := (h₁.arthurMerlinRepeat_one_perfect x).1 hx (BitString.ofList _ _)
        exact .inl ⟨List.ofFn m, List.length_ofFn, by rw [← hf]; exact hm⟩
      · have hf := BitString.ofFn_ofList (n := P₂.eval x.length) (word := r.take (P₂.eval x.length))
          (by simp only [List.length_take, hr, N, Polynomial.eval_add]; omega)
        obtain ⟨m, hm⟩ := (h₂.arthurMerlinRepeat_one_perfect x).1 hx (BitString.ofList _ _)
        exact .inr ⟨List.ofFn m, List.length_ofFn, by rw [← hf]; exact hm⟩
  refine ⟨N, D, hD, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- On members the answer is wrong only where `W₂` has an accepted reply.
    refine (BitString.mul_two_pow_le_mul_card_filter_take (K := N.eval x.length)
      (by simp only [N, P₁, P₂, Polynomial.eval_add, encBits_apply]; omega)
      (fun u => ∀ y : Fin ((2 * 1 * q₂).eval x.length) → Bool, W₂ (x, u ++ List.ofFn y) = false)
      ((h₂.arthurMerlinRepeat_one_perfect x).2 (by simpa using hx))).trans
      (Nat.mul_le_mul_left _ (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hD'
    obtain ⟨m, hm, hW⟩ := (hDC x _ List.length_ofFn).2 (by simpa using hD')
    have hy := hr (BitString.ofList _ m)
    simp only [encBits_apply] at hy hm
    rw [BitString.ofFn_ofList hm] at hy
    exact absurd (hy.symm.trans hW) Bool.false_ne_true
  · -- On non-members the answer is wrong only where `W₁` has an accepted reply.
    refine (BitString.mul_two_pow_le_mul_card_filter_take (K := N.eval x.length)
      (by simp only [N, P₁, P₂, Polynomial.eval_add, encBits_apply]; omega)
      (fun u => ∀ y : Fin ((2 * 1 * q₁).eval x.length) → Bool, W₁ (x, u ++ List.ofFn y) = false)
      ((h₁.arthurMerlinRepeat_one_perfect x).2 hx)).trans
      (Nat.mul_le_mul_left _ (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hD'
    obtain ⟨m, hm, hW⟩ := (hDC x _ List.length_ofFn).1 (by simpa using hD')
    have hy := hr (BitString.ofList _ m)
    simp only [encBits_apply] at hy hm
    rw [BitString.ofFn_ofList hm] at hy
    exact absurd (hy.symm.trans hW) Bool.false_ne_true

/-- **Under Q′, `NP ∩ coAM = RP`** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 12 (b)),
for Q′ relative to an oracle in `P`, in particular without an oracle. -/
theorem PropositionQ'.NP_inter_coAM_eq_RP (hQ : PropositionQ' O) (hO : O ∈ P encBits) :
    NP encBits ∩ coAM encBits = RP encBits := by
  classical
  refine Set.Subset.antisymm ?_ fun L hL =>
    ⟨RP_subset_NP hL, BPP_subset_AM (compl_mem_BPP (RP_subset_BPP hL))⟩
  rintro L ⟨hLNP, hL'⟩
  obtain ⟨pw, VW, hVW, hLW⟩ := mem_NP.1 hLNP
  obtain ⟨p₂, q₂, V₂, hV₂, h₂⟩ := AM_subset_AMOne hL'
  let W₂ := arthurMerlinRepeat encBits 1 p₂ q₂ V₂
  have hW₂ : ComputableInPolyTime W₂ (encProd encBits encBits) encBool :=
    computableInPolyTime_arthurMerlinRepeat hV₂ 1 p₂ q₂
  let N : Polynomial ℕ := 2 * 1 * p₂
  -- An NP certificate tagged `true`, or a reply accepted by `W₂` tagged `false`.
  obtain ⟨D, hD, hDC⟩ := hQ.exists_choice hO (N := N) (L₁ := pw) (L₂ := 2 * 1 * q₂)
    (C₁ := fun xrm => VW (xrm.1.1, xrm.2))
    (C₂ := fun xrm => W₂ (xrm.1.1, xrm.1.2 ++ xrm.2))
    (hVW.comp' (by fun_prop)) (by fun_prop) fun x r hr => by
      by_cases hx : x ∈ L
      · obtain ⟨c, hc, hVc⟩ := (hLW x).1 hx
        exact .inl ⟨c, hc, hVc⟩
      · obtain ⟨m, hm⟩ := (h₂.arthurMerlinRepeat_one_perfect x).1 hx (BitString.ofList _ r)
        exact .inr ⟨List.ofFn m, List.length_ofFn, by rw [← BitString.ofFn_ofList hr]; exact hm⟩
  refine ⟨N, D, hD, fun x => ⟨fun hx => ?_, fun hx r => ?_⟩⟩
  · -- On members the answer is `false` only where `W₂` has an accepted reply.
    have hcount := ((h₂.arthurMerlinRepeat_one_perfect x).2 (by simpa using hx)).trans
      (Nat.mul_le_mul_left 3 (card_le_card (t := univ.filter fun r : Fin (N.eval x.length) →
        Bool => D (x, List.ofFn r) = true) fun r hr => ?_))
    · change 2 ^ N.eval x.length ≤ 2 * acceptCount D x (N.eval x.length)
      unfold acceptCount
      simp only [encBits_apply, N] at hcount ⊢
      omega
    · obtain ⟨-, hr⟩ := Finset.mem_filter.1 hr
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra hD'
      obtain ⟨m, hm, hW⟩ := (hDC x _ List.length_ofFn).2 (by simpa using hD')
      have hy := hr (BitString.ofList _ m)
      rw [BitString.ofFn_ofList (n := (2 * 1 * q₂).eval (encBits x).length) hm] at hy
      exact absurd (hy.symm.trans hW) Bool.false_ne_true
  · -- On non-members there is no NP certificate, so the answer is `false`.
    by_contra hD'
    obtain ⟨c, hc, hVc⟩ := (hDC x _ List.length_ofFn).1 (by simpa using hD')
    exact hx ((hLW x).2 ⟨c, hc, hVc⟩)

end Cslib.Complexity
