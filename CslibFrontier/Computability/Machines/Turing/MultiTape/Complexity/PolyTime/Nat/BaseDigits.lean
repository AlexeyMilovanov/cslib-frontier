/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time fixed-length base-`B` digit expansion

Certifies polynomial-time computation of `Cslib.Radix.baseDigits B L idx` on multi-tape Turing
machines in two calling conventions:

* `Turing.MultiTapeTM.ComputableInPolyTime.baseDigits`: binary base `B`, unary length `L`, and
  binary index `idx`, returning a framed list of binary digits (`encList encNat`).
* `Turing.MultiTapeTM.ComputableInPolyTime.baseDigits_unary`: fixed base `B`, unary
  length `L`, and unary index `idx`, returning a framed list of unary digits (`encList encUnary`).

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.baseDigits`,
  `Turing.MultiTapeTM.ComputableInPolyTime.baseDigits'`: polynomial-time binary-radix expansion
  and its compositional `@[fun_prop]` form.
* `Turing.MultiTapeTM.ComputableInPolyTime.baseDigits_unary`: polynomial-time fixed-base unary
  expansion.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_mod'

/-- Computing little-endian base-`B` digits `Cslib.Radix.baseDigits B L idx` runs in polynomial
time in binary `B`, unary `L`, and binary `idx`. -/
theorem baseDigits :
    ComputableInPolyTime (fun ((B, L), idx) => Cslib.Radix.baseDigits B L idx)
      (encProd (encProd encNat encUnary) encNat) (encList encNat) := by
  let encIn := encProd (encProd encNat encUnary) encNat
  let encSt := encProd encNat (encList encNat)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => (p.1.2.1 / p.1.1, p.1.2.2 ++ [p.1.2.1 % p.1.1]))
      (encProd (encProd encNat encSt) encUnary) encSt := by
    polytime
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encSt)
    (encL := encList encUnary) (encP := encNat)
    (par := fun q => q.1.1) (list := fun q => List.range q.1.2)
    (init := fun q => (q.2, ([] : List ℕ)))
    (step := fun B st _ => (st.1 / B, st.2 ++ [st.1 % B]))
    (by polytime) (by polytime) (by polytime) hstep
    (invariant := fun q consumed st =>
      st.1 ≤ q.2 ∧ st.2.length = consumed.length ∧ ∀ a ∈ st.2, a ≤ q.2)
    (fun _ => ⟨le_rfl, rfl, by simp⟩)
    (fun q consumed st _ _ hinv => by
      refine ⟨(Nat.div_le_self _ _).trans hinv.1, by simp [hinv.2.1], fun a ha => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hinv.2.2 a ha
      · exact (Nat.mod_le _ _).trans hinv.1)
    (size := fun q => 2 * (encNat q.2).length + 1 + q.1.2 * (2 * (encNat q.2).length + 1))
    (by growth_poly)
    (fun q consumed st hpre hinv => by
      have hlen : st.2.length ≤ q.1.2 := by
        rw [hinv.2.1]
        simpa only [List.length_range] using hpre.length_le
      have h1 : (encNat st.1).length ≤ (encNat q.2).length := length_encNat_mono hinv.1
      have h2 : (encList encNat st.2).length ≤ q.1.2 * (2 * (encNat q.2).length + 1) :=
        length_encList_le_mul encNat hlen fun a ha => length_encNat_mono (hinv.2.2 a ha)
      enc_len [encSt])).1
  exact hfold.snd'

/-- Compositional polynomial-time certificate for `Cslib.Radix.baseDigits` with binary base,
unary length, and binary index. -/
@[fun_prop]
theorem baseDigits' {γ : Type} {encIn : γ ↪ List Bool} {B L idx : γ → ℕ}
    (hB : ComputableInPolyTime B encIn encNat)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => Cslib.Radix.baseDigits (B x) (L x) (idx x))
      encIn (encList encNat) :=
  baseDigits.comp ((hB.prod hL).prod hidx)

/-- Computing little-endian base-`p` digits `Cslib.Radix.baseDigits p (w x) (c x)` runs in
polynomial time for any fixed base `p` and unary `w`, `c`, returning unary digits. -/
theorem baseDigits_unary {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ)
    {w c : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => Cslib.Radix.baseDigits p (w x) (c x)) encIn
      (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × (ℕ × List ℕ)) × ℕ => (q.1.2.1 / p, q.1.2.2 ++ [q.1.2.1 % p]))
      (encProd (encProd encIn (encProd encUnary (encList encUnary))) encUnary)
      (encProd encUnary (encList encUnary)) := by
    polytime
  exact (snd encUnary (encList encUnary)).comp
    (foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hc.prod (const [])) ⟨range.comp hw, hstep, inferInstance, inferInstance⟩
      (growth := fun _ => 3) ⟨.const _, fun _ st _ _ => by
        have hdm : st.1 / p + st.1 % p ≤ st.1 := by
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · simp
          · have h1 : st.1 / p ≤ p * (st.1 / p) := Nat.le_mul_of_pos_left _ hp
            have h2 := Nat.div_add_mod st.1 p
            omega
        enc_len [encList_append]⟩)

end Turing.MultiTapeTM.ComputableInPolyTime
