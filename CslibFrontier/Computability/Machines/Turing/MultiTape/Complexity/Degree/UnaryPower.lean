/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
# Quantitative unary powers

The native arithmetic adds unary words by concatenation, forms products by repeated
addition, and iterates multiplication a fixed number of times. The exact unary output
length keeps the degree bound on the next multiplication independent of prior work.

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.unary_pow_degree`: a fixed exponent `d`
  uses time and workspace degree at most `3 * d + 1` with unary output of degree `d`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

private theorem foldl_add_constant (bits : List Bool) (a s : ℕ) :
    bits.foldl (fun value _ => value + a) s = s + bits.length * a := by
  induction bits generalizing s with
  | nil => simp
  | cons b bits ih =>
    simp only [List.foldl_cons, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem unary_mul_degree :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2) (encProd encUnary encUnary) encUnary 3 2 := by
  let ein := encProd encUnary encUnary
  let size (p : ℕ × ℕ) := (ein p).length
  let B (p : ℕ × ℕ) := p.1 * p.2
  let args := encProd (encProd encUnary encUnary) encBool
  have hlist : ComputableInDegree (fun p : ℕ × ℕ => List.replicate p.2 true) ein encBits 1 1 :=
    (snd encUnary encUnary).of_enc_eq fun _ => rfl
  have hstep : ComputableInDegree (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.1)
      args encUnary 1 1 :=
    ((snd encUnary encUnary).unaryAdd (fst encUnary encUnary) (d := 1) (e := 1)
      le_rfl le_rfl).comp (fst (encProd encUnary encUnary) encBool)
  have hBnd (p : ℕ × ℕ) (i : ℕ) :
      ((List.replicate p.2 true).take i).foldl (fun v _ => v + p.1) 0 ≤ B p := by
    simp only [foldl_add_constant, List.length_take, List.length_replicate, Nat.zero_add, B]
    rw [Nat.mul_comm _ p.1]
    exact Nat.mul_le_mul_left p.1 (min_le_right ..)
  have ha : DegreeBounded size (fun p => p.1) 1 :=
    DegreeBounded.self.mono fun p => by
      simp [ein, size, encUnary_apply]
      omega
  have hb : DegreeBounded size (fun p => p.2) 1 :=
    DegreeBounded.self.mono fun p => by simp [ein, size, encUnary_apply]
  have h : ComputableInDegree (fun p : ℕ × ℕ =>
      (List.replicate p.2 true).foldl (fun v _ => v + p.1) 0) ein encUnary 3 2 :=
    foldlWith (step := fun a v (_ : Bool) => v + a) (encA := encBool)
      (fst encUnary encUnary) hlist (const (encMid := encUnary) 0) hstep
      (B := B) (b := 2) (ha.mul hb) (fun p i _ => by simpa [encUnary_apply] using hBnd p i)
  exact h.of_enc_eq fun q => by
    simp only [foldl_add_constant, List.length_replicate, Nat.zero_add, Nat.mul_comm]

/-- A fixed power of a unary input has a native time and space certificate with degree
at most three times the power plus one. Its unary output retains the power's degree bound. -/
theorem unary_pow_degree (d : ℕ) :
    ComputableInDegree (fun n : ℕ => n ^ d) encUnary encUnary (3 * d + 1) d := by
  induction d with
  | zero => simpa only [pow_zero, Nat.mul_zero, Nat.zero_add] using
      (const (encIn := encUnary) (encMid := encUnary) 1)
  | succ d ih =>
    have h := unary_mul_degree.comp (ih.prod (id' (enc := encUnary)))
    have hm (n : ℕ) : (fun p : ℕ × ℕ => p.1 * p.2) (n ^ d, n) = n ^ (d + 1) :=
      (pow_succ n d).symm
    have hd : max (max (3 * d + 1) 1) (max d 1 * 3) ≤ 3 * (d + 1) + 1 := by
      rw [max_le_iff, max_le_iff]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases le_total d 1 with hlow | hhigh
      · rw [max_eq_right hlow]
        omega
      · rw [max_eq_left hhigh]
        omega
    refine ⟨(h.mono hd le_rfl |>.of_enc_eq fun n => congrArg encUnary (hm n).symm).1,
      1, fun n => ?_⟩
    simp only [encUnary_apply, List.length_replicate, Nat.one_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ n) _

end Turing.MultiTapeTM.ComputableInDegree
