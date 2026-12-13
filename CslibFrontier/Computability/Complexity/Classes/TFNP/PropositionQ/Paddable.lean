/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Q and paddable degrees

If Q holds, a one-one reduction from a paddable language can be made length increasing
([FennerFortnowNaikRogers2003], 1995 version, Theorem 11: every one-one paddable degree is a one-one
length-increasing degree). For a one-one reduction `f` of `A` to `B` and the padding `pad` of `A`,
the instances `f (pad x (delimit (encA x) ++ u))` for the `2 ^ (n + 2)` words `u` of length `n + 2`,
where `n` is the length of the encoding of `x`, are pairwise distinct, and fewer than `2 ^ (n + 1)`
words have length at most `n`. So one of them is longer than `x`, and Q finds such a `u` in
polynomial time (`Cslib.Complexity.PropositionQ.polyTimeLengthIncreasingOneOneReducible`). The
padding carries the encoding of `x`, which makes the new reduction one-one. The search problem is
posed on all words `w` in place of `encA x`, with the reduction extended to them
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_bits_extension`); at a word that encodes no
instance, two padding words with the same image are also a solution, so no decoder is needed.

The library's paddability (`Cslib.Complexity.Paddable`) recovers the padding word, while the source
asks that the padding function be invertible in both arguments; carrying `encA x` in the padding
word makes up for the difference. The source's languages are languages of words; here instances
may be of any type with an encoding. Q is assumed relative to an oracle in `P`, which includes the
unrelativized statement.

The theorem number cited here is that of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; the 2003 journal numbering is not
checked.

## Main results

* `Cslib.Complexity.PropositionQ.polyTimeLengthIncreasingOneOneReducible`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- Among the `2 ^ (n + 2)` words of length `n + 2`, some has an image longer than `n`, or two
distinct ones have the same image: fewer than `2 ^ (n + 1)` words have length at most `n`. -/
private theorem exists_long_or_collision (φ : List Bool → List Bool) (n : ℕ) :
    (∃ u, u.length = n + 2 ∧ n < (φ u).length) ∨
      ∃ u u', u.length = n + 2 ∧ u'.length = n + 2 ∧ u ≠ u' ∧ φ u = φ u' := by
  classical
  refine (em _).imp id fun h => ?_
  push Not at h
  obtain ⟨u, hu, u', hu', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := BitString.wordsOfLength (n + 2)) (t := BitString.shortWords n) (f := φ)
    (by
      rw [BitString.card_wordsOfLength]
      exact (BitString.card_shortWords_lt n).trans (Nat.pow_lt_pow_right (by norm_num)
        (by omega)))
    (fun u hu => BitString.mem_shortWords.2 (h u (BitString.mem_wordsOfLength.1 hu)))
  exact ⟨u, u', BitString.mem_wordsOfLength.1 hu, BitString.mem_wordsOfLength.1 hu', hne, heq⟩

/-- **Under Q, one-one reductions from paddable languages can be made length increasing**
([FennerFortnowNaikRogers2003], 1995 version, Theorem 11), for Q relative to an oracle in `P`, in
particular without an oracle. -/
theorem PropositionQ.polyTimeLengthIncreasingOneOneReducible {O : Set (List Bool)}
    (hQ : PropositionQ O) (hO : O ∈ P encBits) (hA : Paddable encA A)
    (h : PolyTimeOneOneReducible encA encB A B) :
    PolyTimeLengthIncreasingOneOneReducible encA encB A B := by
  classical
  obtain ⟨pad, unpad, hpad, -, hunpad_pad, hpadA⟩ := hA
  obtain ⟨f, ⟨hf, hfinj⟩, hfAB⟩ := h
  -- The image of `x` padded with `delimit (encA x) ++ u`.
  let img : α → List Bool → β := fun x u => f (pad x (delimit (encA x) ++ u))
  have henc : ComputableInPolyTime (fun x : α => encA x) encA encBits :=
    (ComputableInPolyTime.id' (encIn := encA)).encoding_comp
  have himg : ComputableInPolyTime (fun xu : α × List Bool => img xu.1 xu.2)
      (encProd encA encBits) encB :=
    hf.comp' (hpad.comp' (g := fun xu : α × List Bool => (xu.1, delimit (encA xu.1) ++ xu.2))
      (by fun_prop))
  have himg_inj : ∀ x, Function.Injective (img x) := fun x u u' h => by
    have := congrArg unpad (hfinj h)
    simpa [hunpad_pad] using this
  -- The encoded image, extended to all words `w` in place of `encA x`.
  obtain ⟨F, hF, hFimg⟩ := himg.exists_bits_extension
  let G : List Bool → List Bool → List Bool := fun w u => F (encProd encBits encBits (w, u))
  have hG : ComputableInPolyTime (fun wu : List Bool × List Bool => G wu.1 wu.2)
      (encProd encBits encBits) encBits := hF.comp (ComputableInPolyTime.of_eq fun _ => rfl)
  have hGenc (x : α) (u : List Bool) : G (encA x) u = encB (img x u) := hFimg (x, u)
  -- At `w`, a padding word of length `n + 2` with a long image, or two colliding ones.
  let R : List Bool → List Bool → Prop := fun w v =>
    (v.length = w.length + 2 ∧ w.length < (G w v).length) ∨
      (v.length = 2 * (w.length + 2) ∧ v.take (w.length + 2) ≠ v.drop (w.length + 2) ∧
        G w (v.take (w.length + 2)) = G w (v.drop (w.length + 2)))
  have hR : R ∈ TFNPWithOracle O encBits := by
    refine ⟨mem_FNPWithOracle.2
        ⟨⟨2 * Polynomial.X + 4, fun w v h => ?_⟩, fun wv => decide (R wv.1 wv.2), ?_,
      fun w v => by simp⟩, fun w => ?_⟩
    · simp only [encBits_apply, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      rcases h with h | h <;> omega
    · refine ComputableInPolyTime.computableInPolyTimeWithOracle ?_ O
      have h₁ := hG.comp' (encIn := encProd encBits encBits) (g := fun wv : List Bool × List Bool =>
        (wv.1, wv.2.take (wv.1.length + 2))) (by fun_prop)
      have h₂ := hG.comp' (encIn := encProd encBits encBits) (g := fun wv : List Bool × List Bool =>
        (wv.1, wv.2.drop (wv.1.length + 2))) (by fun_prop)
      simp only [R]
      fun_prop
    · rcases exists_long_or_collision (G w) w.length with ⟨u, hu, hlen⟩ | ⟨u, u', hu, hu', hne, heq⟩
      · exact ⟨u, .inl ⟨hu, hlen⟩⟩
      · refine ⟨u ++ u', .inr ⟨by simp [hu, hu']; omega, ?_⟩⟩
        simp only [← hu, List.take_left', List.drop_left']
        exact ⟨hne, heq⟩
  obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hR.1 hR.2).1
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hR)
  have hg' := hg.computableInPolyTime hO
  -- At a codeword `encA x` the images are distinct, so `g` returns a long one.
  have hlong (x : α) : (encA x).length < (encB (img x (g (encA x)))).length := by
    rcases hgR (encA x) with ⟨-, h⟩ | ⟨-, hne, heq⟩
    · rwa [hGenc] at h
    · rw [hGenc, hGenc] at heq
      exact absurd (himg_inj x (encB.injective heq)) hne
  refine ⟨fun x => img x (g (encA x)), ⟨himg.comp' (g := fun x => (x, g (encA x)))
    (by fun_prop), fun x x' hxx' => ?_, hlong⟩, fun x => ?_⟩
  · have := congrArg unpad (hfinj hxx')
    simp only [hunpad_pad] at this
    exact encA.injective (Encoding.delimit_append_inj this).1
  · simp only [img]
    rw [← hfAB, hpadA]

end Cslib.Complexity
