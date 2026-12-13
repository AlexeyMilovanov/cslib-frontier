/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.PolyTime

/-!
# Choosing one word per list to reach a target XOR

An instance explicitly lists the candidates for each choice. A witness supplies the chosen
words in order. The verifier checks the number of choices before using `List.zip`, and checks
the width of every selected word before using the library XOR operation. Thus a truncated
zip, a missing bit or an extra bit cannot supply a spurious witness. Repeated entries are
allowed. With no lists the only attainable target of a given width is the zero word.

## Main definitions

* `Cslib.Complexity.XorChoiceInstance`, `Cslib.Complexity.XorChoice`: instance and decision problem.
* `Cslib.Complexity.encXorLists`, `Cslib.Complexity.encXorChoice`: list and instance encodings.
* `Cslib.Complexity.XorChoice.rows`: tabulation of a rectangular array.

## Main results

* `Cslib.Complexity.XorChoice.mem_NP` verifies a polynomial-length list of selected words.
* `Cslib.Complexity.XorChoice.mem_rows_iff` characterizes membership for rectangular arrays.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Lists of candidate words and a target for their XOR. -/
structure XorChoiceInstance where
  /-- Choose one entry from each list. -/
  lists : List (List (List Bool))
  /-- The desired XOR. Only words of the target length are eligible. -/
  target : List Bool

/-- Each list is framed and each word inside it is framed separately. -/
abbrev encXorLists : List (List (List Bool)) ↪ List Bool := encList (encList encBits)

/-- The framed lists of candidates, followed by the raw target bits. -/
enc_structure encXorChoice : XorChoiceInstance where
  lists : encXorLists,
  target : encBits

attribute [fun_prop] encXorChoice_lists_polyTime encXorChoice_target_polyTime

/-- A selection of one word per list, with every selected word of the target width,
has the prescribed XOR. An empty list of candidates makes the instance unsatisfiable. -/
@[expose] def XorChoice : Set XorChoiceInstance :=
  {a | ∃ ws : List (List Bool), List.Forall₂ (fun xs w => w ∈ xs) a.lists ws ∧
    (∀ w ∈ ws, w.length = a.target.length) ∧ BitString.listXor a.target.length ws = a.target}

namespace XorChoice

-- Neither zero-padding nor truncation by `listXor` makes a wrong-width choice legal.
private theorem singleton_wrong_width {w y : List Bool} (h : w.length ≠ y.length) :
    (⟨[[w]], y⟩ : XorChoiceInstance) ∉ XorChoice := by
  rintro ⟨ws, hw, hlen, -⟩
  obtain ⟨v, t, hv, _, rfl⟩ := List.forall₂_cons_left_iff.mp hw
  exact h ((List.mem_singleton.mp hv) ▸ hlen v List.mem_cons_self)

private example : (⟨[[[true]]], [true, false]⟩ : XorChoiceInstance) ∉ XorChoice :=
  singleton_wrong_width (by decide)

private example : (⟨[[[false, true]]], [false]⟩ : XorChoiceInstance) ∉ XorChoice :=
  singleton_wrong_width (by decide)

private def check (p : XorChoiceInstance × List (List Bool)) : Bool :=
  (decide (p.1.lists.length = p.2.length) &&
    (p.1.lists.zip p.2).all (fun t => decide (t.2 ∈ t.1))) &&
    p.2.all (fun w => decide (w.length = p.1.target.length)) &&
    decide (BitString.listXor p.1.target.length p.2 = p.1.target)

private theorem check_polyTime :
    ComputableInPolyTime check (encProd encXorChoice (encList encBits)) encBool := by
  polytime [check]

/-- XOR selection belongs to NP. The witness lists the selected words themselves. -/
theorem mem_NP : XorChoice ∈ NP encXorChoice := by
  refine mem_NP_of_witness (p := Polynomial.X * (2 * Polynomial.X + 1))
    (Decoder.list Decoder.bits) check_polyTime ?_ ?_
  · intro a ws
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
      List.forall₂_iff_zip, and_assoc]
  · intro a ws hw
    refine ⟨ws, hw, ?_⟩
    have hc := length_encList_le encBits ws (b := a.target.length)
      (fun w hm => by simpa only [encBits_apply] using (hw.2.1 w hm).le)
    refine hc.trans ?_
    rw [← hw.1.length_eq, encXorChoice_apply, encXorChoiceFields, length_encProd]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_one, encBits_apply]
    have hlen : a.lists.length ≤ (encXorLists a.lists).length :=
      length_le_length_encList (encList encBits) a.lists
    gcongr <;> omega

variable {k b n : ℕ}

/-- Tabulate a rectangular array of binary words, keeping repeated candidates. -/
@[expose] def rows (g : Fin k → Fin b → BitString n) : List (List (List Bool)) :=
  List.ofFn fun i => List.ofFn fun j => List.ofFn (g i j)

/-- In a rectangular array, witnesses are exactly selections by a position in every list. -/
theorem mem_rows_iff (g : Fin k → Fin b → BitString n) (y : BitString n) :
    (⟨rows g, List.ofFn y⟩ : XorChoiceInstance) ∈ XorChoice ↔
      ∃ s : Fin k → Fin b, ∑ i, g i (s i) = y := by
  constructor
  · rintro ⟨ws, hw, -, hx⟩
    have hlen : ws.length = k := hw.length_eq.symm.trans List.length_ofFn
    let w (i : Fin k) := ws.get (i.cast hlen.symm)
    have hws : ws = List.ofFn w :=
      (List.ofFn_get ws).symm.trans (List.ofFn_congr hlen ws.get)
    rw [hws] at hw hx
    have hmem (i : Fin k) : w i ∈ List.ofFn (fun j => List.ofFn (g i j)) := by
      have h := hw.get (i := i.val) (by simp [rows]) (by simp)
      simpa [rows] using h
    choose s hs using fun i => List.mem_ofFn.mp (hmem i)
    refine ⟨s, List.ofFn_injective ?_⟩
    have he : w = fun i => List.ofFn (g i (s i)) := funext fun i => (hs i).symm
    rw [he] at hx
    simpa only [List.length_ofFn, BitString.listXor_eq_ofFn_sum, BitString.ofList_ofFn] using hx
  · rintro ⟨s, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (g i (s i)), ?_, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [rows], ?_⟩
      intro i _ _
      simp [rows, List.mem_ofFn]
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      simp
    · simp [BitString.listXor_eq_ofFn_sum]

end XorChoice

end Cslib.Complexity
