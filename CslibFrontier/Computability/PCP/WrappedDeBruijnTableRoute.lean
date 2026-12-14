/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
public import CslibFrontier.Computability.PolyTime.BitGateSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Tactic.PolyTime

/-!
# Wrapped routing from an executable permutation table

`wrappedDeBruijnPermutationTableSwitch` turns a complete little-endian word
permutation table into a static switch setting for the wrapped de Bruijn graph.
The descending gate schedule supplies the controls. Any remaining steps rotate
the word, which determines the endpoint adjustment needed for a longer clock.

## Main results

* `Cslib.PCP.wrappedDeBruijnRoute_permutationTableSwitch`: distinct starting words
  reach distinct vertices at each fixed step. The endpoint word is the specified
  permutation followed by rotation. Over a full clock cycle an endpoint can meet
  another route's starting vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTableBit`: native lookup in
  the precomputed gate tables from the unary stage and the little-endian word.
* `Cslib.PCP.wrappedDeBruijnTableRouteWord_eq`: the raw traversal gives the physical
  word reached by the typed route within one clock cycle.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTableRouteWord`: native traversal
  from framed gate tables, a unary step count, and a raw word.
* `Cslib.PCP.wrappedDeBruijnRoute_rotateTable`: rotating the table entries in advance
  gives the desired endpoint permutation for the chosen number of physical steps.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnRotateTable`: native endpoint
  adjustment for a unary width and step count.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM ComputableInPolyTime

local notation "routingIndex" => (fun n : ℕ =>
  Equiv.trans (Equiv.piCongrRight fun _ : Fin n => RingEquiv.toEquiv BitString.bitEquiv)
    (BitString.equivFin n))

/-- Build the wrapped switch setting from a binary word table and a starting layer. -/
def wrappedDeBruijnPermutationTableSwitch {k m : ℕ} (perm : List ℕ) (ℓ₀ : Fin (m + 1)) :
    WrappedDeBruijnVertex k m → ZMod 2 :=
  wrappedDeBruijnTableSwitch (routingIndex (k + 1)) (bitGateDownTables (k + 1) perm) ℓ₀

/-- A complete word permutation table routes every word from the chosen layer.
The endpoint includes the rotation by the elapsed number of steps. At each fixed
step through the endpoint the reached vertex is injective in the starting word. -/
theorem wrappedDeBruijnRoute_permutationTableSwitch {k m : ℕ} (perm : List ℕ)
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (t : ℕ)
    (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1) (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (routingIndex (k + 1) w).val 0 = (routingIndex (k + 1) (π w)).val) :
    let dir := wrappedDeBruijnPermutationTableSwitch perm ℓ₀
    (∀ w j, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word j = π w (j - Fin.ofNat (k + 1) t)) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  obtain ⟨hrows, hfold⟩ := bitGateDownTables_spec π perm hlen hperm
  exact wrappedDeBruijnRoute_tableSwitch (routingIndex (k + 1)) _ π ℓ₀ t hmin hmax
    (hrows.imp fun _ _ h => h.2) hfold

/-- The raw bit lookup implements the switch setting of the compiled permutation
table, using the gate rows as precomputed input. -/
theorem wrappedDeBruijnPermutationTableSwitch_bit {k m : ℕ} (perm : List ℕ)
    (ℓ₀ : Fin (m + 1)) (v : WrappedDeBruijnVertex k m) :
    BitString.bitEquiv (wrappedDeBruijnPermutationTableSwitch perm ℓ₀ v) =
      wrappedDeBruijnTableBit (bitGateDownTables (k + 1) perm) (v.layer - ℓ₀).val
        (List.ofFn fun i => BitString.bitEquiv (v.word i)) :=
  bitEquiv_wrappedDeBruijnTableSwitch (bitGateDownTables (k + 1) perm) ℓ₀ v

private theorem polyTime_rotateBits {α : Type} {inp : α ↪ List Bool}
    {word : α → List Bool} {steps : α → ℕ}
    (hword : ComputableInPolyTime word inp encBits)
    (hsteps : ComputableInPolyTime steps inp encUnary) :
    ComputableInPolyTime (fun x => (word x).rotate (steps x)) inp encBits := by
  simp only [List.rotate_eq_drop_append_take_mod]
  polytime

/-- Native switch lookup in framed binary gate rows, a unary stage, and a raw
physical word. The algorithm is total on arbitrary tables and word lengths. -/
theorem computableInPolyTime_wrappedDeBruijnTableBit :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (ℕ × List Bool) => wrappedDeBruijnTableBit p.1 p.2.1 p.2.2)
      (encProd (encList (encList encNat)) (encProd encUnary encBits)) encBool := by
  let encRows := encList (encList encNat)
  let input := encProd encRows (encProd encUnary encBits)
  have hrows := ComputableInPolyTime.fst encRows (encProd encUnary encBits)
  have hstage : ComputableInPolyTime (fun p => p.2.1) input encUnary := by
    polytime [input, encRows]
  have hrotate := polyTime_rotateBits (by polytime [input, encRows] :
    ComputableInPolyTime (fun p => p.2.2) input encBits) hstage
  have hkey := ComputableInPolyTime.bitsToNat.comp hrotate
  have hbit : ComputableInPolyTime
      (fun p => p.2.2.length - 1 - p.2.1 % p.2.2.length) input encUnary := by
    polytime [input, encRows]
  have hrow := ComputableInPolyTime.listGetDWithInput hrows hstage []
  have hout := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrow hkey
  have hxor := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.binary_testBit hkey hbit).prod
      (ComputableInPolyTime.binary_testBit hout hbit))
  have htest : ComputableInPolyTime (fun p => decide (p.2.1 < p.1.length)) input encBool := by
    polytime [input, encRows]
  simpa only [wrappedDeBruijnTableBit, Function.comp_apply, ofBits_eq_lsbValue] using
    ComputableInPolyTime.ite_decide htest hxor (ComputableInPolyTime.const false)

private def tableWordStep (rows : List (List ℕ)) (word : List Bool) (stage : ℕ) : List Bool :=
  if word.isEmpty then [] else
    let last := word.length - 1
    (word.getD last false ^^ wrappedDeBruijnTableBit rows stage word) :: word.take last

/-- Follow the successive gate-table rows on a little-endian word. After the last
row, each further step is a zero-switch rotation. The empty word stays empty. -/
def wrappedDeBruijnTableRouteWord (rows : List (List ℕ)) (steps : ℕ) (word : List Bool) :
    List Bool :=
  (List.range steps).foldl (tableWordStep rows) word

private theorem tableWordStep_eq {k : ℕ} (rows : List (List ℕ)) (s : ℕ)
    (word : Fin (k + 1) → ZMod 2) (b : ZMod 2)
    (hb : wrappedDeBruijnTableBit rows s (List.ofFn (fun i => BitString.bitEquiv (word i))) =
      BitString.bitEquiv b) :
    tableWordStep rows (List.ofFn (fun i => BitString.bitEquiv (word i))) s =
      List.ofFn (fun i => BitString.bitEquiv (wrappedDeBruijnWordStep b word i)) := by
  have hp : List.ofFn (fun i => BitString.bitEquiv (word i)) =
      (List.ofFn fun i : Fin k => BitString.bitEquiv (word i.castSucc)) ++
        [BitString.bitEquiv (word (Fin.last k))] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  simp only [tableWordStep, List.length_ofFn, Nat.add_sub_cancel, hb, wrappedDeBruijnWordStep]
  rw [hp]
  simp [Bool.add_eq_xor]

/-- Starting at any layer, the raw words match the corresponding route through
at most one clock cycle. The table at step zero belongs to the starting layer. -/
theorem wrappedDeBruijnTableRouteWord_eq {k m : ℕ} (rows : List (List ℕ))
    (ℓ₀ : Fin (m + 1)) (w : Fin (k + 1) → ZMod 2) (steps : ℕ) (hsteps : steps ≤ m + 1) :
    let dir := wrappedDeBruijnTableSwitch (routingIndex (k + 1)) rows ℓ₀
    wrappedDeBruijnTableRouteWord rows steps (List.ofFn fun i => BitString.bitEquiv (w i)) =
      List.ofFn (fun i =>
        BitString.bitEquiv ((wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ steps).word i)) := by
  intro dir
  induction steps with
  | zero => rfl
  | succ s ih =>
    have hs : s < m + 1 := hsteps
    let v := wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s
    have hb : BitString.bitEquiv (dir v) = wrappedDeBruijnTableBit rows (v.layer - ℓ₀).val
        (List.ofFn fun i => BitString.bitEquiv (v.word i)) :=
      bitEquiv_wrappedDeBruijnTableSwitch rows ℓ₀ v
    rw [show (v.layer - ℓ₀).val = s by
      exact (val_wrappedDeBruijnRoute_sub_start dir ⟨w, ℓ₀⟩ s).trans (Nat.mod_eq_of_lt hs)] at hb
    unfold wrappedDeBruijnTableRouteWord at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hs.le]
    exact tableWordStep_eq rows s v.word (dir v) hb.symm

/-- The raw traversal is native polynomial time in the framed binary gate
tables, unary step count, and raw word. Each step keeps the word length. -/
theorem computableInPolyTime_wrappedDeBruijnTableRouteWord :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (ℕ × List Bool) => wrappedDeBruijnTableRouteWord p.1 p.2.1 p.2.2)
      (encProd (encList (encList encNat)) (encProd encUnary encBits)) encBits := by
  let encRows := encList (encList encNat)
  let input := encProd encRows (encProd encUnary encBits)
  have hrows := fst encRows (encProd encUnary encBits)
  have hcount : ComputableInPolyTime (fun p => p.2.1) input encUnary := by polytime [input, encRows]
  have hword : ComputableInPolyTime (fun p => p.2.2) input encBits := by polytime [input, encRows]
  let encStep := encProd (encProd encRows encBits) encUnary
  have hbit : ComputableInPolyTime
      (fun p => wrappedDeBruijnTableBit p.1.1 p.2 p.1.2) encStep encBool :=
    computableInPolyTime_wrappedDeBruijnTableBit.comp
      (encIn := encStep) (g := fun p => (p.1.1, p.2, p.1.2)) (by polytime [encStep, encRows])
  have hstep : ComputableInPolyTime
      (fun p => tableWordStep p.1.1 p.1.2 p.2) encStep encBits := by
    polytime [tableWordStep, encStep, encRows]
  refine foldlWith_of_bounded_growth hrows (range.comp hcount) hword hstep
    (growth := fun _ => 0) (PolyBounded.const 0) ?_
  intro p word s _
  cases word with
  | nil => rfl
  | cons a rest => simp [encBits_apply, tableWordStep]

/-- Rotate each destination word left by the number of routing steps. The
physical route rotates it back to the desired endpoint. -/
def wrappedDeBruijnRotateTable (width steps : ℕ) (perm : List ℕ) : List ℕ :=
  perm.map fun v => ofBits ((BitString.lowBits width v).rotate steps)

/-- Compiling the adjusted table reaches the desired permutation exactly.
Different starting words reach different vertices at each fixed step. -/
theorem wrappedDeBruijnRoute_rotateTable {k m : ℕ} (perm : List ℕ)
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (t : ℕ)
    (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1) (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (routingIndex (k + 1) w).val 0 = (routingIndex (k + 1) (π w)).val) :
    let dir := wrappedDeBruijnPermutationTableSwitch (wrappedDeBruijnRotateTable (k + 1) t perm) ℓ₀
    (∀ w, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word = π w) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  let δ := Fin.ofNat (k + 1) t
  let undo := Equiv.piCongrLeft' (fun _ : Fin (k + 1) => ZMod 2) (Equiv.subRight δ)
  let index := routingIndex (k + 1)
  let table := wrappedDeBruijnRotateTable (k + 1) t perm
  have htable : ∀ w, table.getD (index w).val 0 = (index (π.trans undo w)).val := by
    intro w
    have hi : (index w).val < perm.length := by
      rw [hlen]
      exact (index w).isLt
    change (perm.map _).getD (index w).val 0 = _
    rw [List.getD_map_of_lt _ _ 0 0 hi, hperm]
    calc
      _ = ofBits ((List.ofFn fun j => BitString.bitEquiv (π w j)).rotate t) := by
        have hbits : BitString.lowBits (k + 1) (index (π w)).val =
            List.ofFn (fun j => BitString.bitEquiv (π w j)) := by
          rw [BitString.lowBits_eq_ofFn_equivFin_symm]
          apply congrArg List.ofFn
          funext j
          simp only [index, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.piCongrRight_apply]
          rfl
        exact congrArg (fun bits : List Bool => ofBits (bits.rotate t)) hbits
      _ = _ := by
        rw [List.rotate_ofFn, ofBits_ofFn]
        rfl
  have h := wrappedDeBruijnRoute_permutationTableSwitch table (π.trans undo) ℓ₀ t hmin hmax
    (by simpa only [table, wrappedDeBruijnRotateTable, List.length_map] using hlen) htable
  refine ⟨fun w => funext fun j => (h.1 w j).trans ?_, h.2⟩
  change π w (j - δ + δ) = π w j
  rw [sub_add_cancel]

/-- Adjust the framed list of binary destination indices in native polynomial
time, given the width and step count in unary. -/
theorem computableInPolyTime_wrappedDeBruijnRotateTable :
    ComputableInPolyTime (fun p => wrappedDeBruijnRotateTable p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList encNat) := by
  let encPar := encProd encUnary encUnary
  let encRow := encProd encPar encNat
  have hbits : ComputableInPolyTime
      (fun p => BitString.lowBits p.1.1 p.2) encRow encBits := by polytime [encRow, encPar]
  have hsteps : ComputableInPolyTime (fun p => p.1.2) encRow encUnary := by
    polytime [encRow, encPar]
  exact mapWith (bitsToNat.comp (polyTime_rotateBits hbits hsteps))
    (fst encPar (encList encNat)) (snd encPar (encList encNat))

/-- Ten steps rotate three-bit destinations by a single place. This distinguishes
the direction of the adjustment even when the input table is the identity. -/
private example : wrappedDeBruijnRotateTable 3 10 (List.range 8) =
    [0, 4, 1, 5, 2, 6, 3, 7] := by decide

/-- The first step uses the supplied switch and the remaining two steps rotate
after the table is exhausted. -/
private example : wrappedDeBruijnTableRouteWord [[2, 3, 0, 1]] 3 [false, false] =
    [true, false] := by decide

/-- The second row flips bit one of the rotated index three. Rotating the word
in the other direction gives a different lookup, and a missing stage reads zero. -/
private example :
    let rows := [[], [0, 3, 2, 1, 4, 5, 6, 7]]
    wrappedDeBruijnTableBit rows 1 [false, true, true] = true ∧
      wrappedDeBruijnTableBit rows 2 [false, true, true] = false := by decide

/-- Five steps on six layers wrap from layer four to layer three. The fifth
step puts the set bit of the permuted index one into the high position. -/
private example :
    let index := routingIndex 2
    let dir : WrappedDeBruijnVertex 1 5 → ZMod 2 :=
      wrappedDeBruijnPermutationTableSwitch [1, 0, 2, 3] 4
    let dest := wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5
    (index dest.word).val = 2 ∧ dest.layer.val = 3 := by
  intro index dir dest
  let swap := Equiv.swap (0 : Fin 4) 1
  let π := (index.trans swap).trans index.symm
  have hraw : ∀ i : Fin 4, ([1, 0, 2, 3] : List ℕ).getD i.val 0 = (swap i).val := by
    decide +revert
  have hperm (w : Fin 2 → ZMod 2) :
      ([1, 0, 2, 3] : List ℕ).getD (index w).val 0 = (index (π w)).val := by
    simpa only [π, Equiv.trans_apply, Equiv.apply_symm_apply] using hraw (index w)
  have h := (wrappedDeBruijnRoute_permutationTableSwitch [1, 0, 2, 3] π (4 : Fin 6) 5
    (by decide) (by decide) (by decide) hperm).1 (index.symm 0)
  constructor
  · change (index (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).word).val = 2
    rw [show (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).word = _ from funext h]
    decide
  · change (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).layer.val = 3
    rw [val_wrappedDeBruijnRoute_layer]
    decide

end Cslib.PCP
