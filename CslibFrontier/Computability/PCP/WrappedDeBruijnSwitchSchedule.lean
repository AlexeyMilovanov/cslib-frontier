/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting
public import CslibFrontier.Foundations.Combinatorics.BitGateProduct
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Flatten
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Routing permutations on the wrapped de Bruijn graph

A descending gate schedule (`downSchedule (k + 1)`) writes every permutation of `(k + 1)`-bit
words as `(k + 1) ^ 2` single-target gates (`isGateProduct_downSchedule`). One step of the wrapped
de Bruijn graph rotates a word and adds the switch bit at the front, which is a last-bit gate
pulled back along that rotation. Because a vertex carries its layer, the stage is the cyclic
offset of that layer from the starting layer, computed in `Fin (m + 1)`. The route may wrap.

`(k + 1) ^ 2 ≤ m + 1` is enough layers: the switch is read on the first `(k + 1) ^ 2` steps and
not at the endpoint, and those steps stay at distinct offsets from the start. One setting then
sends every word `w` to `π w` from any starting layer, and the routes are injective at every
intermediate step.

`exists_color_wrappedDeBruijnRoute_perm` puts a wire on each of those steps when
`(k + 1) ^ 2 ≤ m`. The switch setting and the wires depend only on the permutation and the
starting layer, and every assignment of colors to the source words then extends along them.
The stricter bound keeps the route's endpoint, at step `(k + 1) ^ 2`, off the starting layer.

For circuit wiring, reserve the first and last bits of a gate word. Its two successors can
serve as input ports, and two chosen predecessors as output ports. Each family of ports is
injectively indexed by a gate label and a bit. On at least `(n + 2) ^ 2 + 2` layers the input ports
are at layer zero, the output ports are one layer before the gates, and the gates are at the last
layer. Routing carries any matching from input ports to output ports between these layers. Extra
routing steps use rotation alone, with the target permutation adjusted for those rotations.
The resulting wires and local gates extend exactly the gate assignments that evaluate each
enabled gate on the colors supplied to its input ports.
This is a step toward the wiring in [BenSassonSudan2008], §5.2 (#8457).

## Main results

* `Cslib.PCP.exists_wrappedDeBruijnRoute_perm`: one static switch setting routes every word by a
  permutation in `(k + 1) ^ 2` steps, and the routes are injective at every step.
* `Cslib.PCP.wrappedDeBruijnRoute_tableSwitch`: the setting read from descending gate tables
  follows their composite with the elapsed rotation and is injective in the starting word
  at each fixed step.
* `Cslib.PCP.bitEquiv_wrappedDeBruijnTableSwitch`: the switch bit is read by rotating a
  little-endian word and comparing the target digits before and after the table lookup.
* `Cslib.PCP.exists_color_wrappedDeBruijnRoute_perm`: one switch setting and one wire, fixed by
  the permutation, carry every source coloring when `(k + 1) ^ 2 ≤ m`.
* `Cslib.PCP.exists_wrappedDeBruijnRoute_gatePorts`: route a matching of ports between the
  layers immediately after and before the gate layer.
* `Cslib.PCP.wrappedDeBruijnWireGateInstance_gatePorts_iff`: a wire assignment that follows
  the routes and final supplier edges enforces exactly the gate equations.
* `Cslib.PCP.exists_wrappedDeBruijnWireGateInstance_gatePorts`: place a Boolean circuit with
  at most two uses of each gate's output, preserving exactly its valid gate assignments.
* `Cslib.PCP.exists_wrappedDeBruijnCNF_gatePorts`: compile the placement to local clauses
  that also require a designated output to be true.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994].
-/

public section

namespace Cslib.PCP

open Cslib

variable {k m : ℕ}

/-- Index read by one de Bruijn word step: output `j` comes from `j - 1`. -/
private def wrappedDeBruijnRead (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  (finRotate (k + 1)).symm

private theorem read_pow_apply (k s : ℕ) (j : Fin (k + 1)) :
    (wrappedDeBruijnRead k ^ s) j = j - Fin.ofNat (k + 1) s := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    have hstep : wrappedDeBruijnRead k j = j - 1 := by
      rw [wrappedDeBruijnRead, finRotate_symm_apply]
    rw [hstep, ih, sub_sub]
    refine congrArg (fun x => j - x) ?_
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Fin.val_ofNat, Fin.val_ofNat, Nat.add_comm s 1]
    exact (Nat.add_mod 1 s (k + 1)).symm

/-- `(read ^ s)` sends `Fin.last` to the bit of value `k - s % (k + 1)`. -/
private theorem val_read_pow_last (k s : ℕ) :
    ((wrappedDeBruijnRead k ^ s) (Fin.last k)).val = k - s % (k + 1) := by
  have hle : Fin.ofNat (k + 1) s ≤ Fin.last k := by
    rw [Fin.le_def, Fin.val_last, Fin.val_ofNat]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos k))
  rw [read_pow_apply, (Fin.coe_sub_iff_le).mpr hle, Fin.val_last, Fin.val_ofNat]

/-- Act on a word by permuting positions (`wordPerm σ w j = w (σ j)`). -/
private def wordPerm (σ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  fun j => w (σ j)

private theorem wordPerm_one (w : Fin (k + 1) → ZMod 2) :
    wordPerm (1 : Equiv.Perm (Fin (k + 1))) w = w := by
  funext j
  simp [wordPerm]

private theorem wordPerm_mul (σ τ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ZMod 2) :
    wordPerm σ (wordPerm τ w) = wordPerm (τ * σ) w := by
  funext j
  simp [wordPerm, Equiv.Perm.mul_apply]

private theorem wordPerm_injective (σ : Equiv.Perm (Fin (k + 1))) :
    Function.Injective (wordPerm σ) := by
  intro w w' h
  funext j
  have h' := congrFun h (σ.symm j)
  simpa [wordPerm] using h'

/-- The word rotation of one de Bruijn step. -/
private def wordRot : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2 :=
  wordPerm (wrappedDeBruijnRead k)

/-- One layer step is rotation after a gate on the bit that leaves the word. -/
private theorem wordStep_eq_rot_bitGate (h : (Fin (k + 1) → ZMod 2) → ZMod 2)
    (w : Fin (k + 1) → ZMod 2) :
    wrappedDeBruijnWordStep (h w) w = wordRot (bitGate (Fin.last k) h w) := by
  funext j
  have hlast : (-1 : Fin (k + 1)) = Fin.last k := by
    apply Fin.ext
    simp [Fin.coe_neg_one, Fin.val_last]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wrappedDeBruijnWordStep, wordRot, wordPerm, bitGate, Function.update,
      wrappedDeBruijnRead, finRotate_symm_apply, Fin.cases_zero, hlast]
  · have hsub : (Fin.succ i : Fin (k + 1)) - 1 = i.castSucc := by
      apply Fin.ext
      simp [Fin.val_succ, Fin.val_castSucc, Fin.coe_sub_one]
    simp [wrappedDeBruijnWordStep, wordRot, wordPerm, bitGate, Function.update,
      wrappedDeBruijnRead, finRotate_symm_apply, Fin.cases_succ, hsub]

/-- Conjugating a bit gate by a position permutation moves the target bit. -/
private theorem conjugate_bitGate_wordPerm (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (h : (Fin (k + 1) → ZMod 2) → ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    wordPerm σ.symm (bitGate i h (wordPerm σ w)) =
      bitGate (σ i) (fun v => h (wordPerm σ v)) w := by
  funext j
  by_cases hj : j = σ i
  · simp [wordPerm, bitGate, Function.update, hj, Equiv.symm_apply_apply]
  · have hne : σ.symm j ≠ i := by
      intro hσ
      exact hj (by rw [← Equiv.apply_symm_apply σ j, hσ])
    simp [wordPerm, bitGate, Function.update, hj, hne]

/-- A last-bit gate whose control is `η` pulled back along `read ^ s` is the rotation of the
abstract gate on `(read ^ s) (Fin.last k)`. -/
private theorem bitGate_last_eq_read_conjugate (s : ℕ) (η : (Fin (k + 1) → ZMod 2) → ZMod 2)
    (w : Fin (k + 1) → ZMod 2) :
    bitGate (Fin.last k) (fun u => η (wordPerm (wrappedDeBruijnRead k ^ s).symm u))
        (wordPerm (wrappedDeBruijnRead k ^ s) w) =
      wordPerm (wrappedDeBruijnRead k ^ s)
        (bitGate ((wrappedDeBruijnRead k ^ s) (Fin.last k)) η w) := by
  let σ := wrappedDeBruijnRead k ^ s
  let hfun : (Fin (k + 1) → ZMod 2) → ZMod 2 := fun u => η (wordPerm σ.symm u)
  have hconj := conjugate_bitGate_wordPerm σ (Fin.last k) hfun w
  have hinv : σ.symm = σ⁻¹ := rfl
  have hctrl : (fun v => hfun (wordPerm σ v)) = η := by
    funext v
    rw [show hfun (wordPerm σ v) = η (wordPerm σ.symm (wordPerm σ v)) from rfl, wordPerm_mul, hinv,
      mul_inv_cancel, wordPerm_one]
  have hpush := congrArg (wordPerm σ) hconj
  rw [wordPerm_mul, hinv, inv_mul_cancel, wordPerm_one, hctrl] at hpush
  simpa [hfun, σ] using hpush

/-- Entry `i` of `downSchedule n` is bit `n - 1 - i % n`. -/
private theorem val_downSchedule {n i : ℕ} (hi : i < n ^ 2) :
    ((downSchedule n)[i]'(by simpa [length_downSchedule] using hi) : ℕ) = n - 1 - i % n := by
  have hn : 0 < n := by
    cases n with
    | zero => simp [Nat.zero_pow (by decide : 0 < 2)] at hi
    | succ n => exact Nat.succ_pos n
  set block : List (Fin n) := (List.finRange n).reverse
  have hlen : block.length = n := by simp [block]
  have hiBlock : i < n * block.length := by simpa [hlen, sq] using hi
  have hflat : (downSchedule n)[i]? = block[i % block.length]? := by
    have hrep := List.getElem?_flatten_replicate block n i
    rw [ite_eq_left hiBlock] at hrep
    simpa [downSchedule, block] using hrep
  have hdi : i < (downSchedule n).length := by simpa [length_downSchedule] using hi
  have hbi : i % block.length < block.length :=
    Nat.mod_lt _ (by simpa [hlen] using hn)
  rw [List.getElem?_eq_getElem hdi, List.getElem?_eq_getElem hbi] at hflat
  have hget : (downSchedule n)[i]'hdi = block[i % block.length]'hbi :=
    Option.some_injective _ hflat
  rw [hget]
  simp [block]

/-- Bit moved by stage `s`: `(read ^ s) (Fin.last k)`. -/
private def stageTarget (k s : ℕ) : Fin (k + 1) :=
  (wrappedDeBruijnRead k ^ s) (Fin.last k)

private theorem stageTarget_eq_downSchedule (i : ℕ) (hi : i < (k + 1) ^ 2) :
    stageTarget k i = (downSchedule (k + 1))[i]'(by simpa [length_downSchedule] using hi) := by
  apply Fin.ext
  rw [stageTarget, val_read_pow_last, val_downSchedule hi]
  omega

/-- Word obtained by `t` de Bruijn steps whose edge bit at step `s` is `dir s` of the current
word. -/
private def wordRoute (dir : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    ℕ → (Fin (k + 1) → ZMod 2)
  | 0 => w
  | t + 1 =>
    wrappedDeBruijnWordStep (dir t (wordRoute dir w t)) (wordRoute dir w t)

/-- Gates `bitGate (stageTarget s) (η s)` for `s < t`, the first gate acting first. -/
private def prefixGates (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) :
    ℕ → (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2
  | 0 => id
  | s + 1 => bitGate (stageTarget k s) (η s) ∘ prefixGates η s

/-- Physical switch bit: control `η s` on the word pulled back along `read ^ s`. -/
private def pulled (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (s : ℕ)
    (u : Fin (k + 1) → ZMod 2) : ZMod 2 :=
  η s (wordPerm (wrappedDeBruijnRead k ^ s).symm u)

/-- After `t` steps with physical control `η s ∘ wordPerm (read ^ s)⁻¹`, the word is `read ^ t`
applied after the abstract gate product. -/
private theorem wordRoute_eq_rot_prefix (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (t : ℕ)
    (w : Fin (k + 1) → ZMod 2) :
    wordRoute (pulled η) w t =
      wordPerm (wrappedDeBruijnRead k ^ t) (prefixGates η t w) := by
  induction t generalizing w with
  | zero => simp [wordRoute, prefixGates, wordPerm_one]
  | succ t ih =>
    rw [wordRoute, ih, pulled]
    have hstep := wordStep_eq_rot_bitGate
      (fun u => η t (wordPerm (wrappedDeBruijnRead k ^ t).symm u))
      (wordPerm (wrappedDeBruijnRead k ^ t) (prefixGates η t w))
    rw [hstep, bitGate_last_eq_read_conjugate, wordRot, wordPerm_mul, pow_succ, prefixGates]
    rfl

/-- Gate product written by peeling the earliest gate, starting at read-power `start`. -/
private def prefixFront (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start len : ℕ) :
    (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2 :=
  match len with
  | 0 => id
  | len + 1 =>
    prefixFront (fun i => η (i + 1)) (start + 1) len ∘ bitGate (stageTarget k start) (η 0)

private theorem prefixFront_succ_last (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start t : ℕ) :
    prefixFront η start (t + 1) =
      bitGate (stageTarget k (start + t)) (η t) ∘ prefixFront η start t := by
  induction t generalizing η start with
  | zero => rfl
  | succ t ih =>
    rw [prefixFront, ih, Function.comp_assoc]
    conv_rhs => rw [prefixFront]
    have hidx : start + 1 + t = start + (t + 1) := by omega
    simp [hidx, stageTarget]

private theorem prefixFront_eq_prefixGates (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (t : ℕ) :
    prefixFront η 0 t = prefixGates η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [prefixGates, prefixFront_succ_last, ih]
    simp [stageTarget]

/-- Each of the first `len` controls ignores its stage target, counting stages from `start`. -/
private def controlsIgnore (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start len : ℕ) : Prop :=
  ∀ i < len, ∀ w, η i (flipBit (stageTarget k (start + i)) w) = η i w

/-- A gate product whose `i`-th target is `stageTarget (start + i)` is the front-peeled product
of controls that ignore those targets. -/
private theorem exists_prefixFront_of_isGateProduct {ts : List (Fin (k + 1))}
    {F : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2} (h : IsGateProduct ts F) (start : ℕ)
    (halign : ∀ i (hi : i < ts.length), ts[i] = stageTarget k (start + i)) :
    ∃ η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2,
      F = prefixFront η start ts.length ∧ controlsIgnore η start ts.length := by
  induction h generalizing start with
  | nil =>
    exact ⟨fun _ _ => 0, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons hG hF ih =>
    rename_i t ts G F
    obtain ⟨ctrl, hctrl, rfl⟩ := hG
    have ht : t = stageTarget k start := by
      have h0 := halign 0 (by simp)
      rw [List.getElem_cons_zero] at h0
      simpa [Nat.add_zero, stageTarget] using h0
    have htail : ∀ i (hi : i < ts.length),
        ts[i] = stageTarget k (start + 1 + i) := by
      intro i hi
      have hget := halign (i + 1) (by simp [hi])
      have hidx : start + (i + 1) = start + 1 + i := by omega
      simpa [List.getElem_cons_succ, hidx, stageTarget] using hget
    subst ht
    obtain ⟨ηtail, ihEq, ihIgn⟩ := ih (start + 1) htail
    let η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2 := fun i =>
      match i with
      | 0 => ctrl
      | i + 1 => ηtail i
    refine ⟨η, ?_, ?_⟩
    · have hη0 : η 0 = ctrl := rfl
      have hηs : (fun i => η (i + 1)) = ηtail := by
        funext i
        rfl
      rw [ihEq, ← hη0, ← hηs]
      rfl
    · intro i hi w
      cases i with
      | zero => simpa [η, stageTarget] using hctrl w
      | succ i =>
        have hi' : i + 1 < ts.length + 1 := by
          simpa [Nat.succ_eq_add_one, List.length_cons] using hi
        have hstep := ihIgn i (by omega) w
        have hidx : start + (i + 1) = start + 1 + i := by omega
        simpa [η, hidx, stageTarget] using hstep

private theorem exists_factorization (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) :
    ∃ η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2,
      (π : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2) =
        prefixGates η ((k + 1) ^ 2) ∧
        controlsIgnore η 0 ((k + 1) ^ 2) := by
  have h : IsGateProduct (downSchedule (k + 1)) (π : (Fin (k + 1) → ZMod 2) → _) :=
    isGateProduct_downSchedule π
  have halign : ∀ i (hi : i < (downSchedule (k + 1)).length),
      (downSchedule (k + 1))[i] = stageTarget k (0 + i) := by
    intro i hi
    have hi' : i < (k + 1) ^ 2 := by simpa [length_downSchedule] using hi
    simpa [Nat.zero_add, stageTarget] using (stageTarget_eq_downSchedule i hi').symm
  obtain ⟨η, hfront, hign⟩ := exists_prefixFront_of_isGateProduct h 0 halign
  refine ⟨η, ?_, ?_⟩
  · rw [hfront, prefixFront_eq_prefixGates]
    simp [length_downSchedule]
  · simpa [length_downSchedule] using hign

private theorem bitGate_injective {n : ℕ} {i : Fin n} {h : (Fin n → ZMod 2) → ZMod 2}
    (hh : ∀ w, h (flipBit i w) = h w) : Function.Injective (bitGate i h) :=
  Function.LeftInverse.injective (bitGate_bitGate hh)

private theorem prefixGates_injective (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (t : ℕ)
    (h : ∀ s < t, ∀ w, η s (flipBit (stageTarget k s) w) = η s w) :
    Function.Injective (prefixGates η t) := by
  induction t with
  | zero =>
    intro w w' hw
    simpa [prefixGates] using hw
  | succ t ih =>
    have hfun : prefixGates η (t + 1) =
        bitGate (stageTarget k t) (η t) ∘ prefixGates η t := by
      rw [prefixGates]
    rw [hfun]
    exact (bitGate_injective (h t (Nat.lt_succ_self t))).comp
      (ih fun s hs => h s (Nat.lt_succ_of_lt hs))

private theorem prefixGates_add_of_zero
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start extra : ℕ)
    (hzero : ∀ s ≥ start, η s = fun _ => 0) :
    prefixGates η (start + extra) = prefixGates η start := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change prefixGates η (start + extra + 1) = _
    rw [prefixGates, ih, hzero _ (Nat.le_add_right _ _)]
    funext w
    simp [Function.comp_apply, bitGate, Function.update_eq_self]

/-- Static switch setting. The stage is the cyclic layer offset `v.layer - ℓ₀`. -/
private def stageSwitch (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (ℓ₀ : Fin (m + 1))
    (v : WrappedDeBruijnVertex k m) : ZMod 2 :=
  pulled η ((v.layer - ℓ₀ : Fin (m + 1)) : ℕ) v.word

private theorem route_word (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (ℓ₀ : Fin (m + 1))
    (w : Fin (k + 1) → ZMod 2) (t : ℕ) (ht : t ≤ m + 1) :
    (wrappedDeBruijnRoute (stageSwitch η ℓ₀) ⟨w, ℓ₀⟩ t).word =
      wordRoute (pulled η) w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htlt : t < m + 1 := ht
    rw [wordRoute, wrappedDeBruijnRoute, wrappedDeBruijnSuccessor, ih htlt.le, stageSwitch]
    rw [val_wrappedDeBruijnRoute_sub_start, Nat.mod_eq_of_lt htlt, ih htlt.le]

private theorem stageSwitch_injective (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2)
    (ℓ₀ : Fin (m + 1)) (t : ℕ) (ht : t ≤ m + 1) (h : controlsIgnore η 0 t) :
    Function.Injective fun w => wrappedDeBruijnRoute (stageSwitch η ℓ₀) ⟨w, ℓ₀⟩ t := by
  intro w w' he
  have hword := congrArg WrappedDeBruijnVertex.word he
  rw [route_word η ℓ₀ w t ht, route_word η ℓ₀ w' t ht,
    wordRoute_eq_rot_prefix, wordRoute_eq_rot_prefix] at hword
  exact prefixGates_injective η t (fun s hs w => by simpa only [Nat.zero_add] using h s hs w)
    (wordPerm_injective _ hword)

private def tableControl (index : (Fin (k + 1) → ZMod 2) ≃ Fin (2 ^ (k + 1)))
    (rows : List (List ℕ)) (s : ℕ) (w : Fin (k + 1) → ZMod 2) : ZMod 2 :=
  match rows[s]? with
  | none => 0
  | some row =>
    let out := index.symm (Fin.ofNat _ (row.getD (index w).val 0))
    let i := stageTarget k s
    w i + out i

/-- Read a switch from the applicable gate table in the frame rotated back by the
stage offset. Once the tables are exhausted, the word rotates with switch bit zero. -/
def wrappedDeBruijnTableSwitch (index : (Fin (k + 1) → ZMod 2) ≃ Fin (2 ^ (k + 1)))
    (rows : List (List ℕ)) (ℓ₀ : Fin (m + 1)) : WrappedDeBruijnVertex k m → ZMod 2 :=
  stageSwitch (tableControl index rows) ℓ₀

/-- Look up the switch for a little-endian physical word at a given offset from
the starting layer. A stage after the available rows uses the zero switch. -/
@[expose] def wrappedDeBruijnTableBit (rows : List (List ℕ)) (stage : ℕ)
    (word : List Bool) : Bool :=
  if stage < rows.length then
    let i := word.length - 1 - stage % word.length
    let key := BitString.lsbValue (word.rotate stage)
    key.testBit i ^^ ((rows.getD stage []).getD key 0).testBit i
  else false

/-- The little-endian lookup compares the target bit of the rotated word with
the target bit of the selected table entry. A missing stage uses the zero switch. -/
theorem bitEquiv_wrappedDeBruijnTableSwitch (rows : List (List ℕ)) (ℓ₀ : Fin (m + 1))
    (v : WrappedDeBruijnVertex k m) :
    let index := BitString.zmodEquivFin (k + 1)
    let bits := List.ofFn fun i => BitString.bitEquiv (v.word i)
    let s := (v.layer - ℓ₀).val
    BitString.bitEquiv (wrappedDeBruijnTableSwitch index rows ℓ₀ v) =
      wrappedDeBruijnTableBit rows s bits := by
  intro index bits s
  let σ := wrappedDeBruijnRead k ^ s
  let w := wordPerm σ.symm v.word
  let i := stageTarget k s
  have hinv (q : Fin (k + 1)) : σ.symm q = q + Fin.ofNat (k + 1) s := by
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    change q = (wrappedDeBruijnRead k ^ s) (q + Fin.ofNat (k + 1) s)
    rw [read_pow_apply, add_sub_cancel_right]
  have hrotate : bits.rotate s = List.ofFn fun q => BitString.bitEquiv (w q) := by
    simp only [bits, List.rotate_ofFn, w, wordPerm, hinv]
  have hj : BitString.lsbValue (bits.rotate s) = (index w).val := by
    rw [hrotate, BitString.lsbValue_ofFn]
    rfl
  have hi : bits.length - 1 - s % bits.length = i.val := by
    simp [bits, i, stageTarget, val_read_pow_last]
  have htest (u : Fin (k + 1) → ZMod 2) :
      (index u).val.testBit i.val = BitString.bitEquiv (u i) :=
    BitString.testBit_equivFin (fun q => BitString.bitEquiv (u q)) i
  change BitString.bitEquiv (tableControl index rows s w) = wrappedDeBruijnTableBit rows s bits
  by_cases hs : s < rows.length
  · let out := Fin.ofNat (2 ^ (k + 1)) (rows[s].getD (index w).val 0)
    have hout : BitString.bitEquiv (index.symm out i) =
        (rows[s].getD (index w).val 0).testBit i.val := by
      rw [← htest (index.symm out), Equiv.apply_symm_apply, Fin.val_ofNat, Nat.testBit_mod_two_pow]
      simp [i.isLt]
    simp only [tableControl, wrappedDeBruijnTableBit, List.getElem?_eq_getElem hs,
      ite_eq_left hs, hj, hi, List.getD_eq_getElem _ _ hs, map_add, Bool.add_eq_xor, htest]
    rw [hout]
  · simp [tableControl, wrappedDeBruijnTableBit, hs, show (0 : Bool) = false from rfl]

/-- One table per descending target gives an injective map from starting words to
vertices at each fixed step. For `t ≤ m` the layer also determines the step, so routes
from distinct starts are vertex-disjoint. At `t = m + 1` an endpoint can meet another
route's starting vertex. The endpoint word is the table composite rotated by the
number of physical steps, including steps after the tables are exhausted. -/
theorem wrappedDeBruijnRoute_tableSwitch
    (index : (Fin (k + 1) → ZMod 2) ≃ Fin (2 ^ (k + 1))) (rows : List (List ℕ))
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (t : ℕ)
    (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1)
    (hrows : List.Forall₂ (fun i (row : List ℕ) =>
      ∃ G, IsBitGate i G ∧ ∀ w, row.getD (index w).val 0 = (index (G w)).val)
      (downSchedule (k + 1)) rows)
    (hπ : ∀ w, rows.foldl (fun j row => row.getD j 0) (index w).val = (index (π w)).val) :
    let dir := wrappedDeBruijnTableSwitch index rows ℓ₀
    (∀ w j, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word j = π w (j - Fin.ofNat (k + 1) t)) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  let η := tableControl index rows
  have hlength : rows.length = (k + 1) ^ 2 := hrows.length_eq.symm.trans (length_downSchedule _)
  have hstep (s : ℕ) (hs : s < rows.length) :
      (∀ w, η s (flipBit (stageTarget k s) w) = η s w) ∧
      ∀ w, rows[s].getD (index w).val 0 = (index (bitGate (stageTarget k s) (η s) w)).val := by
    have hs' : s < (k + 1) ^ 2 := hs.trans_eq hlength
    have hi : s < (downSchedule (k + 1)).length := hs.trans_eq hrows.length_eq.symm
    have hrow := hrows.get hi hs
    change ∃ G, IsBitGate (downSchedule (k + 1))[s] G ∧
      ∀ w, rows[s].getD (index w).val 0 = (index (G w)).val at hrow
    rw [← stageTarget_eq_downSchedule (k := k) s hs'] at hrow
    obtain ⟨_, ⟨ctrl, hignore, rfl⟩, hlookup⟩ := hrow
    have hdecoded (w : Fin (k + 1) → ZMod 2) :
        Fin.ofNat _ (rows[s].getD (index w).val 0) = index (bitGate (stageTarget k s) ctrl w) := by
      apply Fin.ext
      rw [Fin.val_ofNat, hlookup, Nat.mod_eq_of_lt (Fin.isLt _)]
    have he : η s = ctrl := by
      funext w
      simp only [η, tableControl, List.getElem?_eq_getElem hs, hdecoded, Equiv.symm_apply_apply,
        bitGate_apply_self, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [he]
    exact ⟨hignore, hlookup⟩
  have hzero (s : ℕ) (hs : rows.length ≤ s) : η s = fun _ => 0 := by
    funext w
    simp only [η, tableControl, List.getElem?_eq_none hs]
  have hprefix (w : Fin (k + 1) → ZMod 2) : prefixGates η rows.length w = π w := by
    have hf := List.foldl_take_invariant rows (fun j row => row.getD j 0) (index w).val
      (fun s j => j = (index (prefixGates η s w)).val) rfl
      (fun s hs j hj => by
        rw [hj, prefixGates]
        exact (hstep s hs).2 _) rows.length le_rfl
    rw [List.take_length, hπ] at hf
    exact index.injective (Fin.ext hf.symm)
  have htail := prefixGates_add_of_zero η rows.length (t - rows.length) hzero
  rw [Nat.add_sub_of_le (hlength.le.trans hmin)] at htail
  refine ⟨fun w j => ?_, fun s hs => stageSwitch_injective η ℓ₀ s (hs.trans hmax) ?_⟩
  · change (wrappedDeBruijnRoute (stageSwitch η ℓ₀) ⟨w, ℓ₀⟩ t).word j = _
    rw [route_word η ℓ₀ w t hmax, wordRoute_eq_rot_prefix, htail, hprefix, wordPerm, read_pow_apply]
  · intro r _ w
    simp only [Nat.zero_add]
    by_cases hr : r < rows.length
    · exact (hstep r hr).1 w
    · rw [hzero r (Nat.le_of_not_gt hr)]

private theorem exists_wrappedDeBruijnRoute_perm_steps (π : Equiv.Perm (Fin (k + 1) → ZMod 2))
    (ℓ₀ : Fin (m + 1)) (t : ℕ) (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1) :
    ∃ dir : WrappedDeBruijnVertex k m → ZMod 2,
      (∀ w, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word = π w) ∧
        ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  let d := (k + 1) ^ 2
  let σ := wrappedDeBruijnRead k ^ t
  let undoRotation := Equiv.piCongrLeft' (fun _ => ZMod 2) σ
  obtain ⟨η, hπ, hign⟩ := exists_factorization (π.trans undoRotation)
  let padded (s : ℕ) := if s < d then η s else fun _ => 0
  have hprefix (s : ℕ) (hs : s ≤ d) : prefixGates padded s = prefixGates η s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [prefixGates, prefixGates, ih (by omega), show padded s = η s from ite_eq_left hs]
  have htail (extra : ℕ) : prefixGates padded (d + extra) = prefixGates padded d :=
    prefixGates_add_of_zero padded d extra fun s hs => ite_eq_right (Nat.not_lt_of_ge hs)
  have hpad : prefixGates padded t = prefixGates η d := by
    rw [← Nat.add_sub_of_le (show d ≤ t from hmin), htail, hprefix d le_rfl]
  refine ⟨stageSwitch padded ℓ₀, ?_, ?_⟩
  · intro w
    rw [route_word padded ℓ₀ w t hmax, wordRoute_eq_rot_prefix, hpad, ← hπ]
    change wordPerm σ (wordPerm σ.symm (π w)) = π w
    rw [wordPerm_mul, show σ.symm = σ⁻¹ from rfl, inv_mul_cancel, wordPerm_one]
  · intro s hs
    refine stageSwitch_injective padded ℓ₀ s (hs.trans hmax) fun j _ u => ?_
    by_cases hj : j < d
    · simpa only [padded, ite_eq_left hj] using hign j hj u
    · simp [padded, hj]

/-- Every permutation of `(k + 1)`-bit words is realized by one static switch setting on the
wrapped de Bruijn graph. With `(k + 1) ^ 2 ≤ m + 1` layers, the stage at a vertex is the cyclic
offset of its layer from `ℓ₀`, so the route may wrap. The setting sends every word `w` to `π w`
in `(k + 1) ^ 2` steps, and the routes are injective at every step `s ≤ (k + 1) ^ 2`.

The switch at stage `s` is the stage-`s` gate of a `downSchedule (k + 1)` factorization of `π`,
pulled back along the de Bruijn rotation. This is a step toward the routing in
[BenSassonSudan2008], §5.2. The wires along the route are
`exists_color_wrappedDeBruijnRoute_perm`. -/
theorem exists_wrappedDeBruijnRoute_perm (π : Equiv.Perm (Fin (k + 1) → ZMod 2))
    (ℓ₀ : Fin (m + 1)) (hm : (k + 1) ^ 2 ≤ m + 1) :
    ∃ dir : WrappedDeBruijnVertex k m → ZMod 2,
      (∀ w, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ ((k + 1) ^ 2)).word = π w) ∧
        ∀ s ≤ (k + 1) ^ 2, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s :=
  exists_wrappedDeBruijnRoute_perm_steps π ℓ₀ ((k + 1) ^ 2) le_rfl hm

/-- One switch setting and one wire, chosen from `π` and `ℓ₀`, carry every coloring of the
source words, when `(k + 1) ^ 2 ≤ m`.

`dir` is the switch setting of `exists_wrappedDeBruijnRoute_perm`. A vertex carries
`some (dir v)` when it lies on `wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩` at some step
`s < (k + 1) ^ 2`, and `none` otherwise. Neither depends on the color type or on the
assignment. For every type `A` in the theorem's universe and every `val`, some coloring of
`wrappedDeBruijnWireInstance` sends `⟨w, ℓ₀⟩` to `val w`, satisfies the wire constraint at
every vertex, and still has color `val w` at step `(k + 1) ^ 2`. The word there is `π w`.

`(k + 1) ^ 2 ≤ m` is stricter than the routing hypothesis `(k + 1) ^ 2 ≤ m + 1`. Equality
with `m + 1` puts that endpoint on the layer of `ℓ₀`, and the wire into it forces the color
of `π w` to equal the color of `w`. Step `0` is wired and lies on the starting layer either
way. The compiled copy-chain placement uses a shorter segment and places gates on the final
layer. This is a step toward the wiring in [BenSassonSudan2008], §5.2 (#8457). -/
theorem exists_color_wrappedDeBruijnRoute_perm.{u}
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (hm : (k + 1) ^ 2 ≤ m) :
    ∃ (dir : WrappedDeBruijnVertex k m → ZMod 2)
      (wire : WrappedDeBruijnVertex k m → Option (ZMod 2)),
        (∀ w, ∀ s < (k + 1) ^ 2,
          wire (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s) =
            some (dir (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s))) ∧
          (∀ u, wire u ≠ none →
            ∃ w, ∃ s < (k + 1) ^ 2, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = u) ∧
          (∀ w, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ ((k + 1) ^ 2)).word = π w) ∧
            ∀ {A : Type u} (val : (Fin (k + 1) → ZMod 2) → A),
              ∃ color : WrappedDeBruijnVertex k m → A,
                (∀ w, color ⟨w, ℓ₀⟩ = val w) ∧
                  (∀ v, (wrappedDeBruijnWireInstance A k m wire).Valid color v) ∧
                    ∀ w,
                      color (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ ((k + 1) ^ 2)) = val w := by
  obtain ⟨dir, hroute, hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm π ℓ₀ (hm.trans (Nat.le_succ m))
  classical
  let wire : WrappedDeBruijnVertex k m → Option (ZMod 2) := fun u =>
    if ∃ w, ∃ s < (k + 1) ^ 2, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = u then
      some (dir u) else none
  have hon : ∀ w, ∀ s < (k + 1) ^ 2,
      wire (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s) =
        some (dir (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s)) := fun w s hs => by
    unfold wire
    exact ite_eq_left ⟨w, s, hs, rfl⟩
  have hoff : ∀ u, wire u ≠ none →
      ∃ w, ∃ s < (k + 1) ^ 2, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = u := fun u hu => by
    by_contra h
    exact hu (by
      unfold wire
      exact ite_eq_right h)
  refine ⟨dir, wire, hon, hoff, hroute, ?_⟩
  intro A val
  have : Inhabited A := ⟨val fun _ => (0 : ZMod 2)⟩
  obtain ⟨color, hsrc, hvalid⟩ := exists_color_wrappedDeBruijnWireInstance
    (src := fun w => ⟨w, ℓ₀⟩) hm (fun _ _ => rfl) hinj hon hoff val
  refine ⟨color, hsrc, hvalid, ?_⟩
  intro w
  rw [color_wrappedDeBruijnRoute_eq (fun s hs => hon w s hs)
    (fun s hs => hvalid (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s))]
  exact hsrc w

/-- Place a gate at its label word with a zero bit on each end. -/
@[expose] def wrappedDeBruijnGateWord (n : ℕ) : (Fin n → ZMod 2) ↪ (Fin (n + 2) → ZMod 2) where
  toFun w := Fin.snoc (Fin.cons 0 w) 0
  inj' := (Fin.snoc_left_injective 0).comp (Fin.cons_right_injective 0)

/-- Identify each input port by the edge bit from its gate. -/
@[expose] def wrappedDeBruijnGateInputWord (n : ℕ) :
    ((Fin n → ZMod 2) × ZMod 2) ↪ (Fin (n + 2) → ZMod 2) where
  toFun p := Fin.cons p.2 (Fin.cons 0 p.1)
  inj' := by
    intro p q h
    obtain ⟨hb, hw⟩ := Fin.cons_injective2 h
    exact Prod.ext (Fin.cons_right_injective 0 hw) hb

/-- The input port is the successor of its gate along the port's edge bit. -/
theorem wrappedDeBruijnWordStep_gateWord {n : ℕ} (p : (Fin n → ZMod 2) × ZMod 2) :
    wrappedDeBruijnWordStep p.2 (wrappedDeBruijnGateWord n p.1) =
      wrappedDeBruijnGateInputWord n p := by
  let w : Fin (n + 1) → ZMod 2 := Fin.cons 0 p.1
  let u : Fin (n + 2) → ZMod 2 := Fin.snoc w 0
  change (Fin.cons (u (Fin.last _) + p.2) (fun i => u i.castSucc) : Fin (n + 2) → ZMod 2) =
    Fin.cons p.2 w
  simp only [u, Fin.snoc_last, Fin.snoc_castSucc, zero_add]

/-- Put the gate for a label at the word with a zero on each end, on the last layer. -/
def wrappedDeBruijnGateAt {n m : ℕ} (gate : (Fin n → ZMod 2) → Option (Bool → Bool → Bool))
    (v : WrappedDeBruijnVertex (n + 1) m) : Option (Bool → Bool → Bool) :=
  let label := Fin.tail (Fin.init v.word)
  if v = ⟨wrappedDeBruijnGateWord n label, Fin.last m⟩ then gate label else none

/-- A placed gate occurs precisely at its label's vertex on the last layer. -/
theorem wrappedDeBruijnGateAt_eq_some_iff {n m : ℕ}
    (gate : (Fin n → ZMod 2) → Option (Bool → Bool → Bool))
    (v : WrappedDeBruijnVertex (n + 1) m) (f : Bool → Bool → Bool) :
    wrappedDeBruijnGateAt gate v = some f ↔
      ∃ g, ⟨wrappedDeBruijnGateWord n g, Fin.last m⟩ = v ∧ gate g = some f := by
  constructor
  · simp only [wrappedDeBruijnGateAt]
    split
    · rename_i h
      exact fun hf => ⟨_, h.symm, hf⟩
    · exact fun h => nomatch h
  · rintro ⟨g, rfl, hg⟩
    have hl : Fin.tail (Fin.init (wrappedDeBruijnGateWord n g)) = g := by
      change Fin.tail (Fin.init (Fin.snoc (Fin.cons 0 g) 0 : Fin (n + 2) → ZMod 2)) = g
      rw [Fin.init_snoc, Fin.tail_cons]
    simp only [wrappedDeBruijnGateAt, hl, ite_true, hg]

/-- Even a gate word carrying an AND gate is inactive one layer before the gates. -/
private example :
    let gate (_ : Fin 3 → ZMod 2) : Option (Bool → Bool → Bool) := some (· && ·)
    let word := wrappedDeBruijnGateWord 3 ((BitString.zmodEquivFin 3).symm 1)
    (wrappedDeBruijnGateAt gate ⟨word, (26 : Fin 27)⟩).map (fun f => f true false) =
      some false ∧ (wrappedDeBruijnGateAt gate ⟨word, (25 : Fin 27)⟩).isNone := by decide

/-- Identify each output port by the edge bit pointing back to its gate. -/
@[expose] def wrappedDeBruijnGateOutputWord (n : ℕ) :
    ((Fin n → ZMod 2) × ZMod 2) ↪ (Fin (n + 2) → ZMod 2) where
  toFun p := Fin.snoc (Fin.snoc p.1 0) (-p.2)
  inj' := by
    intro p q h
    obtain ⟨hw, hb⟩ := Fin.snoc_injective2 h
    exact Prod.ext (Fin.snoc_left_injective 0 hw) (neg_injective hb)

/-- The gate is the successor of its output port along the port's edge bit. -/
theorem wrappedDeBruijnWordStep_gateOutputWord {n : ℕ} (p : (Fin n → ZMod 2) × ZMod 2) :
    wrappedDeBruijnWordStep p.2 (wrappedDeBruijnGateOutputWord n p) =
      wrappedDeBruijnGateWord n p.1 := by
  let w : Fin (n + 1) → ZMod 2 := Fin.snoc p.1 0
  let u : Fin (n + 2) → ZMod 2 := Fin.snoc w (-p.2)
  change (Fin.cons (u (Fin.last _) + p.2) (fun i => u i.castSucc) : Fin (n + 2) → ZMod 2) =
    Fin.snoc (Fin.cons 0 p.1) 0
  simp only [u, w, Fin.snoc_last, Fin.snoc_castSucc, neg_add_cancel, Fin.cons_snoc_eq_snoc_cons]

/-- Route a partial matching, given by two embeddings of the same finite wire index type.
On a word width of `n + 2` and at least `(n + 2) ^ 2 + 2` cyclic layers, start at the chosen
input ports at layer zero and reach the chosen output ports one layer before the gates at the
last layer. The routes are disjoint at each step. -/
theorem exists_wrappedDeBruijnRoute_gatePorts {n m : ℕ} {ι : Type*} [Finite ι]
    (input output : ι ↪ ((Fin n → ZMod 2) × ZMod 2)) (hm : (n + 2) ^ 2 + 1 ≤ m) :
    ∃ dir : WrappedDeBruijnVertex (n + 1) m → ZMod 2,
      (∀ i, wrappedDeBruijnRoute dir ⟨wrappedDeBruijnGateInputWord n (input i), 0⟩
        (m - 1) = ⟨wrappedDeBruijnGateOutputWord n (output i), Fin.ofNat _ (m - 1)⟩) ∧
        ∀ s ≤ m - 1, Function.Injective fun i =>
          wrappedDeBruijnRoute dir ⟨wrappedDeBruijnGateInputWord n (input i), 0⟩ s := by
  let src := input.trans (wrappedDeBruijnGateInputWord n)
  let dst := output.trans (wrappedDeBruijnGateOutputWord n)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair src dst src.injective dst.injective
  have hmin : (n + 2) ^ 2 ≤ m - 1 := by omega
  obtain ⟨dir, hroute, hinj⟩ := exists_wrappedDeBruijnRoute_perm_steps (k := n + 1)
    (m := m) π 0 (m - 1) hmin (by omega)
  refine ⟨dir, ?_, fun s hs => (hinj s hs).comp src.injective⟩
  intro i
  refine WrappedDeBruijnVertex.ext ((hroute (src i)).trans (hπ i)) ?_
  simpa only [src, Function.Embedding.trans_apply, zero_add] using
    wrappedDeBruijnRoute_layer dir ⟨src i, 0⟩ (m - 1)

/-- With `n = ⌈log₂ g⌉` label bits, the width-`n + 2` graph with a gate layer and a routing
segment has room for `g` gate labels. Its total vertex count is at most `8 * max g 1` times
its number of layers, including at `g = 0`. -/
theorem wrappedDeBruijnGatePlacement_size (g m : ℕ) :
    let n := Nat.clog 2 g
    g ≤ Fintype.card (Fin n → ZMod 2) ∧
      Fintype.card (WrappedDeBruijnVertex (n + 1) m) ≤ 8 * max g 1 * (m + 1) := by
  simp only [WrappedDeBruijnVertex.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  refine ⟨Nat.le_pow_clog Nat.one_lt_two g, Nat.mul_le_mul_right _ ?_⟩
  rw [pow_add]
  by_cases hg : g = 0
  · simp [hg]
  · have h := Nat.pow_clog_le_mul Nat.one_lt_two hg
    omega

private theorem exists_of_extend_eq_some {α β γ : Type*} {index : α → β} {entry : α → Option γ}
    {v : β} {a : γ} (h : Function.extend index entry (fun _ => none) v = some a) :
    ∃ i, index i = v := by
  by_contra hnone
  rw [Function.extend_apply' _ _ _ hnone] at h
  cases h

/-- With disjoint routes from the input pins to their supplying ports, the
placement with a final wire to each supplier satisfies exactly the gate
equations. The given wire must follow precisely these routes and final edges. -/
theorem wrappedDeBruijnWireGateInstance_gatePorts_iff {n m : ℕ}
    (gate : (Fin n → ZMod 2) → Option (Bool → Bool → Bool))
    (supply : ({g // (gate g).isSome} × ZMod 2) → (Fin n → ZMod 2) × ZMod 2)
    (hm : 0 < m) (dir : WrappedDeBruijnVertex (n + 1) m → ZMod 2)
    (wire : WrappedDeBruijnVertex (n + 1) m → Option (ZMod 2)) :
    let d := m - 1
    let Port := {g // (gate g).isSome} × ZMod 2
    let Vertex := WrappedDeBruijnVertex (n + 1) m
    let gateV (g : Fin n → ZMod 2) : Vertex := ⟨wrappedDeBruijnGateWord n g, Fin.last m⟩
    let src (p : Port) : Vertex := ⟨wrappedDeBruijnGateInputWord n (p.1.val, p.2), 0⟩
    let path (p : Port × Fin (d + 1)) := wrappedDeBruijnRoute dir (src p.1) p.2.val
    let edge (p : Port × Fin (d + 1)) := if p.2.val < d then dir (path p) else (supply p.1).2
    (∀ p : Port, path (p, Fin.last d) =
      ⟨wrappedDeBruijnGateOutputWord n (supply p), Fin.ofNat _ d⟩) →
    Function.Injective path →
    (∀ v b, wire v = some b ↔ ∃ p, path p = v ∧ edge p = b) →
    ∀ val : (Fin n → ZMod 2) → Bool,
      (∃ color : Vertex → Bool, (∀ g, color (gateV g) = val g) ∧
        ∀ v, (wrappedDeBruijnWireGateInstance _ _ wire (wrappedDeBruijnGateAt gate)).Valid
          color v) ↔
        ∀ g f (h : gate g = some f),
          val g = f (val (supply (⟨g, congrArg Option.isSome h⟩, 0)).1)
            (val (supply (⟨g, congrArg Option.isSome h⟩, 1)).1) := by
  intro d Port Vertex gateV src path edge hend hPathInj hwire val
  have hd : d + 1 = m := by
    change (m - 1) + 1 = m
    omega
  have hGateInj : Function.Injective gateV := fun _ _ h =>
    (wrappedDeBruijnGateWord n).injective (congrArg WrappedDeBruijnVertex.word h)
  have hApart (g) : ¬∃ p, path p = gateV g := by
    rintro ⟨⟨p, s⟩, h⟩
    have hs := val_wrappedDeBruijnRoute_layer_of_zero dir (src p) rfl
      ((Nat.le_of_lt_succ s.isLt).trans (Nat.sub_le m 1))
    exact s.isLt.ne (hs.symm.trans
      ((congrArg (Fin.val ∘ WrappedDeBruijnVertex.layer) h).trans hd.symm))
  have hInput (g : {g // (gate g).isSome}) (b : ZMod 2) :
      wrappedDeBruijnSuccessor b (gateV g) = src (g, b) := by
    refine WrappedDeBruijnVertex.ext (wrappedDeBruijnWordStep_gateWord (g.val, b)) (Fin.ext ?_)
    simp [gateV, src, wrappedDeBruijnSuccessor]
  have hOutput (p : Port) :
      wrappedDeBruijnSuccessor (supply p).2 (path (p, Fin.last d)) = gateV (supply p).1 := by
    rw [hend p]
    refine WrappedDeBruijnVertex.ext (wrappedDeBruijnWordStep_gateOutputWord _) (Fin.ext ?_)
    change (Fin.ofNat (m + 1) d + 1).val = m
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (show d < m + 1 by omega),
      Fin.val_one', Nat.mod_eq_of_lt (show 1 < m + 1 by omega), hd,
      Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  have hWire (p : Port × Fin (d + 1)) : wire (path p) = some (edge p) :=
    (hwire _ _).mpr ⟨p, rfl, rfl⟩
  constructor
  · rintro ⟨color, hval, hvalid⟩
    have hPort (p : Port) : color (src p) = val (supply p).1 := by
      have hRoute := color_wrappedDeBruijnRoute_eq (v := src p) (t := d) (wire := wire)
        (dir := dir) (fun s hs => by
          simpa only [edge, ite_eq_left hs] using hWire (p, ⟨s, Nat.lt_succ_of_lt hs⟩))
        (fun s _ => (hvalid (wrappedDeBruijnRoute dir (src p) s)).1)
      have hLast := color_wrappedDeBruijnSuccessor_eq (hvalid (path (p, Fin.last d))).1
        (by simpa only [edge, Fin.val_last, lt_irrefl, ite_false] using hWire (p, Fin.last d))
      rw [hOutput, hval] at hLast
      exact hRoute.symm.trans hLast.symm
    intro g f hf
    have hg : (gate g).isSome := congrArg Option.isSome hf
    have hgate := (wrappedDeBruijnGateAt_eq_some_iff gate (gateV g) f).mpr ⟨g, rfl, hf⟩
    have he := (hvalid (gateV g)).2 f hgate
    change color (gateV g) = f (color (wrappedDeBruijnSuccessor 0 (gateV g)))
      (color (wrappedDeBruijnSuccessor 1 (gateV g))) at he
    rw [show color (gateV g) = val g from hval g, hInput ⟨g, hg⟩ 0, hInput ⟨g, hg⟩ 1,
      hPort, hPort] at he
    exact he
  · intro hval
    let color := Function.extend path (fun p => val (supply p.1).1)
      (Function.extend gateV val (fun _ => false))
    have hcolorGate (g) : color (gateV g) = val g := by
      rw [show color (gateV g) = Function.extend gateV val (fun _ => false) (gateV g) from
        Function.extend_apply' _ _ _ (hApart g), hGateInj.extend_apply]
    have hcolorPath (p) : color (path p) = val (supply p.1).1 := hPathInj.extend_apply _ _ p
    refine ⟨color, hcolorGate, fun v => ⟨?_, ?_⟩⟩
    · refine valid_wrappedDeBruijnWireInstance_iff.mpr fun b hb => ?_
      obtain ⟨⟨p, s⟩, rfl, rfl⟩ := (hwire v b).mp hb
      change color (wrappedDeBruijnSuccessor (edge (p, s)) (path (p, s))) = color (path (p, s))
      by_cases hs : s.val < d
      · rw [show edge (p, s) = dir (path (p, s)) from ite_eq_left hs]
        exact (hcolorPath (p, ⟨s.val + 1, Nat.succ_lt_succ hs⟩)).trans (hcolorPath (p, s)).symm
      · obtain rfl : s = Fin.last d :=
          Fin.ext (le_antisymm (Nat.le_of_lt_succ s.isLt) (le_of_not_gt hs))
        rw [show edge (p, Fin.last d) = (supply p).2 from ite_eq_right (Nat.lt_irrefl _),
          hOutput, hcolorGate, hcolorPath]
    · intro f hf
      obtain ⟨g, rfl, hg⟩ := (wrappedDeBruijnGateAt_eq_some_iff gate v f).mp hf
      have hocc : (gate g).isSome := congrArg Option.isSome hg
      change color (gateV g) = f (color (wrappedDeBruijnSuccessor 0 (gateV g)))
        (color (wrappedDeBruijnSuccessor 1 (gateV g)))
      rw [hcolorGate, hInput ⟨g, hocc⟩ 0, hInput ⟨g, hocc⟩ 1]
      exact (hval g f hg).trans (congrArg₂ f (hcolorPath ((⟨g, hocc⟩, 0), 0)).symm
        (hcolorPath ((⟨g, hocc⟩, 1), 0)).symm)

/-- A Boolean circuit given by optional gates and an injective assignment of their input ports to
supplying output ports has a wrapped de Bruijn coloring instance. An absent gate leaves its
label's color free. The port assignment permits at most two uses of each output, and counts
two pins of the same gate as separate uses. Wires run from each input port to its supplying
output port and then to the supplying gate. Wire equality carries the color in either direction.

Gate labels occupy the last layer. The routing segment needs `(n + 2) ^ 2` steps or more. The
instance extends exactly the assignments of gate colors that satisfy the circuit equations,
so an output pin can be fixed in such an assignment.
This is an existence result for the circuit placement step of #8457. -/
theorem exists_wrappedDeBruijnWireGateInstance_gatePorts {n m : ℕ}
    (gate : (Fin n → ZMod 2) → Option (Bool → Bool → Bool))
    (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin n → ZMod 2) × ZMod 2))
    (hm : (n + 2) ^ 2 + 1 ≤ m) :
    ∃ (wire : WrappedDeBruijnVertex (n + 1) m → Option (ZMod 2))
      (gateAt : WrappedDeBruijnVertex (n + 1) m → Option (Bool → Bool → Bool)),
      ∀ val : (Fin n → ZMod 2) → Bool,
        (∃ color : WrappedDeBruijnVertex (n + 1) m → Bool,
          (∀ g, color ⟨wrappedDeBruijnGateWord n g, Fin.last _⟩ = val g) ∧
            ∀ v, (wrappedDeBruijnWireGateInstance _ _ wire gateAt).Valid color v) ↔
          ∀ g f (h : gate g = some f),
            val g = f (val (supply (⟨g, by simp [h]⟩, 0)).1)
              (val (supply (⟨g, by simp [h]⟩, 1)).1) := by
  let d := m - 1
  let Port := {g // (gate g).isSome} × ZMod 2
  let Vertex := WrappedDeBruijnVertex (n + 1) m
  let input : Port ↪ ((Fin n → ZMod 2) × ZMod 2) :=
    (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)
  obtain ⟨dir, hend, hinj⟩ := exists_wrappedDeBruijnRoute_gatePorts input supply hm
  let src (p : Port) : Vertex := ⟨wrappedDeBruijnGateInputWord n (input p), 0⟩
  let path (p : Port × Fin (d + 1)) := wrappedDeBruijnRoute dir (src p.1) p.2.val
  let edge (p : Port × Fin (d + 1)) := if p.2.val < d then dir (path p) else (supply p.1).2
  let wire := Function.extend path (fun p => some (edge p)) (fun _ => none)
  have hPathInj : Function.Injective path :=
    wrappedDeBruijnRoute_injective_prod (Nat.sub_le _ _) (fun _ _ => rfl) hinj
  refine ⟨wire, wrappedDeBruijnGateAt gate,
    wrappedDeBruijnWireGateInstance_gatePorts_iff gate supply (by omega) dir wire hend hPathInj ?_⟩
  intro v b
  constructor
  · intro hb
    obtain ⟨p, rfl⟩ := exists_of_extend_eq_some hb
    rw [show wire (path p) = some (edge p) from hPathInj.extend_apply _ _ p,
      Option.some_inj] at hb
    exact ⟨p, rfl, hb⟩
  · rintro ⟨p, rfl, rfl⟩
    exact hPathInj.extend_apply _ _ p

/-- A circuit with injectively assigned supplying ports admits a successor-supported CNF with at
most eight clauses per vertex plus eight for a designated output. An assignment to gate labels
extends to a satisfying coloring exactly when it obeys the gate equations and sets that output
to true. Any clock with enough routing layers works, including the verifier's selected clock for
a request of `(n + 2) ^ 2 + 2` layers. This is the semantic compilation step for circuits already
in port form under #8457. -/
theorem exists_wrappedDeBruijnCNF_gatePorts {n m : ℕ}
    (gate : (Fin n → ZMod 2) → Option (Bool → Bool → Bool))
    (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin n → ZMod 2) × ZMod 2))
    (output : Fin n → ZMod 2) (hm : (n + 2) ^ 2 + 1 ≤ m) :
    ∃ clauses : List (WrappedDeBruijnClause (n + 1) m),
      clauses.length ≤ (Fintype.card (WrappedDeBruijnVertex (n + 1) m) + 1) * 8 ∧
      ∀ val : (Fin n → ZMod 2) → Bool,
        (∃ color : WrappedDeBruijnVertex (n + 1) m → Bool,
          (∀ g, color ⟨wrappedDeBruijnGateWord n g, Fin.last _⟩ = val g) ∧
            (wrappedDeBruijnCNFOfClauses clauses).eval color = true) ↔
          (∀ g f (h : gate g = some f),
            val g = f (val (supply (⟨g, by simp [h]⟩, 0)).1)
              (val (supply (⟨g, by simp [h]⟩, 1)).1)) ∧ val output = true := by
  classical
  let Vertex := WrappedDeBruijnVertex (n + 1) m
  let vertices : List Vertex := Finset.univ.toList
  let out : Vertex := ⟨wrappedDeBruijnGateWord n output, Fin.last _⟩
  obtain ⟨wire, gateAt, hcolor⟩ := exists_wrappedDeBruijnWireGateInstance_gatePorts gate supply hm
  let gates := wrappedDeBruijnWireGateClauses vertices wire gateAt
  let forceTrue (_ : Vertex) : Option (Bool → Bool → Bool) := some (fun _ _ => true)
  let pin := wrappedDeBruijnWireGateClauses [out] (fun _ => none) forceTrue
  have hlen := length_wrappedDeBruijnWireGateClauses_le vertices wire gateAt
  have hpinLen := length_wrappedDeBruijnWireGateClauses_le [out] (fun _ => none) forceTrue
  refine ⟨gates ++ pin, ?_, fun val => ?_⟩
  · rw [List.length_append, Nat.add_mul]
    exact Nat.add_le_add (by simpa [vertices] using hlen) hpinLen
  have heval (color : Vertex → Bool) :
      (wrappedDeBruijnCNFOfClauses (gates ++ pin)).eval color = true ↔
        (∀ v, (wrappedDeBruijnWireGateInstance _ _ wire gateAt).Valid color v) ∧
          color out = true := by
    rw [show wrappedDeBruijnCNFOfClauses (gates ++ pin) =
      wrappedDeBruijnCNFOfClauses gates ++ wrappedDeBruijnCNFOfClauses pin from List.map_append,
      Cslib.Logic.PL.CNF.eval_append, Bool.and_eq_true]
    dsimp only [gates, pin]
    rw [eval_wrappedDeBruijnWireGateClauses_iff, eval_wrappedDeBruijnWireGateClauses_iff]
    simp [vertices, forceTrue, wrappedDeBruijnWireGateInstance,
      WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnWireAccepts]
  constructor
  · rintro ⟨color, hlabels, hworks⟩
    obtain ⟨hvalid, hout⟩ := (heval color).mp hworks
    exact ⟨(hcolor val).mp ⟨color, hlabels, hvalid⟩, (hlabels output).symm.trans hout⟩
  · rintro ⟨heqs, hout⟩
    obtain ⟨color, hlabels, hvalid⟩ := (hcolor val).mpr heqs
    exact ⟨color, hlabels, (heval color).mpr ⟨hvalid, (hlabels output).trans hout⟩⟩

end Cslib.PCP
