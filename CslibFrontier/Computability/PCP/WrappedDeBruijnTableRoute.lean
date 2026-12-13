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
-/

public section

namespace Cslib.PCP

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
    (∀ w j, (wrappedDeBruijnRoute dir (w, ℓ₀) t).1 j = π w (j - Fin.ofNat (k + 1) t)) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir (w, ℓ₀) s := by
  obtain ⟨hrows, hfold⟩ := bitGateDownTables_spec π perm hlen hperm
  exact wrappedDeBruijnRoute_tableSwitch (routingIndex (k + 1)) _ π ℓ₀ t hmin hmax
    (hrows.imp fun _ _ h => h.2) hfold

/-- Five steps on six layers wrap from layer four to layer three. The fifth
step puts the set bit of the permuted index one into the high position. -/
private example :
    let index := routingIndex 2
    let dir : WrappedDeBruijnVertex 1 5 → ZMod 2 :=
      wrappedDeBruijnPermutationTableSwitch [1, 0, 2, 3] 4
    let dest := wrappedDeBruijnRoute dir (index.symm 0, 4) 5
    (index dest.1).val = 2 ∧ dest.2.val = 3 := by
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
  · change (index (wrappedDeBruijnRoute dir (index.symm 0, 4) 5).1).val = 2
    rw [show (wrappedDeBruijnRoute dir (index.symm 0, 4) 5).1 = _ from funext h]
    decide
  · change (wrappedDeBruijnRoute dir (index.symm 0, 4) 5).2.val = 3
    rw [val_wrappedDeBruijnRoute_snd]
    decide

end Cslib.PCP
