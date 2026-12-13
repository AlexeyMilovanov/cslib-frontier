/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain.WordGates
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
import CslibFrontier.Computability.PolyTime.PermutationTable

/-!
# Executable port pairs for wrapped de Bruijn routing

`wrappedDeBruijnCopyChainPairs` lists the input and supplying output endpoints
of each occupied copy-chain pin as little-endian indices. Each pair specifies a
route from a gate's input port to the output port supplying that argument.
`wrappedDeBruijnCopyChainTable` completes these pairs to a permutation table on
all routing words.

## Main results

* `Cslib.PCP.wrappedDeBruijnCopyChainPairs_spec`: the bounded, injective endpoint
  lists match the ports of the word-indexed copy-chain circuit.
* `Cslib.PCP.wrappedDeBruijnCopyChainTable_spec`: the completed table routes each
  occupied pin to its supplying port.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits.Boolean

private def pinIndex (n : ℕ) : Fin (n * 2) ≃ Fin n × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def portPair (highBit inputs : ℕ) (rows : List CopyChainGateRow)
    (pin : Fin rows.length × Bool) : ℕ × ℕ :=
  let supply := rows[pin.1.val].supply pin.2
  (4 * (inputs + pin.1.val) + pin.2.toNat, supply.1 + highBit * supply.2.toNat)

/-- List the endpoint pairs in row order, with the zero pin before the one pin.
The words have `width` label bits and two additional port bits. -/
def wrappedDeBruijnCopyChainPairs (width inputs : ℕ) (rows : List CopyChainGateRow) :
    List (ℕ × ℕ) :=
  let highBit := 2 ^ (width + 1)
  List.ofFn (portPair highBit inputs rows ∘ pinIndex rows.length)

local notation "wordIndex" => (fun n : ℕ =>
  Equiv.trans (Equiv.piCongrRight fun _ : Fin n => RingEquiv.toEquiv BitString.bitEquiv)
    (BitString.equivFin n))

private theorem index_gateInput {w : ℕ} (g : Fin w → ZMod 2) (b : ZMod 2) :
    (wordIndex (w + 2) (wrappedDeBruijnGateInputWord w (g, b))).val =
      4 * (wordIndex w g).val + (BitString.bitEquiv b).toNat := by
  change (BitString.equivFin _
    (BitString.bitEquiv ∘ (Fin.cons b (Fin.cons 0 g) : Fin (w + 2) → ZMod 2))).val = _
  rw [Fin.comp_cons, Fin.comp_cons, map_zero,
    BitString.val_equivFin_cons, BitString.val_equivFin_cons]
  change (BitString.bitEquiv b).toNat + 2 * (0 + 2 * (wordIndex w g).val) = _
  omega

private theorem index_gateOutput {w : ℕ} (port : (Fin w → ZMod 2) × ZMod 2) :
    (wordIndex (w + 2) (wrappedDeBruijnGateOutputWord w port)).val =
      (wordIndex w port.1).val + 2 ^ (w + 1) * (BitString.bitEquiv port.2).toNat := by
  obtain ⟨g, b⟩ := port
  change (BitString.equivFin _
    (BitString.bitEquiv ∘ (Fin.snoc (Fin.snoc g 0) (-b) : Fin (w + 2) → ZMod 2))).val = _
  rw [ZMod.neg_eq_self_mod_two, Fin.comp_snoc, Fin.comp_snoc, map_zero,
    BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last,
    BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last]
  change (wordIndex w g).val + 0 * 2 ^ w + _ = _
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm _ (2 ^ (w + 1))]

/-- The endpoint columns are injective and fit the routing word width. A pair is
present exactly when it connects an occupied input pin to its supplying port. -/
theorem wrappedDeBruijnCopyChainPairs_spec {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) :
    let rows := copyChainGateRows inputs gates
    let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
    let gate := copyChainWordGate (wordIndex width) inputs rows
    let supply := copyChainWordSupply (wordIndex width) inputs gates hargs hroom
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
      (∀ p ∈ pairs, p.1 < 2 ^ (width + 2) ∧ p.2 < 2 ^ (width + 2)) ∧
      ∀ p, p ∈ pairs ↔
        ∃ (g : Fin width → ZMod 2) (hg : (gate g).isSome) (b : ZMod 2),
          p = ((wordIndex (width + 2) (wrappedDeBruijnGateInputWord width (g, b))).val,
            (wordIndex (width + 2)
              (wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b)))).val) := by
  intro rows pairs gate supply
  have hrows : inputs + rows.length ≤ 2 ^ width := by
    change inputs + (copyChainGateRows inputs gates).length ≤ _
    rw [length_copyChainGateRows]
    omega
  let positions := copyChainActiveWordEquiv (wordIndex width) inputs rows hrows
  let pin := Equiv.prodCongr positions BitString.bitEquiv.symm.toEquiv
  let src := (wrappedDeBruijnGateInputWord width).trans (wordIndex (width + 2)).toEmbedding
  let dst := (wrappedDeBruijnGateOutputWord width).trans (wordIndex (width + 2)).toEmbedding
  let fromPin (p : {g // (gate g).isSome} × ZMod 2) := src (p.1.val, p.2)
  have he (p : Fin rows.length × Bool) :
      portPair (2 ^ (width + 1)) inputs rows p =
        ((fromPin (pin p)).val, (dst (supply (pin p))).val) := by
    have hs := copyChainWordSupply_at (wordIndex width) inputs gates hargs hroom p.1 (pin p).2
    change ((wordIndex width (supply (pin p)).1).val,
      BitString.bitEquiv (supply (pin p)).2) =
      rows[p.1.val].supply (BitString.bitEquiv (pin p).2) at hs
    have hbit : BitString.bitEquiv (pin p).2 = p.2 := BitString.bitEquiv.apply_symm_apply _
    rw [hbit] at hs
    have hword : (wordIndex width (positions p.1).val).val = inputs + p.1.val :=
      copyChainActiveWordEquiv_index (wordIndex width) inputs rows hrows p.1
    simp only [portPair, fromPin, src, dst, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, pin, Equiv.prodCongr_apply, Prod.map, index_gateInput,
      index_gateOutput, hword, ← hs]
    exact Prod.ext (congrArg (fun b : Bool => 4 * (inputs + p.1.val) + b.toNat) hbit.symm) rfl
  have hfrom : Function.Injective fromPin := by
    intro a b hab
    obtain ⟨hword, hbit⟩ := Prod.ext_iff.mp (src.injective hab)
    exact Prod.ext (Subtype.ext hword) hbit
  have hpairs : pairs = List.ofFn (fun i =>
      let p := pin (pinIndex rows.length i)
      ((fromPin p).val, (dst (supply p)).val)) := by
    unfold pairs wrappedDeBruijnCopyChainPairs
    exact congrArg List.ofFn (funext fun i => he (pinIndex rows.length i))
  rw [hpairs, List.map_ofFn, List.map_ofFn]
  simp only [List.mem_ofFn]
  refine ⟨List.nodup_ofFn_ofInjective (Fin.val_injective.comp
      (hfrom.comp (pin.injective.comp (pinIndex rows.length).injective))),
    List.nodup_ofFn_ofInjective (Fin.val_injective.comp
      (dst.injective.comp (supply.injective.comp (pin.injective.comp
        (pinIndex rows.length).injective)))),
    ?_, fun p => ?_⟩
  · rintro p ⟨i, rfl⟩
    exact ⟨(fromPin _).isLt, (dst (supply _)).isLt⟩
  constructor
  · rintro ⟨i, rfl⟩
    let port := pin (pinIndex rows.length i)
    exact ⟨port.1.val, port.1.property, port.2, rfl⟩
  · rintro ⟨g, hg, b, rfl⟩
    obtain ⟨a, ha⟩ := pin.surjective (⟨g, hg⟩, b)
    exact ⟨(pinIndex rows.length).symm a, by
      simp only [Equiv.apply_symm_apply, ha]
      rfl⟩

/-- Complete the occupied port matching to a table on all width-`width + 2` words. -/
def wrappedDeBruijnCopyChainTable (width inputs : ℕ) (rows : List CopyChainGateRow) : List ℕ :=
  PermutationTable.complete (2 ^ (width + 2)) (wrappedDeBruijnCopyChainPairs width inputs rows)

/-- The completed table implements a word permutation that sends each occupied
gate's input port to the recorded supplier's output port. -/
theorem wrappedDeBruijnCopyChainTable_spec {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) :
    let rows := copyChainGateRows inputs gates
    let table := wrappedDeBruijnCopyChainTable width inputs rows
    let gate := copyChainWordGate (wordIndex width) inputs rows
    let supply := copyChainWordSupply (wordIndex width) inputs gates hargs hroom
    let index := wordIndex (width + 2)
    ∃ π : Equiv.Perm (Fin (width + 2) → ZMod 2), table.length = 2 ^ (width + 2) ∧
      (∀ w, table.getD (index w).val 0 = (index (π w)).val) ∧
      ∀ (g : Fin width → ZMod 2) (hg : (gate g).isSome) (b : ZMod 2),
        π (wrappedDeBruijnGateInputWord width (g, b)) =
          wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b)) := by
  intro rows table gate supply index
  let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
  obtain ⟨hs, ht, hbounds, hmem⟩ := wrappedDeBruijnCopyChainPairs_spec inputs gates hargs hroom
  obtain ⟨σ, hlen, hlookup, hfixed⟩ :=
    PermutationTable.complete_spec (2 ^ (width + 2)) pairs hs ht hbounds
  refine ⟨(index.trans σ).trans index.symm, hlen, ?_, ?_⟩
  · intro w
    change table.getD (index w).val 0 = (index (index.symm (σ (index w)))).val
    rw [Equiv.apply_symm_apply]
    exact hlookup (index w)
  · intro g hg b
    let src := wrappedDeBruijnGateInputWord width (g, b)
    let dst := wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b))
    let p := ((index src).val, (index dst).val)
    have hp : p ∈ pairs := (hmem p).mpr ⟨g, hg, b, rfl⟩
    apply index.injective
    change index (index.symm (σ (index src))) = index dst
    rw [Equiv.apply_symm_apply]
    exact Fin.ext ((hlookup (index src)).symm.trans (hfixed p hp))

/-- Two width-two rows use the low input-port bit and the high output-port bit.
The pins of each row stay adjacent in the endpoint list. -/
private example : wrappedDeBruijnCopyChainPairs 2 1
    [⟨some .and, (1, true), (0, false)⟩, ⟨none, (2, false), (3, true)⟩] =
    [(4, 9), (5, 0), (8, 2), (9, 11)] := by decide

end Cslib.PCP
