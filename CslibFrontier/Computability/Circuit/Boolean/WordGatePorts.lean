/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.BoundedFanOut
import CslibFrontier.Computability.Circuit.Program

/-!
# Word-indexed Boolean circuit ports

View each wire as a label. A gate with fewer than two inputs ignores the extra pins. Apply
bounded fan-out normalization and extend its gates by absent gates at the unused word labels.
The resulting port assignment is injective, and solutions retain the original circuit trace.
This is the semantic circuit adapter for the wrapped de Bruijn routing in #8457.

## Main results

* `Cslib.Circuits.Circuit.exists_wordGatePorts`: assign word labels to a fan-in-two circuit
  and characterize its accepting inputs by the gate equations on the resulting word labels.
-/

public section

namespace Cslib.Circuits

/-- A Boolean circuit with at most two arguments per gate has an injective port assignment
on word labels with room for five times the wire count. A valuation extending the given input
bits satisfies the new equations and sets the designated output to true exactly when the
circuit accepts that input. The output may be an input wire. -/
theorem Circuit.exists_wordGatePorts {σ : Signature} {n w : ℕ} (c : Circuit σ n 1)
    (I : Interpretation σ Bool) (hfan : c.FanInAtMost 2) (hroom : 5 * (n + c.size) ≤ 2 ^ w) :
    ∃ (input : Fin n ↪ (Fin w → ZMod 2)) (output : Fin w → ZMod 2)
      (gate : (Fin w → ZMod 2) → Option (Bool → Bool → Bool))
      (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin w → ZMod 2) × ZMod 2)),
      ∀ x : Fin n → Bool,
        (∃ val : (Fin w → ZMod 2) → Bool, (∀ i, val (input i) = x i) ∧ val output = true ∧
          ∀ g f (hf : gate g = some f), val g =
            f (val (supply (⟨g, by simp [hf]⟩, 0)).1) (val (supply (⟨g, by simp [hf]⟩, 1)).1)) ↔
        c.eval I x 0 = true := by
  classical
  let W := Wire n c.size
  let Word := Fin w → ZMod 2
  let line := c.program.lines
  let bin (j : Fin c.size) (a b : Bool) := I (line j).op fun i => if i.val = 0 then a else b
  let gate : W → Option (Bool → Bool → Bool) := Wire.elim (fun _ => none) (some ∘ bin)
  let pin (j : Fin c.size) (b : ZMod 2) : W :=
    if h : b.val < σ.Arity (line j).op then (line j).wires ⟨b.val, h⟩ else .gate j
  let source (p : {g // (gate g).isSome} × ZMod 2) : W :=
    p.1.val.elim (fun i => .input i) (fun j => pin j p.2)
  have hread (val : W → Bool) (j : Fin c.size) :
      bin j (val (pin j 0)) (val (pin j 1)) = I (line j).op fun i => val ((line j).wires i) := by
    unfold bin
    congr 1
    funext i
    have hi := i.isLt
    have h₂ : σ.Arity (line j).op ≤ 2 := Program.fanInAtMost_iff.mp hfan j
    by_cases hzero : i.val = 0
    · have hp : (0 : ZMod 2).val < σ.Arity (line j).op := by simpa [hzero] using hi
      simp only [hzero, ite_true, pin, dite_eq_left hp]
      exact congrArg (val ∘ (line j).wires) (Fin.ext (by simpa using hzero.symm))
    · have hone : i.val = 1 := by omega
      have hbit : (1 : ZMod 2).val = 1 := rfl
      have hp : (1 : ZMod 2).val < σ.Arity (line j).op := by simpa [hbit, hone] using hi
      simp only [hzero, ite_false, pin, dite_eq_left hp]
      exact congrArg (val ∘ (line j).wires) (Fin.ext (hbit.trans hone.symm))
  have hgate (val : W → Bool) :
      (∀ g f (hf : gate g = some f), val g =
        f (val (source (⟨g, by simp [hf]⟩, 0))) (val (source (⟨g, by simp [hf]⟩, 1)))) ↔
      (∀ j, val (.gate j) = I (line j).op fun i => val ((line j).wires i)) := by
    constructor
    · intro h j
      exact (h (.gate j) (bin j) rfl).trans (hread val j)
    · intro h g f hf
      cases g with
      | input => cases hf
      | gate j =>
        have he : bin j = f := Option.some.inj hf
        subst f
        exact (h j).trans (hread val j).symm
  obtain ⟨β, hβ, old, gate', supply', hsize, hnorm⟩ :=
    exists_boundedFanOut_gateEquations gate source
  let : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card β ≤ Fintype.card Word := by
    rw [← Nat.card_eq_fintype_card (α := β)]
    simpa [W, Word, Nat.card_eq_fintype_card] using hsize.trans (by simpa [W] using hroom)
  let emb : β ↪ Word := (Fintype.equivFin β).toEmbedding.trans
    ((Fin.castLEEmb hcard).trans (Fintype.equivFin Word).symm.toEmbedding)
  let wordGate := Function.extend emb gate' (fun _ => none)
  have hword (b : β) : wordGate (emb b) = gate' b := emb.injective.extend_apply ..
  have hactive (g : {g // (wordGate g).isSome}) : ∃ b, emb b = g.val := by
    by_contra hn
    have he : wordGate g = none := Function.extend_apply' _ _ _ hn
    have hg := g.property
    simp [he] at hg
  let back (g : {g // (wordGate g).isSome}) : {b // (gate' b).isSome} :=
    ⟨(hactive g).choose, by simpa only [← hword, (hactive g).choose_spec] using g.property⟩
  have hback (g : {g // (wordGate g).isSome}) : emb (back g).val = g := (hactive g).choose_spec
  let backEmb : {g // (wordGate g).isSome} ↪ {b // (gate' b).isSome} :=
    ⟨back, fun g h he => Subtype.ext
      ((hback g).symm.trans ((congrArg (emb ∘ Subtype.val) he).trans (hback h)))⟩
  let wordSupply := ((backEmb.prodMap (Function.Embedding.refl _)).trans supply').trans
    (emb.prodMap (Function.Embedding.refl _))
  have hsupply (b : β) (hb : (gate' b).isSome) (p : ZMod 2) :
      (wordSupply (⟨emb b, by simpa only [hword] using hb⟩, p)).1 =
        emb (supply' (⟨b, hb⟩, p)).1 := by
    have hb' : back ⟨emb b, by simpa only [hword] using hb⟩ = ⟨b, hb⟩ :=
      Subtype.ext (emb.injective (hback _))
    change emb (supply' (back _, p)).1 = _
    rw [hb']
  let input : Fin n ↪ W := ⟨Wire.input, fun _ _ h => Wire.input.inj h⟩
  refine ⟨(input.trans old).trans emb, emb (old (c.outputs 0)), wordGate, wordSupply, fun x => ?_⟩
  constructor
  · rintro ⟨val, hin, hout, heqs⟩
    let v := val ∘ emb ∘ old
    have h := (hnorm v).mp ⟨val ∘ emb, fun _ => rfl, fun b f hf => by
      have he := heqs (emb b) f ((hword b).trans hf)
      rw [hsupply, hsupply] at he
      exact he⟩
    have hv := Program.eq_trace_of_forall_gate (I := I) hin ((hgate v).mp h)
    change v (c.outputs 0) = true at hout
    rw [hv] at hout
    exact hout
  · intro hx
    let v := c.program.trace I x
    have h := (hgate v).mpr (c.program.trace_gate I x)
    obtain ⟨val', hold, heqs⟩ := (hnorm v).mpr h
    let val := Function.extend emb val' (fun _ => false)
    have hval (b : β) : val (emb b) = val' b := emb.injective.extend_apply ..
    refine ⟨val, fun i => (hval _).trans (hold (.input i)), (hval _).trans ((hold _).trans hx), ?_⟩
    intro g f hf
    obtain ⟨b, rfl⟩ := hactive ⟨g, by simp [hf]⟩
    have hb : gate' b = some f := (hword b).symm.trans hf
    rw [hsupply, hsupply, hval, hval, hval]
    exact heqs b f hb

/-- A zero-gate projection accepts only the true input, even with unused word labels. -/
private example {σ : Signature} (I : Interpretation σ Bool) :
    ∃ (input output : Fin 3 → ZMod 2)
      (gate : (Fin 3 → ZMod 2) → Option (Bool → Bool → Bool))
      (supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin 3 → ZMod 2) × ZMod 2)),
      let admits (b : Bool) := ∃ val : (Fin 3 → ZMod 2) → Bool,
        val input = b ∧ val output = true ∧ ∀ g f (hf : gate g = some f), val g =
          f (val (supply (⟨g, by simp [hf]⟩, 0)).1) (val (supply (⟨g, by simp [hf]⟩, 1)).1)
      admits true ∧ ¬ admits false := by
  let c := Circuit.wiring σ (id : Fin 1 → Fin 1)
  obtain ⟨input, output, gate, supply, h⟩ :=
    c.exists_wordGatePorts (w := 3) I (by simp [c]) (by simp [c])
  obtain ⟨val, hin, hok⟩ := (h (fun _ => true)).mpr rfl
  refine ⟨input 0, output, gate, supply, ⟨val, hin 0, hok⟩, ?_⟩
  rintro ⟨v, hv, hvout⟩
  exact Bool.false_ne_true ((h (fun _ => false)).mp
    ⟨v, fun i => by simpa only [Fin.eq_zero i] using hv, hvout⟩)

end Cslib.Circuits
