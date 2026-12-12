/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time efficiency for global-offset gate gadgets

Library infrastructure (original shared efficiency layer; no cited result).

Given polynomial-time certificates (`WordGadget.IsPolyTime`) for the four per-gate operations of a
`WordGadget` from `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Scheme`, this module proves
that the compiled garbling scheme `G.scheme` satisfies `Scheme.IsEfficient` over any circuit type
`Fn` admitting a polynomial-time projection to `ValidCircuit`
(`WordGadget.IsPolyTime.scheme_isEfficient`).

It also provides the shared `enc_structure` encodings for the per-gate input records
(`encZeroGateIn`, `encGarbleGateIn`, `encEvalGateIn`), the shared word-helper certificate
`hashWord_polyTime`, and the generic bounded-growth certificates `topoFold_polyTime` and
`taggedBody_polyTime`.

## Main definitions

* `Cslib.Crypto.Garbling.GateGadget.encZeroGateIn`, `encGarbleGateIn`, `encEvalGateIn`:
  right-nested framed encodings of the per-gate input records.
* `Cslib.Crypto.Garbling.GateGadget.WordGadget.IsPolyTime`: polynomial-time certificates for a
  `WordGadget`'s four operations.

## Main results

* `Cslib.Crypto.Garbling.GateGadget.hashWord_polyTime`: `hashWord` is polynomial-time.
* `Cslib.Crypto.Garbling.GateGadget.topoFold_polyTime`: bounded-width `topoFold` is
  polynomial-time.
* `Cslib.Crypto.Garbling.GateGadget.taggedBody_polyTime`: `taggedBody` is polynomial-time.
* `Cslib.Crypto.Garbling.GateGadget.WordGadget.IsPolyTime.scheme_isEfficient`: the compiled
  `WordGadget.scheme` is efficient.
-/

public section

namespace Cslib.Crypto.Garbling.GateGadget

open Turing.MultiTapeTM

/-! ### Gate-input encodings -/

/-- Encoding of `ZeroGateIn`: unary `secParam`, unary `gate`, `offset`, `left`, `right`, and
`gateCoin` in field order, with every field except the last framed. -/
enc_structure encZeroGateIn : ZeroGateIn where
  secParam : encUnary, gate : encUnary, offset : encBits,
  left : encBits, right : encBits, gateCoin : encBits

/-- Encoding of `GarbleGateIn`: unary `secParam`, unary `gate`, `offset`, `left`, `right`, `out`,
`table`, and unary `slot` in field order, with every field except the last framed. -/
enc_structure encGarbleGateIn : GarbleGateIn where
  secParam : encUnary, gate : encUnary, offset : encBits,
  left : encBits, right : encBits, out : encBits, table : encBits, slot : encUnary

/-- Encoding of `EvalGateIn`: unary `secParam`, unary `gate`, `left`, `right`, and the list of
ciphertext slices `cts` in field order, with every field except the last framed. -/
enc_structure encEvalGateIn : EvalGateIn where
  secParam : encUnary, gate : encUnary, left : encBits, right : encBits, cts : (encList encBits)

/-! ### Shared word-helper certificates -/

/-- Entry `g` of `f.gateList` holds gate `g`'s argument wires and four-bit truth table. -/
theorem gateList_getD (f : ConventionalCircuit) (g : Fin f.q) :
    f.gateList.getD g (0, 0, []) = (f.A g, f.B g, truthTable (f.G g)) := by
  simp [ConventionalCircuit.gateList, truthTable, List.getD_eq_getElem?_getD]

/-- `hashWord` is computed in polynomial time whenever `hash` is. -/
theorem hashWord_polyTime {hash : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ} {x t : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun a => hashWord hash (k a) (x a) (t a)) encIn encBits := by
  realize_ppt [hashWord]

@[local fun_prop]
private theorem offsetWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {coins : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => offsetWord (k x) (coins x)) encIn encBits := by
  realize_ppt [offsetWord, BitString.listRow]

@[local fun_prop]
private theorem inputWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k i : γ → ℕ} {coins : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => inputWord (k x) (coins x) (i x)) encIn encBits := by
  realize_ppt [inputWord, BitString.listRow]

/-- Encoding information `encInfoWord` is computed in polynomial time from the security parameter
in unary, the input count `f.n` in unary, and the coins. -/
private theorem encInfoWord_polyTime_of {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {f : γ → ConventionalCircuit} {coins : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hn : ComputableInPolyTime (fun x => (f x).n) encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => encInfoWord (k x) (f x) (coins x)) encIn encBits := by
  have heq : (fun x => encInfoWord (k x) (f x) (coins x)) = fun x =>
      ((List.range (2 * (f x).n)).map fun j =>
        List.zipWith xor (inputWord (k x) (coins x) (j / 2))
          (maskWord (k x) (offsetWord (k x) (coins x)) (j.testBit 0))).flatten :=
    funext fun x => by rw [encInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  realize_ppt [maskWord]

attribute [local fun_prop] PointPermute.wireWidth_polyTime

/-! ### `topoFold` and `taggedBody` certificates -/

private def topoFoldStep {α : Type} (bound n : ℕ) (wireA wireB : α → ℕ)
    (stepData : ℕ → α → List Bool → List Bool → List Bool)
    (ws : List (List Bool)) (gate : α) : List (List Bool) :=
  ws ++ [(stepData (ws.length - n) gate
    (ws.getD (min (ws.length + 1) (wireA gate) - 1) [])
    (ws.getD (min (ws.length + 1) (wireB gate) - 1) [])).take bound]

private theorem topoFold_eq_foldl {α : Type} {bound : ℕ} (t : Topo) (gates : List α)
    (wireA wireB : α → ℕ) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool)
    (stepData : ℕ → α → List Bool → List Bool → List Bool)
    (hinit_len : ∀ i < t.n, (init i).length ≤ bound)
    (hstep_len : ∀ g a b, a.length ≤ bound → b.length ≤ bound → (step g a b).length ≤ bound)
    (hgates : ∀ g : Fin t.q, ∃ d, gates[g.val]? = some d ∧ wireA d = t.A g ∧ wireB d = t.B g ∧
      ∀ a b, stepData g.val d a b = step g a b)
    {s : ℕ} (hs : s ≤ t.q) :
    topoFold t init step s =
      (gates.take s).foldl (topoFoldStep bound t.n wireA wireB stepData)
        ((List.range t.n).map init) := by
  induction s with
  | zero => simp [topoFold, List.map_range_eq_ofFn]
  | succ s ih =>
    have hsq : s < t.q := hs
    obtain ⟨d, hd, hA, hB, hsd⟩ := hgates ⟨s, hsq⟩
    rw [List.take_add_one, List.foldl_append, ← ih hsq.le, topoFold, dite_eq_left hsq, hd]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, topoFoldStep,
      List.getD_min_length_succ_sub_one, hA, hB]
    rw [length_topoFold t init step hsq.le, Nat.add_sub_cancel_left, hsd]
    have hmem := length_le_of_mem_topoFold t init step hinit_len hstep_len s
    rw [List.take_of_length_le (hstep_len ⟨s, hsq⟩ _ _ (length_getD_le hmem _)
      (length_getD_le hmem _))]

/-- A `topoFold` over a polynomial-time list of gate records is computed in polynomial time when
its initial and per-gate label functions run in polynomial time and keep every label within a
polynomial-time unary length bound `bound`. -/
theorem topoFold_polyTime {γ α : Type} {encIn : γ ↪ List Bool} {encG : α ↪ List Bool}
    {bound : γ → ℕ} {t : γ → Topo} {gates : γ → List α} {wireA wireB : α → ℕ}
    {init : γ → ℕ → List Bool}
    {step : ∀ x, Fin (t x).q → List Bool → List Bool → List Bool}
    {stepData : γ → ℕ → α → List Bool → List Bool → List Bool}
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hn : ComputableInPolyTime (fun x => (t x).n) encIn encUnary)
    (hgates_pt : ComputableInPolyTime gates encIn (encList encG))
    (hwireA : ComputableInPolyTime wireA encG encNat)
    (hwireB : ComputableInPolyTime wireB encG encNat)
    (hinit_pt : ComputableInPolyTime (fun p : γ × ℕ => init p.1 p.2)
      (encProd encIn encUnary) encBits)
    (hstep_pt : ComputableInPolyTime (fun (x, g, d, a, b) => stepData x g d a b)
      (encProd encIn (encProd encUnary (encProd encG (encProd encBits encBits)))) encBits)
    (hlen : ∀ x, (gates x).length = (t x).q)
    (hinit_len : ∀ x, ∀ i < (t x).n, (init x i).length ≤ bound x)
    (hstep_len : ∀ x g a b, a.length ≤ bound x → b.length ≤ bound x →
      (step x g a b).length ≤ bound x)
    (hgates_eq : ∀ x (g : Fin (t x).q), ∃ d, (gates x)[g.val]? = some d ∧
      wireA d = (t x).A g ∧ wireB d = (t x).B g ∧
      ∀ a b, stepData x g.val d a b = step x g a b) :
    ComputableInPolyTime (fun x => topoFold (t x) (init x) (step x) (t x).q)
      encIn (encList encBits) := by
  have hfoldStep : ComputableInPolyTime
      (fun p : (γ × List (List Bool)) × α =>
        topoFoldStep (bound p.1.1) (t p.1.1).n wireA wireB (stepData p.1.1) p.1.2 p.2)
      (encProd (encProd encIn (encList encBits)) encG) (encList encBits) := by
    have _ : ComputableInPolyTime
        (fun p : (γ × List (List Bool)) × α =>
          stepData p.1.1 (p.1.2.length - (t p.1.1).n) p.2
            (p.1.2.getD (min (p.1.2.length + 1) (wireA p.2) - 1) [])
            (p.1.2.getD (min (p.1.2.length + 1) (wireB p.2) - 1) []))
        (encProd (encProd encIn (encList encBits)) encG) encBits :=
      hstep_pt.comp (g := fun p : (γ × List (List Bool)) × α =>
        (p.1.1, p.1.2.length - (t p.1.1).n, p.2,
          p.1.2.getD (min (p.1.2.length + 1) (wireA p.2) - 1) [],
          p.1.2.getD (min (p.1.2.length + 1) (wireB p.2) - 1) [])) (by realize_ppt)
    realize_ppt [topoFoldStep]
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encIn) (encL := encList encG) (encB := encList encBits) (encA := encG)
    (encIn := encIn)
    (step := fun x ws gate => topoFoldStep (bound x) (t x).n wireA wireB (stepData x) ws gate)
    (par := id) (list := gates)
    (init := fun x => (List.range (t x).n).map (init x))
    .id' hgates_pt (by realize_ppt) hfoldStep
    (growth := fun x => 2 * bound x + 1)
    (show ComputableInPolyTime _ encIn encUnary by realize_ppt).polyBounded
    (fun _ _ _ _ => by
      dsimp only [id]
      enc_len [topoFoldStep, encList_append, List.length_take])
  exact hfold.of_enc_eq fun x => by
    dsimp only [id]
    rw [topoFold_eq_foldl (t x) (gates x) wireA wireB (init x) (step x) (stepData x)
      (hinit_len x) (hstep_len x) (hgates_eq x) le_rfl,
      List.take_of_length_le (hlen x).le]

/-- `taggedBody` is computed in polynomial time from unary `n`, `q` and `cap`, binary argument
wire numbers `A` and `B`, a polynomial-time free-gate flag `isFree`, and a polynomial-time
per-slot ciphertext function `ct` on the gate, capped argument wires and slot index in unary. -/
theorem taggedBody_polyTime {γ : Type} {encIn : γ ↪ List Bool} (numCt : ℕ) (freeTag : Bool)
    {n q cap : γ → ℕ} {A B : γ → ℕ → ℕ} {isFree : γ → ℕ → Bool}
    {ct : γ → ℕ → ℕ → ℕ → ℕ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hA : ComputableInPolyTime (fun p : γ × ℕ => A p.1 p.2) (encProd encIn encUnary) encNat)
    (hB : ComputableInPolyTime (fun p : γ × ℕ => B p.1 p.2) (encProd encIn encUnary) encNat)
    (hfree : ComputableInPolyTime (fun p : γ × ℕ => isFree p.1 p.2)
      (encProd encIn encUnary) encBool)
    (hct : ComputableInPolyTime (fun (x, g, a, b, i) => ct x g a b i)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encBits) :
    ComputableInPolyTime (fun x => taggedBody numCt freeTag (n x) (q x) (cap x) (A x) (B x)
      (isFree x) (ct x)) encIn encBits := by
  have _ := PointPermute.cappedGateSlot_polyTime hcap hA hB hct
  realize_ppt [taggedBody]

/-! ### `WordGadget` efficiency -/

namespace WordGadget

/-- Polynomial-time certificates for the four word-level operations of a `WordGadget`. -/
structure IsPolyTime (G : WordGadget) : Prop where
  /-- The free-gate truth-table predicate runs in polynomial time. -/
  isFreeTable : ComputableInPolyTime G.isFreeTable encBits encBool
  /-- Non-free zero-label computation runs in polynomial time. -/
  zeroOut : ComputableInPolyTime G.zeroOut encZeroGateIn encBits
  /-- Per-slot non-free ciphertext computation runs in polynomial time. -/
  garbleCt : ComputableInPolyTime G.garbleCt encGarbleGateIn encBits
  /-- Non-free gate evaluation runs in polynomial time. -/
  evalOut : ComputableInPolyTime G.evalOut encEvalGateIn encBits

private def evalGateCut (G : WordGadget) (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) : List (List Bool) × ℕ :=
  let block := body.drop state.2
  let a := state.1.getD
    (BitString.boundedBinaryValue state.1.length (block.take w).reverse - 1) []
  let b := state.1.getD
    (BitString.boundedBinaryValue state.1.length ((block.drop w).take w).reverse - 1) []
  if block.getD (2 * w) false == G.freeTag then
    (state.1 ++ [(List.zipWith xor a b).take (k + 2)], state.2 + (2 * w + 1))
  else
    let cts := (List.range G.numCt).map fun i =>
      (block.drop (2 * w + 1 + i * (k + 2))).take (k + 2)
    (state.1 ++ [G.evalOut ⟨k, g, a, b, cts⟩], state.2 + (2 * w + 1 + G.numCt * (k + 2)))

private theorem evalGate_eq_evalGateCut (G : WordGadget) (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) (hstate : ∀ l ∈ state.1, l.length ≤ k + 2) :
    G.evalGate k w body state g = G.evalGateCut k w body state g ∧
      ∀ l ∈ (G.evalGate k w body state g).1, l.length ≤ k + 2 := by
  obtain ⟨labels, pos⟩ := state
  have happ {u : List Bool} (hu : u.length ≤ k + 2) :
      ∀ l ∈ labels ++ [u], l.length ≤ k + 2 := fun l hl =>
    (List.mem_append.mp hl).elim (hstate l) fun hl => List.mem_singleton.mp hl ▸ hu
  simp only [evalGate, evalGateCut]
  split
  · have hzip (a b : List Bool) (ha : a.length ≤ k + 2) :
        (List.zipWith xor a b).length ≤ k + 2 :=
      (List.length_zipWith ..).trans_le ((min_le_left _ _).trans ha)
    exact ⟨by rw [List.take_of_length_le (hzip _ _ (length_getD_le hstate _))],
      happ (hzip _ _ (length_getD_le hstate _))⟩
  · exact ⟨rfl, happ (G.length_evalOut_le _)⟩

private theorem foldl_evalGate_eq (G : WordGadget) (k w : ℕ) (body : List Bool) (gates : List ℕ) :
    ∀ state : List (List Bool) × ℕ, (∀ l ∈ state.1, l.length ≤ k + 2) →
      gates.foldl (G.evalGate k w body) state =
        gates.foldl (G.evalGateCut k w body) state := by
  induction gates with
  | nil => exact fun _ _ => rfl
  | cons g gates ih =>
    intro state hstate
    obtain ⟨heq, hnext⟩ := G.evalGate_eq_evalGateCut k w body state g hstate
    rw [List.foldl_cons, List.foldl_cons, ← heq]
    exact ih _ hnext

private theorem length_evalGateCut_le (G : WordGadget) (k w : ℕ) (body : List Bool)
    (state : List (List Bool) × ℕ) (g : ℕ) :
    (encProd (encList encBits) encUnary (G.evalGateCut k w body state g)).length ≤
      (encProd (encList encBits) encUnary state).length +
        (4 * (k + 2) + G.numCt * (k + 2) + 2 * w + 4) := by
  obtain ⟨labels, pos⟩ := state
  unfold evalGateCut
  extract_lets block a b
  split
  · enc_len [encList_append, List.length_take]
  · dsimp only
    set u := G.evalOut _ with hu
    have : u.length ≤ k + 2 := hu ▸ G.length_evalOut_le _
    enc_len [encList_append]

private structure EvalPar where
  secParam : ℕ
  width : ℕ
  body : List Bool

private enc_structure encEvalPar : EvalPar where
  secParam : encUnary, width : encUnary, body : encBits

namespace IsPolyTime

variable {G : WordGadget} (hG : G.IsPolyTime)

include hG in
private theorem evalGateCut_polyTime :
    ComputableInPolyTime (fun p : (EvalPar × (List (List Bool) × ℕ)) × ℕ =>
        G.evalGateCut p.1.1.secParam p.1.1.width p.1.1.body p.1.2 p.2)
      (encProd (encProd encEvalPar (encProd (encList encBits) encUnary)) encUnary)
      (encProd (encList encBits) encUnary) := by
  dsimp only [evalGateCut]
  refine ComputableInPolyTime.ite' (encC := encBool) (by realize_ppt) ?_ ?_
  · exact ComputableInPolyTime.prod (by realize_ppt) (by realize_ppt)
  · refine ComputableInPolyTime.prod ?_ (by realize_ppt)
    have hcts : ComputableInPolyTime (fun p : (EvalPar × (List (List Bool) × ℕ)) × ℕ =>
        (List.range G.numCt).map fun i =>
          ((p.1.1.body.drop p.1.2.2).drop
            (2 * p.1.1.width + 1 + i * (p.1.1.secParam + 2))).take (p.1.1.secParam + 2))
        (encProd (encProd encEvalPar (encProd (encList encBits) encUnary)) encUnary)
        (encList encBits) :=
      ComputableInPolyTime.mapConst (List.range G.numCt) fun _ _ => by realize_ppt
    have hsnoc : ComputableInPolyTime (fun q : List (List Bool) × List Bool => q.1 ++ [q.2])
        (encProd (encList encBits) encBits) (encList encBits) := by realize_ppt
    exact hsnoc.comp ((ComputableInPolyTime.fst _ _).snd'.fst'.prod
      (hG.evalOut.comp (encEvalGateIn_mk_polyTime (by realize_ppt) (.snd _ _)
        (by realize_ppt) (by realize_ppt) hcts)))

include hG in
/-- The compiled evaluator `G.evalWord` runs in polynomial time. -/
private theorem evalWord_polyTime :
    ComputableInPolyTime (fun (F, X) => G.evalWord F X) (encProd encBits encBits) encBits := by
  let dec (p : List Bool × List Bool) := PointPermute.fnDecoder.decode p.1
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encEvalPar) (encL := encList encUnary)
    (encB := encProd (encList encBits) encUnary) (encA := encUnary)
    (encIn := encProd encBits encBits)
    (step := fun par state g => G.evalGateCut par.secParam par.width par.body state g)
    (par := fun p =>
      ⟨(dec p).1.1, PointPermute.wireWidth (dec p).1.2.1 (dec p).1.2.2.2, (dec p).2⟩)
    (list := fun p => List.range (dec p).1.2.2.2)
    (init := fun p => (BitString.listRows (dec p).1.2.1 ((dec p).1.1 + 2) p.2, 0))
    (by realize_ppt [dec]) (by realize_ppt [dec])
    (by realize_ppt [dec, BitString.listRows, BitString.listRow])
    hG.evalGateCut_polyTime
    (growth := fun p => 4 * ((dec p).1.1 + 2) + G.numCt * ((dec p).1.1 + 2) +
      2 * PointPermute.wireWidth (dec p).1.2.1 (dec p).1.2.2.2 + 4)
    (show ComputableInPolyTime _ (encProd encBits encBits) encUnary by
      realize_ppt [dec]).polyBounded
    (fun _ _ _ _ => G.length_evalGateCut_le _ _ _ _ _)
  have heq : (fun (F, X) => G.evalWord F X) = fun p =>
      (((List.range (dec p).1.2.2.2).foldl (G.evalGateCut (dec p).1.1
        (PointPermute.wireWidth (dec p).1.2.1 (dec p).1.2.2.2) (dec p).2)
        (BitString.listRows (dec p).1.2.1 ((dec p).1.1 + 2) p.2, 0)).1.drop
        ((dec p).1.2.1 + (dec p).1.2.2.2 - (dec p).1.2.2.1)).flatten := funext fun p => by
    dsimp only [evalWord, dec]
    refine congrArg (fun s : List (List Bool) × ℕ => (s.1.drop _).flatten)
      (G.foldl_evalGate_eq _ _ _ _ _ fun l hl => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    simp
  rw [heq]
  realize_ppt [dec]

include hG in
private theorem zeroWords_polyTime :
    ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool =>
        G.zeroWords p.1 p.2.1.val p.2.2 p.2.1.val.q)
      (encProd encUnary (encProd encValidCircuit encBits)) (encList encBits) := by
  have _ := hG.isFreeTable
  have _ := hG.zeroOut
  simp only [zeroWords, ConventionalCircuit.topo]
  refine topoFold_polyTime
    (γ := ℕ × ValidCircuit × List Bool)
    (encIn := encProd encUnary (encProd encValidCircuit encBits))
    (encG := encProd encNat (encProd encNat encBits))
    (bound := fun p => p.1 + 2)
    (gates := fun p => p.2.1.val.gateList)
    (wireA := fun d => d.1) (wireB := fun d => d.2.1)
    (init := fun p i => inputWord p.1 p.2.2 i)
    (stepData := fun p g d a b =>
      if G.isFreeTable d.2.2 then List.zipWith xor a b
      else G.zeroOut ⟨p.1, g, offsetWord p.1 p.2.2, a, b,
        if G.hasGateCoin then inputWord p.1 p.2.2 (p.2.1.val.n + g) else []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by cases G.hasGateCoin <;> realize_ppt)
    (fun p => ConventionalCircuit.length_gateList p.2.1.val)
    (fun p i _ => by simp)
    (fun p g a b ha hb => by
      split
      · exact (List.length_zipWith ..).trans_le ((min_le_left _ _).trans ha)
      · exact G.length_zeroOut_le _ ha hb (by split <;> simp))
    (fun p g => ⟨(p.2.1.val.A g, p.2.1.val.B g, truthTable (p.2.1.val.G g)),
      by simp [ConventionalCircuit.gateList, truthTable], rfl, rfl, fun _ _ => rfl⟩)

private theorem fnWord_eq_taggedBody (G : WordGadget) (k : ℕ) (f : ConventionalCircuit)
    (coins : List Bool) :
    G.fnWord k f coins = PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
      taggedBody G.numCt G.freeTag f.n f.gateList.length
        ((G.zeroWords k f coins f.q).length + 1)
        (fun g => (f.gateList.getD g (0, 0, [])).1)
        (fun g => (f.gateList.getD g (0, 0, [])).2.1)
        (fun g => G.isFreeTable (f.gateList.getD g (0, 0, [])).2.2)
        (fun g a b i => G.garbleCt ⟨k, g, offsetWord k coins,
          (G.zeroWords k f coins f.q).getD a [], (G.zeroWords k f coins f.q).getD b [],
          (G.zeroWords k f coins f.q).getD (f.n + g) [],
          (f.gateList.getD g (0, 0, [])).2.2, i⟩)) := by
  rw [ConventionalCircuit.length_gateList, taggedBody_eq_ofFn f.A f.B
    (fun g => G.isFreeTable (truthTable (f.G g)))
    (fun g i => G.garbleCt ⟨k, g, offsetWord k coins,
      (G.zeroWords k f coins f.q).getD (f.A g - 1) [],
      (G.zeroWords k f coins f.q).getD (f.B g - 1) [],
      (G.zeroWords k f coins f.q).getD (f.n + g) [], truthTable (f.G g), i⟩)
    (fun g => by rw [gateList_getD]) (fun g => by rw [gateList_getD])
    (fun g => by rw [gateList_getD])
    (fun g i => by simp only [gateList_getD, List.getD_min_length_succ_sub_one])]
  rfl

include hG in
private theorem fnWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool => G.fnWord p.1 p.2.1.val p.2.2)
      (encProd encUnary (encProd encValidCircuit encBits)) encBits := by
  have _ := hG.zeroWords_polyTime
  have _ := hG.isFreeTable
  have _ := hG.garbleCt
  simp only [fnWord_eq_taggedBody]
  exact ((by realize_ppt : ComputableInPolyTime _ _ PointPermute.encHeader).prod
    (taggedBody_polyTime G.numCt G.freeTag (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))).encoding_comp

include hG in
private theorem decInfoWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool =>
        G.decInfoWord p.1 p.2.1.val p.2.2)
      (encProd encUnary (encProd encValidCircuit encBits)) encBits := by
  have _ := hG.zeroWords_polyTime
  exact (by realize_ppt [colourWord] : ComputableInPolyTime
    (fun p : ℕ × ValidCircuit × List Bool =>
      (List.range p.2.1.val.m).map fun o => colourWord p.1
        ((G.zeroWords p.1 p.2.1.val p.2.2 p.2.1.val.q).getD
          (p.2.1.val.n + p.2.1.val.q - p.2.1.val.m + o) []))
    (encProd encUnary (encProd encValidCircuit encBits)) encBits).of_enc_eq
    fun _ => by simp only [decInfoWord, List.map_range_eq_ofFn]

include hG in
/-- The compiled garbling scheme `G.scheme` is efficient over any circuit type `Fn` with a
polynomial-time projection `toValid : Fn → ValidCircuit`. -/
theorem scheme_isEfficient {Fn : Type} {encFn : Fn ↪ List Bool} {toValid : Fn → ValidCircuit}
    (hval : ComputableInPolyTime toValid encFn encValidCircuit) :
    (G.scheme fun f => (toValid f).val).IsEfficient encFn where
  inLen := validCircuit_n_polyTime hval
  outLen := validCircuit_m_polyTime hval
  coins := by
    have hcoins : ComputableInPolyTime (fun p : ℕ × ValidCircuit =>
        (p.1 + 1) + (if G.hasGateCoin then p.2.val.n + p.2.val.q else p.2.val.n) * (p.1 + 2))
        (encProd encUnary encValidCircuit) encUnary := by
      cases G.hasGateCoin <;> realize_ppt
    exact hcoins.comp ((ComputableInPolyTime.fst _ _).prod (hval.comp (.snd _ _)))
  gb := by
    have hgb : ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool =>
        (⟨G.fnWord p.1 p.2.1.val p.2.2, encInfoWord p.1 p.2.1.val p.2.2,
          G.decInfoWord p.1 p.2.1.val p.2.2⟩ : Scheme.Garbled))
        (encProd encUnary (encProd encValidCircuit encBits)) Scheme.encGarbled :=
      Scheme.encGarbled_mk_polyTime hG.fnWord_polyTime
        (encInfoWord_polyTime_of (.fst _ _)
          (validCircuit_n_polyTime (ComputableInPolyTime.snd _ _).fst')
          (ComputableInPolyTime.snd _ _).snd')
        hG.decInfoWord_polyTime
    exact (hgb.comp ((ComputableInPolyTime.fst _ _).prod
      ((hval.comp (ComputableInPolyTime.snd _ _).fst').prod
        (ComputableInPolyTime.snd _ _).snd'))).of_enc_eq fun ⟨_, _, _⟩ => rfl
  encode := projectiveEncode_polyTime
  evalGarbled := hG.evalWord_polyTime
  decode := PointPermute.decodeWord_polyTime
  ev := evalCirc_polyTime.comp ((hval.comp (.fst _ _)).prod (.snd _ _))

end IsPolyTime

end WordGadget

end Cslib.Crypto.Garbling.GateGadget
