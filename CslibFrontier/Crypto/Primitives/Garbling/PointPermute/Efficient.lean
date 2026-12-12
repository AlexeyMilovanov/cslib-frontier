/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Point-and-permute garbling is efficient

`PointPermute.scheme family` of `CslibFrontier.Crypto.Primitives.Garbling.PointPermute` is an
efficient garbling scheme (`Scheme.IsEfficient`) whenever the word family `family` is computed in
polynomial time, as `PseudorandomFunction.polyTime` provides: `PointPermute.scheme_isEfficient`.
Circuits are encoded by `encValidCircuit` (`n`, `m` in unary, wire numbers in binary). Privacy of
the scheme, with a polynomial-time simulator and a certified reduction, is
`PseudorandomFunction.prvSim_pointPermute` in
`CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy`.

The garbler writes each gate's block from the gate list of the encoded circuit; wire numbers read
from that list are capped at the length of the coins, which changes nothing since a wire beyond
the coins reads the all-zero key and permutation bit either way. The evaluator is a fold over the
gates whose state grows by one label per gate. The semantics `ev` is that of valid circuits, whose
certificate `evalCirc_polyTime` is in `CslibFrontier.Crypto.Primitives.Garbling.Efficient`. The
certificates for the keyed function on words, tweaks, keys, permutation bits and labels are stated
compositionally for reuse, and so is that for the decoding information (`decInfoWord_polyTime`).
`En` is the projective encoding `projectiveEncode` of
`CslibFrontier.Crypto.Primitives.Garbling.Projective`, certified there
(`projectiveEncode_polyTime`). The certificate for `De` (`decodeWord_polyTime`) is public too:
half-gates garbling has the same `En` and `De`.

The body of a garbled function is written from gate data by `bodyWith`, which takes the rows as a
parameter and is certified once (`bodyWith_polyTime`); the garbler, the simulator and the hybrid
views of the `prv.sim` reduction supply only their rows.

## Main definitions

* `Cslib.Crypto.Garbling.PointPermute.bodyWith`: the body of a garbled function from gate data.

## Main results

* `Cslib.Crypto.Garbling.PointPermute.scheme_isEfficient`: point-and-permute garbling is
  efficient.
-/

public section

namespace Cslib.Crypto.Garbling.PointPermute

open Turing.MultiTapeTM

variable {family : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
/-- The keyed function on words is computed in polynomial time. -/
theorem labelWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k : γ → ℕ}
    {key t : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hkey : ComputableInPolyTime key encIn encBits) (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun a => labelWord family (k a) (key a) (t a)) encIn encBits := by
  realize_ppt [labelWord]

/-- Tweaks are computed in polynomial time. -/
theorem tweak_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k g i a : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => tweak (k x) (g x) (i x) (a x)) encIn encBits := by
  realize_ppt [tweak]

/-- The width of wire numbers is computed in polynomial time. -/
theorem wireWidth_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n q : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun a => wireWidth (n a) (q a)) encIn encUnary := by
  realize_ppt [wireWidth]

/-- Permutation bits are read in polynomial time. -/
theorem permOf_polyTime {γ : Type} {encIn : γ ↪ List Bool} {coins : γ → List Bool} {v : γ → ℕ}
    (hcoins : ComputableInPolyTime coins encIn encBits)
      (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a => permOf (coins a) (v a)) encIn encBool := by
  realize_ppt [permOf]

/-- Keys are read in polynomial time. -/
theorem keyOf_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k wires v : γ → ℕ}
    {coins : γ → List Bool} {c : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hwires : ComputableInPolyTime wires encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) (hv : ComputableInPolyTime v encIn encUnary)
    (hc : ComputableInPolyTime c encIn encBool) :
    ComputableInPolyTime (fun a => keyOf (k a) (wires a) (coins a) (v a) (c a)) encIn encBits := by
  realize_ppt [keyOf]

/-- Labels are read in polynomial time. -/
theorem labelOf_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k wires v : γ → ℕ}
    {coins : γ → List Bool} {c : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hwires : ComputableInPolyTime wires encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits) (hv : ComputableInPolyTime v encIn encUnary)
    (hc : ComputableInPolyTime c encIn encBool) :
    ComputableInPolyTime (fun a => labelOf (k a) (wires a) (coins a) (v a) (c a)) encIn
      encBits := by
  realize_ppt [labelOf, keyOf]

attribute [local fun_prop] labelWord_polyTime tweak_polyTime wireWidth_polyTime permOf_polyTime
  keyOf_polyTime labelOf_polyTime

/-- `De` runs in polynomial time. -/
theorem decodeWord_polyTime :
    ComputableInPolyTime (fun (d, Y) => decodeWord d Y) (encProd encBits encBits)
      (encSilentOption encBits) := by
  realize_ppt [decodeWord]

/-- Fixed gate-evaluation parameters `(secParam, width, body)` carried across the `evalGate` fold.
-/
private structure EvalGatePar where
  /-- Security parameter `k` (unary). -/
  secParam : ℕ
  /-- Wire-number bit width `wireWidth n q` (unary). -/
  width : ℕ
  /-- Encoded garbled-function body. -/
  body : List Bool

/-- Encoding of `EvalGatePar` matching `encProd encUnary (encProd encUnary encBits)`. -/
private enc_structure encEvalGatePar : EvalGatePar where
  secParam : encUnary, width : encUnary, body : encBits

include hf in
private theorem evalGate_step :
    ComputableInPolyTime (fun p : (EvalGatePar × List (List Bool)) × ℕ =>
        evalGate family p.1.1.secParam p.1.1.width p.1.1.body p.1.2 p.2)
      (encProd (encProd encEvalGatePar (encList encBits)) encUnary)
      (encList encBits) := by
  realize_ppt [evalGate]

private theorem length_evalGate_le (k w : ℕ) (body : List Bool) (labels : List (List Bool))
    (g : ℕ) : (encList encBits (evalGate family k w body labels g)).length ≤
      (encList encBits labels).length + (2 * (k + 2) + 1) := by
  simp only [evalGate, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encBits_apply]
  rw [List.length_zipWith, BitString.length_listRow]
  omega

include hf in
/-- `Ev` runs in polynomial time. -/
private theorem evalWord_polyTime :
    ComputableInPolyTime (fun (F, X) => evalWord family F X) (encProd encBits encBits)
      encBits := by
  have := fnDecoder.computableInPolyTime
  have hfold : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (List.range (fnDecoder.decode p.1).1.2.2.2).foldl
        (evalGate family (fnDecoder.decode p.1).1.1
          (wireWidth (fnDecoder.decode p.1).1.2.1 (fnDecoder.decode p.1).1.2.2.2)
          (fnDecoder.decode p.1).2)
        (BitString.listRows (fnDecoder.decode p.1).1.2.1 ((fnDecoder.decode p.1).1.1 + 2) p.2))
      (encProd encBits encBits) (encList encBits) :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encP := encEvalGatePar) (encL := encList encUnary)
      (encB := encList encBits) (encA := encUnary) (encIn := encProd encBits encBits)
      (step := fun (par : EvalGatePar) labels g =>
        evalGate family par.secParam par.width par.body labels g)
      (par := fun p : List Bool × List Bool =>
        (⟨(fnDecoder.decode p.1).1.1,
          wireWidth (fnDecoder.decode p.1).1.2.1 (fnDecoder.decode p.1).1.2.2.2,
          (fnDecoder.decode p.1).2⟩ : EvalGatePar))
      (by realize_ppt) (by realize_ppt) (by realize_ppt [BitString.listRows, BitString.listRow])
      (evalGate_step hf) (growth := fun p => 2 * ((fnDecoder.decode p.1).1.1 + 2) + 1)
      (by growth_poly) (fun _ _ _ _ => length_evalGate_le _ _ _ _ _)
  realize_ppt [evalWord]

/-! ### The body of a garbled function -/

/-- The body of a garbled function with `n` inputs and `q` gates, written from gate data: for each
gate `g < q`, the numbers `A g` and `B g` of its argument wires as `wireWidth n q`-bit numbers, then
its four rows `row g a b i`, where `a` and `b` are its argument wires numbered from `0` and capped
at `cap - 1`. The garbler, the simulator and the hybrid views of the `prv.sim` reduction write their
bodies this way, each with its own rows. The cap keeps the unary wire numbers given to the rows
polynomial in the data, which writes them in binary; a caller caps where the rows cannot tell a
larger wire number from the cap. -/
def bodyWith (n q cap : ℕ) (A B : ℕ → ℕ) (row : ℕ → ℕ → ℕ → ℕ → List Bool) : List Bool :=
  ((List.range q).map fun g =>
    BitString.lowBits (wireWidth n q) (A g) ++ BitString.lowBits (wireWidth n q) (B g) ++
      ((List.range 4).map (row g (min cap (A g) - 1) (min cap (B g) - 1))).flatten).flatten

/-- **`bodyWith` is the body written gate by gate.** When the gate data agree on the gates
`g < q` with the argument wires `A' g` and `B' g`, and the rows on the capped argument wires with
`row' g`, `bodyWith` is the word of `A'`, `B'` and `row'` over the gates. -/
theorem bodyWith_eq_ofFn {n q cap : ℕ} {A B : ℕ → ℕ} {row : ℕ → ℕ → ℕ → ℕ → List Bool}
    (A' B' : Fin q → ℕ) (row' : Fin q → ℕ → List Bool) (hA : ∀ g : Fin q, A g = A' g)
    (hB : ∀ g : Fin q, B g = B' g)
    (hrow : ∀ (g : Fin q) (i : Fin 4),
      row g (min cap (A' g) - 1) (min cap (B' g) - 1) i = row' g i) :
    bodyWith n q cap A B row = (List.ofFn fun g : Fin q =>
      BitString.lowBits (wireWidth n q) (A' g) ++ BitString.lowBits (wireWidth n q) (B' g) ++
        (List.ofFn fun i : Fin 4 => row' g i).flatten).flatten := by
  simp only [bodyWith, List.map_range_eq_ofFn, hA, hB, hrow]

/-- Precompose a 5-argument per-gate slot certificate `hct` with capped argument wires
`min (cap x) (A x g) - 1` and `min (cap x) (B x g) - 1`. -/
theorem cappedGateSlot_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {A B : γ → ℕ → ℕ} {ct : γ → ℕ → ℕ → ℕ → ℕ → List Bool}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hA : ComputableInPolyTime (fun p : γ × ℕ => A p.1 p.2) (encProd encIn encUnary) encNat)
    (hB : ComputableInPolyTime (fun p : γ × ℕ => B p.1 p.2) (encProd encIn encUnary) encNat)
    (hct : ComputableInPolyTime (fun (x, g, a, b, i) => ct x g a b i)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encBits) :
    ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      ct p.1.1 p.1.2 (min (cap p.1.1) (A p.1.1 p.1.2) - 1)
        (min (cap p.1.1) (B p.1.1 p.1.2) - 1) p.2)
      (encProd (encProd encIn encUnary) encUnary) encBits :=
  hct.comp (g := fun p : (γ × ℕ) × ℕ =>
    (p.1.1, p.1.2, min (cap p.1.1) (A p.1.1 p.1.2) - 1,
      min (cap p.1.1) (B p.1.1 p.1.2) - 1, p.2)) (by realize_ppt)

/-- **The body of a garbled function is computed in polynomial time** from gate data: `n`, `q` and
the cap in unary, the argument wire numbers in binary, and rows computed in polynomial time on the
gate, its capped argument wires and the row number in unary. -/
theorem bodyWith_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n q cap : γ → ℕ}
    {A B : γ → ℕ → ℕ} {row : γ → ℕ → ℕ → ℕ → ℕ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hA : ComputableInPolyTime (fun p : γ × ℕ => A p.1 p.2) (encProd encIn encUnary) encNat)
    (hB : ComputableInPolyTime (fun p : γ × ℕ => B p.1 p.2) (encProd encIn encUnary) encNat)
    (hrow : ComputableInPolyTime (fun (x, g, a, b, i) => row x g a b i)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encBits) :
    ComputableInPolyTime (fun x => bodyWith (n x) (q x) (cap x) (A x) (B x) (row x)) encIn
      encBits := by
  have _ := cappedGateSlot_polyTime hcap hA hB hrow
  realize_ppt [bodyWith]

/-! ### Garbling -/

/-- A wire number beyond the coins reads the same permutation bit as the length of the coins. -/
private theorem permOf_min (coins : List Bool) (v : ℕ) :
    permOf coins (min coins.length v) = permOf coins v := by
  rcases le_total coins.length v with h | h
  · simp [permOf, min_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  · rw [min_eq_right h]

/-- A wire number beyond the coins reads the same key as the length of the coins. -/
private theorem keyOf_min (k wires : ℕ) (coins : List Bool) (v : ℕ) (c : Bool) :
    keyOf k wires coins (min coins.length v) c = keyOf k wires coins v c := by
  rcases le_total coins.length v with h | h
  · rw [min_eq_left h]
    have hbeyond (u : ℕ) (hu : coins.length ≤ u) : keyOf k wires coins u c =
        List.replicate (k + 1) false := by
      simp only [keyOf, BitString.listRow]
      rw [List.drop_eq_nil_of_le
          ((Nat.le_of_eq List.length_drop).trans
            ((Nat.sub_le _ _).trans (hu.trans (by split <;> nlinarith)))),
        List.nil_append, List.take_of_length_le (by simp)]
    rw [hbeyond _ le_rfl, hbeyond _ h]
  · rw [min_eq_right h]

/-- Row `i` of gate `g`, reading the 0-indexed argument wires `a` and `b`. -/
private def rowCapped (k n q : ℕ) (coins : List Bool) (a b : ℕ) (t : List Bool) (g i : ℕ) :
    List Bool :=
  let bit := t.getD ((if i.testBit 1 ^^ permOf coins a then 2 else 0) +
    (if i.testBit 0 ^^ permOf coins b then 1 else 0)) false
  List.zipWith xor (labelOf k (n + q) coins (n + g) (bit ^^ permOf coins (n + g)))
    (List.zipWith xor (labelWord family k (keyOf k (n + q) coins a (i.testBit 1))
        (tweak k g i 0))
      (labelWord family k (keyOf k (n + q) coins b (i.testBit 0)) (tweak k g i 1)))

/-- The garbled function of `f` from its data: the header, and the body `bodyWith` of the gate list
with the rows `rowCapped` on argument wires capped at the length of the coins. -/
private theorem fnWord_eq (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    fnWord family k f coins =
      encFn ((k, f.n, f.m, f.gateList.length), bodyWith f.n f.gateList.length (coins.length + 1)
        (fun g => (f.gateList.getD g (0, 0, [])).1) (fun g => (f.gateList.getD g (0, 0, [])).2.1)
        (fun g a b i => rowCapped (family := family) k f.n f.gateList.length coins a b
          (f.gateList.getD g (0, 0, [])).2.2 g i)) := by
  have hgate (g : Fin f.q) : f.gateList.getD g (0, 0, []) = (f.A g, f.B g,
      [f.G g false false, f.G g false true, f.G g true false, f.G g true true]) := by
    simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD]
  have hcap (V : ℕ) : min (coins.length + 1) V - 1 = min coins.length (V - 1) := by omega
  rw [ConventionalCircuit.length_gateList, bodyWith_eq_ofFn f.A f.B (rowWord family k f coins)
    (fun g => by rw [hgate]) (fun g => by rw [hgate])
    (fun g i => by simp only [hgate, rowCapped, rowWord, hcap, permOf_min, keyOf_min, getD_table])]
  rfl

include hf in
private theorem fnWord_polyTime :
    ComputableInPolyTime (fun (k, f, coins) => fnWord family k f.val coins)
      (encProd encUnary (encProd encValidCircuit encBits)) encBits := by
  simp only [fnWord_eq]
  exact ((by realize_ppt : ComputableInPolyTime _ _ encHeader).prod
    (bodyWith_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt [rowCapped]))).encoding_comp

private theorem encInfoWord_eq (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    encInfoWord k f coins = ((List.range (2 * f.n)).map fun j =>
      labelOf k (f.n + f.gateList.length) coins (j / 2) (j.testBit 0 ^^ permOf coins
        (j / 2))).flatten := by
  rw [encInfoWord, ConventionalCircuit.length_gateList, List.map_range_eq_ofFn]

/-- **The decoding information** of a valid circuit on the garbler's coins, the permutation bits of
its output wires, is computed in polynomial time. -/
theorem decInfoWord_polyTime :
    ComputableInPolyTime (fun (f, coins) => decInfoWord f.val coins)
      (encProd encValidCircuit encBits) encBits := by
  have heq : (fun (f, coins) => decInfoWord f.val coins) = fun p : ValidCircuit × List Bool =>
      (List.range p.1.val.m).map fun o => permOf p.2 (p.1.val.n + p.1.val.q - p.1.val.m + o) := by
    funext ⟨f, coins⟩
    simp only [decInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  realize_ppt

include hf in
/-- The garbler runs in polynomial time. -/
private theorem gb_polyTime :
    ComputableInPolyTime (fun (k, f, coins) => (scheme family).gb k f coins)
      (encProd encUnary (encProd encValidCircuit encBits)) Scheme.encGarbled :=
  Scheme.encGarbled_mk_polyTime (fnWord_polyTime hf)
    (by
      simp only [encInfoWord_eq]
      realize_ppt)
    (decInfoWord_polyTime.comp (by realize_ppt))

/-! ### Coins and semantics -/

/-- The number of coins is computed in polynomial time. -/
private theorem coins_polyTime :
    ComputableInPolyTime (fun (k, f) => (scheme family).coins k f)
      (encProd encUnary encValidCircuit) encUnary := by
  realize_ppt [scheme, Scheme.coins]

include hf in
/-- **Point-and-permute garbling is efficient** for every family computed in polynomial time
(`PseudorandomFunction.polyTime` supplies `hf`): the length readers `n` and `m`, the number of
coins and the garbler on `(1^k, f, r)`, and `En`, `Ev`, `De` and `ev` on their encoded arguments,
run in polynomial time, for valid circuits encoded by `encValidCircuit`. -/
theorem scheme_isEfficient : (scheme family).IsEfficient encValidCircuit where
  inLen := circuitData_polyTime.fst'
  outLen := circuitData_polyTime.snd'.fst'
  coins := coins_polyTime
  gb := gb_polyTime hf
  encode := projectiveEncode_polyTime
  evalGarbled := evalWord_polyTime hf
  decode := decodeWord_polyTime
  ev := evalCirc_polyTime

end Cslib.Crypto.Garbling.PointPermute
