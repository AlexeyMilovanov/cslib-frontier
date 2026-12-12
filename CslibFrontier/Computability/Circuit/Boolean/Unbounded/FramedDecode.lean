/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime

/-!
# Framed depth-capped decoding and input padding for extended unbounded circuits

This module provides basis-independent decoding and input-padding infrastructure for circuits over
`Cslib.Circuits.Boolean.Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, and an extra gate
family such as `MOD_m` or `majority`), shared between `ACC⁰` and `TC⁰` witness-verification
bridges:

1. **Framed depth-capped circuit decoding (`decodeExtCircuit`)**: reads the canonical framed code
   `undelimit w` at the start of a bit string `w`, checks canonicality, structural validity for `q`
   inputs and `m` outputs, and depth at most `d`, and returns `Option (Circuit extSignature q m)`,
   together with a polynomial-time code decoder (`computableInPolyTime_decodeExtCircuitCode`).
2. **Input padding (`padTo`)**: pads a single-output `Unbounded.extSignature` circuit from `q`
   inputs to `N ≥ q` inputs with unused dummy inputs, preserving satisfiability under any
   extra-gate interpretation `g` (`padTo_mem_SignatureCircuitSAT_iff`), not increasing depth
   (`depth_padTo_le`), and computable in polynomial time (`computableInPolyTime_padTo`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.decodeExtCircuit`: total framed depth-capped decoder into
  `Option (Circuit extSignature q m)`.
* `Cslib.Circuits.Boolean.Unbounded.padTo`: input-width padding for single-output `extSignature`
  circuits.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.decodeExtCircuit_delimit_append`,
  `Cslib.Circuits.Boolean.Unbounded.decodeExtCircuit_eq_none_of_depth_gt`,
  `Cslib.Circuits.Boolean.Unbounded.decodeExtCircuit_nil`,
  `Cslib.Circuits.Boolean.Unbounded.depth_and_codeLength_of_decodeExtCircuit_eq_some`: correctness,
  boundary rejection, and depth/code-length bounds for `decodeExtCircuit`.
* `Cslib.Circuits.Boolean.Unbounded.computableInPolyTime_decodeExtCircuitCode`: polynomial-time
  computation of the decoded canonical circuit code.
* `Cslib.Circuits.Boolean.Unbounded.padTo_mem_SignatureCircuitSAT_iff`,
  `Cslib.Circuits.Boolean.Unbounded.depth_padTo_le`,
  `Cslib.Circuits.Boolean.Unbounded.computableInPolyTime_padTo`: SAT equivalence, depth bound, and
  polynomial-time computability of `padTo`.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM Cslib.Circuits Cslib.Complexity

/-! ### 1. Framed depth-capped circuit decoding -/

/-- Decode a raw certificate bit string `w` into a valid `q`-input `m`-output circuit over
`Unbounded.extSignature` of depth at most `d`, reading the canonical framed code at the start of
`w` via `undelimit w`. Returns `none` on non-canonical words, malformed codes, wrong output count,
out-of-range wires, or depth `> d`. -/
def decodeExtCircuit (d q m : ℕ) (w : List Bool) :
    Option (Circuit extSignature q m) :=
  let u := undelimit w
  let code := decExtCode.decode u
  if Circuit.encCode encExtOp code = u then
    match Circuit.ofCode (σ := extSignature) q m code with
    | some E => if E.depth ≤ d then some E else none
    | none => none
  else none

/-- Decoding a framed encoding of a valid depth-`≤ d` `q`-input `m`-output circuit recovers it
regardless of trailing padding bits. -/
theorem decodeExtCircuit_delimit_append {d q m : ℕ} (E : Circuit extSignature q m)
    (hdepth : E.depth ≤ d) (pad : List Bool) :
    decodeExtCircuit d q m (delimit (Circuit.encCode encExtOp E.code) ++ pad) = some E := by
  simp only [decodeExtCircuit, undelimit_delimit_append, decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code, hdepth]

/-- Decoding rejects a valid circuit whose depth exceeds the cap `d`. -/
theorem decodeExtCircuit_eq_none_of_depth_gt {d q m : ℕ} (E : Circuit extSignature q m)
    (hdepth : d < E.depth) (pad : List Bool) :
    decodeExtCircuit d q m (delimit (Circuit.encCode encExtOp E.code) ++ pad) = none := by
  have hnot : ¬ E.depth ≤ d := Nat.not_le.mpr hdepth
  simp only [decodeExtCircuit, undelimit_delimit_append, decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code, hnot]

/-- Decoding rejects the empty (non-canonical) certificate word. -/
theorem decodeExtCircuit_nil (d q m : ℕ) : decodeExtCircuit d q m [] = none := by
  unfold decodeExtCircuit
  dsimp only [undelimit]
  split_ifs with h
  · have := congrArg List.length h
    simp [Circuit.encCode] at this
  · rfl

/-- Any circuit returned by `decodeExtCircuit d q m w` has depth at most `d` and canonical code
length at most `w.length / 2`. -/
theorem depth_and_codeLength_of_decodeExtCircuit_eq_some {d q m : ℕ} {w : List Bool}
    {E : Circuit extSignature q m} (h : decodeExtCircuit d q m w = some E) :
    E.depth ≤ d ∧ 2 * (Circuit.encCode encExtOp E.code).length ≤ w.length := by
  unfold decodeExtCircuit at h
  dsimp only at h
  split_ifs at h with hcan
  rcases hof : Circuit.ofCode (σ := extSignature) q m (decExtCode.decode (undelimit w)) with _ | E'
  · simp [hof] at h
  · simp only [hof] at h
    split_ifs at h with hd
    obtain rfl := Option.some.inj h
    rw [Circuit.code_of_ofCode_eq_some hof, hcan]
    have := length_undelimit_add_dropDelimited_le w
    exact ⟨hd, by omega⟩

private theorem validRaw_iff {r m : ℕ} (code : List (ExtOp × List ℕ) × List ℕ) :
    (codeCheck extSignature r code.1 && decide (code.2.length = m) &&
        code.2.all (· < r + code.1.length)) = true ↔
      (Circuit.ofCode (σ := extSignature) r m code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

/-- Decoding a framed certificate `w a` into the canonical code of a depth-`≤ d` circuit over
`Unbounded.extSignature` with `q a` inputs and `m a` outputs is computable in polynomial time. -/
theorem computableInPolyTime_decodeExtCircuitCode {α : Type} {enc : α ↪ List Bool}
    {q m : α → ℕ} {w : α → List Bool} (hq : ComputableInPolyTime q enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hw : ComputableInPolyTime w enc encBits)
    (d : ℕ) :
    ComputableInPolyTime
      (fun a : α => (decodeExtCircuit d (q a) (m a) (w a)).map Circuit.code)
      enc (encSilentOption (Circuit.encCode encExtOp)) := by
  open ComputableInPolyTime in
  let encC := Circuit.encCode encExtOp
  let dec (a : α) := decExtCode.decode (undelimit (w a))
  have hu : ComputableInPolyTime (fun a : α => undelimit (w a)) enc encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hw
  have hcode : ComputableInPolyTime dec enc encC := decExtCode.computableInPolyTime.comp hu
  have hck := Circuits.computableInPolyTime_codeCheck computableInPolyTime_extArity hq hcode.fst'
  have hcan : ComputableInPolyTime
      (fun a : α => decide (Circuit.encCode encExtOp (dec a) = undelimit (w a)))
      enc encBool :=
    decide_eq' (hcode.of_enc_eq (encD := encBits) fun _ => rfl) hu
  have hlen : ComputableInPolyTime (fun a : α => decide ((dec a).2.length = m a)) enc encBool := by
    polytime
  have hall : ComputableInPolyTime
      (fun a : α => (dec a).2.all (· < q a + (dec a).1.length)) enc encBool :=
    allWithInput hcode.snd' (binary_lt' (snd _ _)
      ((unary_to_binary.comp
        (unary_add' hq ((length (enc := Circuit.encGate encExtOp)).comp hcode.fst'))).comp
        (fst _ _)))
  have hdep : ComputableInPolyTime
      (fun a : α => decide (Circuit.rawDepthCode (σ := extSignature) (q a) (dec a) ≤ d))
      enc encBool :=
    unary_le' ((Circuit.computableInPolyTime_rawDepthCode (σ := extSignature)
      encExtOp).comp (hq.prod hcode)) (const d)
  have hvalid := (((hcan.bool_and' hck).bool_and' hlen).bool_and' hall).bool_and' hdep
  refine (hvalid.ite ((optionSome encC).comp hcode) (.const none)).of_enc_eq fun a => ?_
  dsimp only [decodeExtCircuit, Function.comp_apply]
  by_cases hcanp : Circuit.encCode encExtOp (dec a) = undelimit (w a)
  · have hval : (codeCheck extSignature (q a) (dec a).1 && decide ((dec a).2.length = m a) &&
        (dec a).2.all (· < q a + (dec a).1.length)) =
        (Circuit.ofCode (σ := extSignature) (q a) (m a) (dec a)).isSome :=
      Bool.eq_iff_iff.mpr (validRaw_iff _)
    have hcanp' : Circuit.encCode encExtOp (decExtCode.decode (undelimit (w a))) =
        undelimit (w a) := hcanp
    simp only [hcanp, hcanp', decide_true, Bool.true_and, hval, ↓reduceIte]
    rcases hof : Circuit.ofCode (σ := extSignature) (q a) (m a)
        (decExtCode.decode (undelimit (w a))) with _ | E
    · simp [encSilentOption_none]
    · have hEcode : E.code = dec a := Circuit.code_of_ofCode_eq_some hof
      have hdep_eq : Circuit.rawDepthCode (σ := extSignature) (q a) (dec a) = E.depth := by
        rw [← hEcode, Circuit.rawDepthCode_code_eq_depth]
      simp only [Option.isSome_some, Bool.true_and, hdep_eq]
      by_cases hd : E.depth ≤ d <;> simp [hd, hEcode, encC, encSilentOption_none]
  · have hcanp' : Circuit.encCode encExtOp (decExtCode.decode (undelimit (w a))) ≠
        undelimit (w a) := hcanp
    simp only [hcanp, hcanp', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.map_none, encSilentOption_none]

/-! ### 2. Input padding for single-output extended circuits -/

/-- Pad a single-output `Unbounded.extSignature` circuit on `q` inputs with unused dummy inputs up
to `N ≥ q`. -/
def padTo {q : ℕ} (C : Circuit extSignature q 1) (N : ℕ) (h : q ≤ N) :
    Circuit extSignature N 1 :=
  C.comp (Circuit.wiring extSignature (Fin.castLE h))

/-- Padding with unused inputs preserves satisfiability under any extra-gate interpretation `g`. -/
theorem padTo_mem_SignatureCircuitSAT_iff {q : ℕ} (g : ∀ k, BooleanFunction k)
    (C : Circuit extSignature q 1) (N : ℕ) (h : q ≤ N) :
    (⟨N, padTo C N h⟩ ∈ SignatureCircuitSAT (extInterpretation g)) ↔
      ⟨q, C⟩ ∈ SignatureCircuitSAT (extInterpretation g) := by
  simp only [mem_SignatureCircuitSAT, padTo, Circuit.eval_comp, Circuit.eval_wiring]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x (Fin.castLE h i), hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun i => if hi : i.val < q then y ⟨i.val, hi⟩ else false, ?_⟩
    have hfun : (fun i : Fin q =>
        if hi : (Fin.castLE h i).val < q then y ⟨(Fin.castLE h i).val, hi⟩
        else false) = y := by
      funext i
      simp [i.isLt]
    simpa only [Function.comp_def, hfun] using hy

/-- Padding with unused inputs does not increase circuit depth. -/
theorem depth_padTo_le {q : ℕ} (C : Circuit extSignature q 1) (N : ℕ) (h : q ≤ N) :
    (padTo C N h).depth ≤ C.depth := by
  circuit_bound [padTo]

private theorem code_padTo {q : ℕ} (C : Circuit extSignature q 1) (N : ℕ) (h : q ≤ N) :
    (padTo C N h).code = Circuit.compCode N C.code ([], List.range q) := by
  have hw : (Circuit.wiring extSignature (Fin.castLE h)).code = ([], List.range q) := by
    simpa using Circuit.code_wiring_eq_map (σ := extSignature)
      (f := Fin.castLE h) (g := id) fun _ => rfl
  simp only [padTo, Circuit.code_comp, hw]

/-- Padding a polynomial-time family of single-output `Unbounded.extSignature` circuits up to a
polynomial-time unary target input width `N a ≥ (f a).fst` is computable in polynomial time. -/
theorem computableInPolyTime_padTo {α : Type} {enc : α ↪ List Bool}
    {f : α → Σ n, Circuit extSignature n 1} {N : α → ℕ}
    (h : ∀ a, (f a).fst ≤ N a)
    (hf : ComputableInPolyTime f enc (encExtCircuit 1))
    (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime
      (fun a => (⟨N a, padTo (f a).snd (N a) (h a)⟩ : Σ n, Circuit extSignature n 1))
      enc (encExtCircuit 1) := by
  have hcode_pair :=
    (Circuit.computableInPolyTime_arity_code (σ := extSignature) encExtOp 1).comp hf
  have hNbin : ComputableInPolyTime N enc encNat := by polytime
  have hrange : ComputableInPolyTime
      (fun a => (([] : List (ExtOp × List ℕ)), List.range (f a).fst))
      enc (Circuit.encCode encExtOp) :=
    (ComputableInPolyTime.const (encOut := encList (Circuit.encGate encExtOp)) []).prod
      (ComputableInPolyTime.range_binary.comp hcode_pair.fst')
  have hcode := Circuit.computableInPolyTime_compCode hNbin hcode_pair.snd' hrange
  exact (hN.prod hcode).of_enc_eq fun a => by
    rw [encExtCircuit, Circuit.encCircuit_apply]
    exact congrArg _ (Prod.ext rfl (code_padTo (f a).snd (N a) (h a)))

end Cslib.Circuits.Boolean.Unbounded
