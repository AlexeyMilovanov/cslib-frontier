/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Undirected s–t connectivity in `L/poly` via Universal Traversal Sequences (AKLLR 1979)

This module gives the direct Aleliunas–Karp–Lipton–Lovász–Rackoff [AleliunasEtAl1979] proof that
undirected `s`–`t` connectivity belongs to **`L/poly`**, independent of Reingold's deterministic
log-space algorithm (`USTCON_mem_L`):

1. **Polynomial-length unary-port UTS advice (`utsDeg`, `utsAdviceLen`):**
   For input bit-length `m`, set `d := Nat.sqrt m + 2`, so every `USTCONInstance` of encoded length
   `m` satisfies `I.n ≤ d`. Taking a component-universal traversal sequence `σ : List (Fin d)` from
   `exists_componentUniversalTraversalSequence d d`, encoding each port `p : Fin d` in unary as
   `1^p 0` (`≤ d` bits), and padding with trailing `false` bits yields a non-uniform advice string
   of exact polynomially bounded length
   `utsAdviceLen m := 8 * d ^ 6 * (Nat.clog 2 (d * d + 2) + 1)`.
2. **Deterministic log-space traversal verifier:**
   A fixed 8-register `Turing.CounterProgram` reads
   `encProd encBits encBits (adv, x) = delimit adv ++ x`, parses and validates that `x` is a
   well-formed `encUSTCON I` (positive `n`, `s < n`, `t < n`, symmetric zero-diagonal `n × n`
   adjacency matrix, exact length), and streams the unary ports of `adv` to walk
   `I.toRotationMap d hd` from `I.s`, accepting if and only if `I.t` is visited. Every register
   stays at most the encoded pair length `+ 1`, placing the verifier language in
   `L (encProd encBits encBits)` via `Turing.CounterProgram.computableInLogSpace_of_reaches`.
3. **Direct `USTCON ∈ L/poly` (`USTCON_mem_LWithAdvice_of_universalTraversal`,
   `USTCON_image_mem_LPoly_of_universalTraversal`):**
   Combining `USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS` with the log-space
   verifier proves `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen` and hence
   `encUSTCON '' USTCON ∈ LPoly`.

This proves the AKLLR non-uniform containment for undirected connectivity (`USTCON ∈ L/poly`)
directly from universal traversal sequences; general randomized log-space inclusions (`RL`, `BPL`)
are tracked separately in #459.

## Main definitions

* `Cslib.Complexity.utsDeg`, `Cslib.Complexity.utsAdviceLen`: degree parameter and exact
  polynomially bounded advice-length schedule for unary-encoded UTS advice.

## Main results

* `Cslib.Complexity.polynomiallyBounded_utsAdviceLen`: `utsAdviceLen` is polynomially bounded.
* `Cslib.Complexity.USTCON_mem_LWithAdvice_of_universalTraversal`:
  `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen`.
* `Cslib.Complexity.USTCON_image_mem_LPoly_of_universalTraversal`:
  **`USTCON ∈ L/poly`** proved directly from polynomial-length Universal Traversal Sequences
  [AleliunasEtAl1979].

## References

* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*][AleliunasEtAl1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 21.4][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Turing CounterProgram Instr Expr MultiTapeTM

/-! ### Part 1: Unary port encoding, advice schedule, and pure walk semantics -/

/-- Degree parameter `d(m) := Nat.sqrt m + 2` for `USTCON` inputs of encoded length `m`. -/
@[expose] def utsDeg (m : ℕ) : ℕ :=
  Nat.sqrt m + 2

/-- Exact advice bit-length schedule for unary-encoded component-universal traversal sequences
at input bit-length `m`. -/
@[expose] def utsAdviceLen (m : ℕ) : ℕ :=
  8 * utsDeg m ^ 6 * (Nat.clog 2 (utsDeg m * utsDeg m + 2) + 1)

/-- `utsAdviceLen` is polynomially bounded in the input bit-length `m`. -/
theorem polynomiallyBounded_utsAdviceLen : PolynomiallyBounded utsAdviceLen := by
  have hdeg : PolynomiallyBounded utsDeg := by
    refine PolynomiallyBounded.of_forall_le 2 1 fun m => ?_
    have hsq : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
    dsimp only [utsDeg]
    rw [pow_one]
    omega
  have harg : PolynomiallyBounded fun m => utsDeg m * utsDeg m + 2 :=
    (hdeg.mul hdeg).add (PolynomiallyBounded.const 2)
  have hclog : PolynomiallyBounded fun m => Nat.clog 2 (utsDeg m * utsDeg m + 2) + 1 :=
    (polynomiallyBounded_clog_two harg).add (PolynomiallyBounded.const 1)
  have hpow : PolynomiallyBounded fun m => 8 * utsDeg m ^ 6 :=
    (PolynomiallyBounded.const 8).mul (hdeg.pow 6)
  exact hpow.mul hclog

/-- Unary bit encoding of a port-label sequence `σ : List (Fin d)`: each port `p` is written as
`p` ones followed by a single `false` delimiter (`p + 1 ≤ d` bits). -/
private def encodePortSeq {d : ℕ} (σ : List (Fin d)) : List Bool :=
  σ.flatMap fun p => List.replicate p.val true ++ [false]

private theorem length_encodePortSeq_le {d : ℕ} (σ : List (Fin d)) :
    (encodePortSeq σ).length ≤ σ.length * d := by
  induction σ with
  | nil => simp [encodePortSeq]
  | cons p tl ih =>
    simp only [encodePortSeq, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_mul, one_mul] at ih ⊢
    have hp : p.val + 1 ≤ d := p.isLt
    omega

private theorem n_le_utsDeg_length (I : USTCONInstance) :
    I.n ≤ utsDeg I.encode.length := by
  have hlen : I.encode.length = I.n + I.s + I.t + 3 + I.n * I.n := I.toSTCONInstance.length_encode
  have hle : I.n ≤ Nat.sqrt I.encode.length := Nat.le_sqrt.mpr (by omega)
  dsimp only [utsDeg]
  omega

/-- Pure functional semantics of the unary-port advice walk on `I : USTCONInstance`, starting at
vertex `v` with current port accumulator `p` and remaining advice bits `adv`. -/
private def runAdviceWalk (I : USTCONInstance) : ℕ → ℕ → List Bool → Bool
  | v, p, adv =>
    if v = I.t.val then true
    else
      match adv with
      | [] => false
      | true :: rest => runAdviceWalk I v (p + 1) rest
      | false :: rest =>
        let v' :=
          if hp : p < I.n then
            if hv : v < I.n then
              if I.adj ⟨v, hv⟩ ⟨p, hp⟩ then p else v
            else v
          else v
        runAdviceWalk I v' 0 rest

private theorem runAdviceWalk_sound (I : USTCONInstance) :
    ∀ (adv : List Bool) (v p : ℕ) (hv : v < I.n),
      I.graph.Reachable I.s ⟨v, hv⟩ →
      runAdviceWalk I v p adv = true →
      I ∈ USTCON
  | adv, v, p, hv, hreach, hacc => by
    unfold runAdviceWalk at hacc
    by_cases hvt : v = I.t.val
    · have hveq : (⟨v, hv⟩ : Fin I.n) = I.t := Fin.ext hvt
      change I.graph.Reachable I.s I.t
      rwa [← hveq]
    · simp only [hvt, ↓reduceIte] at hacc
      cases adv with
      | nil => cases hacc
      | cons b rest =>
        cases b with
        | true => exact runAdviceWalk_sound I rest v (p + 1) hv hreach hacc
        | false =>
          dsimp only at hacc
          by_cases hp : p < I.n
          · simp only [hp, ↓reduceDIte, hv] at hacc
            by_cases hadj : I.adj ⟨v, hv⟩ ⟨p, hp⟩ = true
            · simp only [hadj, ↓reduceIte] at hacc
              exact runAdviceWalk_sound I rest p 0 hp
                (hreach.trans (SimpleGraph.Adj.reachable hadj)) hacc
            · have hf : I.adj ⟨v, hv⟩ ⟨p, hp⟩ = false := Bool.eq_false_iff.mpr hadj
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hacc
              exact runAdviceWalk_sound I rest v 0 hv hreach hacc
          · simp only [hp, ↓reduceDIte] at hacc
            exact runAdviceWalk_sound I rest v 0 hv hreach hacc

private theorem runAdviceWalk_replicate_true (I : USTCONInstance) (v : ℕ) (hvt : v ≠ I.t.val) :
    ∀ (k p : ℕ) (rest : List Bool),
      runAdviceWalk I v p (List.replicate k true ++ rest) = runAdviceWalk I v (p + k) rest
  | 0, p, rest => by simp
  | k + 1, p, rest => by
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold runAdviceWalk
    simp only [hvt, ↓reduceIte]
    rw [runAdviceWalk_replicate_true I v hvt k (p + 1) rest,
      show p + 1 + k = p + (k + 1) by omega]

private theorem runAdviceWalk_complete_of_walkAt (I : USTCONInstance) {d : ℕ} (hd : I.n ≤ d)
    (pad : List Bool) :
    ∀ (σ : List (Fin d)) (v : Fin I.n),
      (∃ i ≤ σ.length, (I.toRotationMap d hd).walkAt (v,
          fun j : Fin σ.length => σ[j.val]) i = I.t) →
      runAdviceWalk I v.val 0 (encodePortSeq σ ++ pad) = true
  | [], v, ⟨i, hi, hit⟩ => by
    obtain rfl : i = 0 := by
      simp at hi
      omega
    unfold runAdviceWalk
    simp [show v = I.t from hit]
  | q :: tl, v, ⟨i, hi, hit⟩ => by
    by_cases hvt : v.val = I.t.val
    · unfold runAdviceWalk
      simp [hvt]
    · cases i with
      | zero => exact absurd (congrArg Fin.val hit) hvt
      | succ i =>
        have hi' : i ≤ tl.length := by
          simp at hi
          omega
        have hstep_walk : ∀ m ≤ tl.length,
            (I.toRotationMap d hd).walkAt
              (v, fun j : Fin (q :: tl).length => (q :: tl)[j.val]) (m + 1) =
            (I.toRotationMap d hd).walkAt
              ((I.toRotationMap d hd).neighbor v q, fun j : Fin tl.length => tl[j.val]) m := by
          intro m hm
          induction m with
          | zero =>
            rw [(I.toRotationMap d hd).walkAt_succ_of_lt _ (by simp)]
            rfl
          | succ m ihm =>
            have hlt2 : m < tl.length := by omega
            rw [(I.toRotationMap d hd).walkAt_succ_of_lt _ (by simp; omega),
              (I.toRotationMap d hd).walkAt_succ_of_lt _ hlt2, ihm hlt2.le]
            rfl
        rw [hstep_walk i hi'] at hit
        simp only [encodePortSeq, List.flatMap_cons, List.append_assoc]
        rw [runAdviceWalk_replicate_true I v.val hvt q.val 0, Nat.zero_add]
        conv_lhs => unfold runAdviceWalk
        simp only [hvt, ↓reduceIte, List.cons_append]
        have hnext_val :
            (if hp : q.val < I.n then
              if hv : v.val < I.n then
                if I.adj ⟨v.val, hv⟩ ⟨q.val, hp⟩ then q.val else v.val
              else v.val
            else v.val) = ((I.toRotationMap d hd).neighbor v q).val := by
          rw [USTCONInstance.neighbor_toRotationMap]
          by_cases hp : q.val < I.n
          · simp only [hp, ↓reduceDIte, v.isLt, Fin.eta]
            cases I.adj v ⟨q.val, hp⟩ <;> rfl
          · simp only [hp, ↓reduceDIte]
        rw [hnext_val]
        exact runAdviceWalk_complete_of_walkAt I hd pad tl
          ((I.toRotationMap d hd).neighbor v q) ⟨i, hi', hit⟩

/-- Non-uniform UTS advice string at input bit-length `m`, padded with `false` to exact length
`utsAdviceLen m`. -/
private noncomputable def utsAdvice (m : ℕ) : List Bool :=
  let d := utsDeg m
  let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  encodePortSeq σ ++ List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false

private theorem length_utsAdvice (m : ℕ) : (utsAdvice m).length = utsAdviceLen m := by
  let d := utsDeg m
  let hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
  let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  have hlen_le : (encodePortSeq σ).length ≤ utsAdviceLen m := by
    calc (encodePortSeq σ).length
        ≤ σ.length * d := length_encodePortSeq_le σ
      _ ≤ (8 * d ^ 2 * d ^ 3 * (Nat.clog 2 (d * d + 2) + 1)) * d :=
          Nat.mul_le_mul_right d hspec.1
      _ = 8 * d ^ 6 * (Nat.clog 2 (d * d + 2) + 1) := by ring
  change (encodePortSeq σ ++
      List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false).length = utsAdviceLen m
  rw [List.length_append, List.length_replicate]
  omega

private theorem mem_USTCON_iff_runAdviceWalk_utsAdvice (I : USTCONInstance) :
    I ∈ USTCON ↔ runAdviceWalk I I.s.val 0 (utsAdvice I.encode.length) = true := by
  constructor
  · intro hI
    let m := I.encode.length
    let d := utsDeg m
    let hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
    let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
    have hnd : I.n ≤ d := n_le_utsDeg_length I
    have hwalk := (I.mem_USTCON_iff_exists_walkAt_of_componentUTS hnd
      (fun k hk => hspec.2 k (hk.trans hnd))).mp hI
    exact runAdviceWalk_complete_of_walkAt I hnd
      (List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false) σ I.s hwalk
  · intro hacc
    exact runAdviceWalk_sound I (utsAdvice I.encode.length) I.s.val 0 I.s.isLt
      (SimpleGraph.Reachable.refl I.s) hacc

/-! ### Part 2: Deterministic log-space counter program verifier for `(adv, x)` -/

/-- The decider language evaluated by `utsWalkProgram`: `true` iff `p.2 = encUSTCON I` for a
`USTCONInstance` `I` on which `runAdviceWalk I I.s 0 p.1 = true`. -/
private noncomputable def utsDecider (p : List Bool × List Bool) : Bool :=
  Function.extend encUSTCON (fun I => runAdviceWalk I I.s.val 0 p.1) (fun _ => false) p.2

private theorem utsDecider_encUSTCON (adv : List Bool) (I : USTCONInstance) :
    utsDecider (adv, encUSTCON I) = runAdviceWalk I I.s.val 0 adv :=
  Function.Injective.extend_apply encUSTCON.injective _ _ I

private theorem utsDecider_of_not_encUSTCON (adv x : List Bool)
    (h : ¬ ∃ I : USTCONInstance, x = encUSTCON I) :
    utsDecider (adv, x) = false :=
  Function.extend_apply' _ _ _ fun ⟨I, hI⟩ => h ⟨I, hI.symm⟩

private def xOffExpr : Expr :=
  add (mul (const 2) (reg 0)) (const 1)

private def matEntryExpr (a b : Expr) : Expr :=
  add (reg 7) (add (mul a (reg 1)) b)

/-- Eight-register deterministic log-space counter program deciding `utsDecider` on
`encProd encBits encBits (adv, x) = delimit adv ++ x`.
Registers: `0 = advLen`, `1 = n`, `2 = s`, `3 = t`, `4 = u / v`, `5 = w / j`, `6 = p`, `7 = hdr`. -/
private def utsWalkProgram : CounterProgram where
  code :=
    [read (mul (const 2) (reg 0)) 1 2 35,
     assign 0 (add (reg 0) (const 1)) 0,
     read (add xOffExpr (reg 1)) 3 4 35,
     assign 1 (add (reg 1) (const 1)) 2,
     lt (const 0) (reg 1) 5 35,
     read (add (add xOffExpr (add (reg 1) (const 1))) (reg 2)) 6 7 35,
     assign 2 (add (reg 2) (const 1)) 5,
     lt (reg 2) (reg 1) 8 35,
     read (add (add xOffExpr (add (add (reg 1) (reg 2)) (const 2))) (reg 3)) 9 10 35,
     assign 3 (add (reg 3) (const 1)) 8,
     lt (reg 3) (reg 1) 11 35,
     assign 7 (add xOffExpr (add (add (add (reg 1) (reg 2)) (reg 3)) (const 3))) 12,
     lt (reg 4) (reg 1) 13 21,
     assign 5 (const 0) 14,
     lt (reg 5) (reg 1) 15 20,
     read (matEntryExpr (reg 4) (reg 5)) 16 18 35,
     lt (const 0) (eqB (reg 4) (reg 5)) 35 17,
     read (matEntryExpr (reg 5) (reg 4)) 19 35 35,
     read (matEntryExpr (reg 5) (reg 4)) 35 19 35,
     assign 5 (add (reg 5) (const 1)) 14,
     assign 4 (add (reg 4) (const 1)) 12,
     read (add (reg 7) (mul (reg 1) (reg 1))) 35 35 22,
     assign 4 (reg 2) 23,
     assign 5 (const 0) 24,
     assign 6 (const 0) 25,
     lt (const 0) (eqB (reg 4) (reg 3)) 34 26,
     lt (reg 5) (reg 0) 27 35,
     read (add (mul (const 2) (reg 5)) (const 1)) 28 29 35,
     assign 6 (add (reg 6) (const 1)) 33,
     lt (reg 6) (reg 1) 30 32,
     read (matEntryExpr (reg 4) (reg 6)) 31 32 32,
     assign 4 (reg 6) 32,
     assign 6 (const 0) 33,
     assign 5 (add (reg 5) (const 1)) 25,
     accept,
     reject]
  registers := 8

section ProgramVerification

private theorem bounded8 {B r0 r1 r2 r3 r4 r5 r6 r7 : ℕ}
    (h0 : r0 ≤ B) (h1 : r1 ≤ B) (h2 : r2 ≤ B) (h3 : r3 ≤ B)
    (h4 : r4 ≤ B) (h5 : r5 ≤ B) (h6 : r6 ≤ B) (h7 : r7 ≤ B) :
    ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Validated header fields parsed from the unary prefix `1^n 0 1^s 0 1^t 0` of `x`. -/
private structure ParsedHeader (x : List Bool) (n s t : ℕ) : Prop where
  n_pos : 0 < n
  s_lt : s < n
  t_lt : t < n
  n_bits : ∀ i < n, x[i]? = some true
  n_sep : x[n]? = some false
  s_bits : ∀ i < s, x[n + 1 + i]? = some true
  s_sep : x[n + 1 + s]? = some false
  t_bits : ∀ i < t, x[n + s + 2 + i]? = some true
  t_sep : x[n + s + 2 + t]? = some false

/-- Symmetric, loopless adjacency-matrix cell validity at `(u, w)` inside `x`. -/
private def MatrixCellValid (x : List Bool) (n s t u w : ℕ) : Prop :=
  ∃ b : Bool, x[n + s + t + 3 + (u * n + w)]? = some b ∧
    (b = true → u ≠ w) ∧ x[n + s + t + 3 + (w * n + u)]? = some b

/-- Phase 1: scanning `delimit adv` leaves `reg 0 = adv.length` at label `2`. -/
private theorem reaches_scanFrame (adv x : List Bool) {B : ℕ} (hB : adv.length ≤ B) :
    ∀ k ≤ adv.length,
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨0, [k, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ := by
  intro k hk
  induction hrem : adv.length - k generalizing k with
  | zero =>
    obtain rfl : k = adv.length := by omega
    cp_step [getElem?_delimit_append_length]
  | succ m ih =>
    have hlt : k < adv.length := by omega
    cp_step [(getElem?_delimit_append adv x hlt).1]
    cp_step
    exact ih (k + 1) (by omega) (by omega)

/-- Generic unary scan loop at labels `c, c + 1` reading `(delimit adv ++ x)[2*|adv|+1+off+k]?`. -/
private theorem reaches_scanXUnary (adv x : List Bool) {B c r onFalse off : ℕ} {e : Expr}
    (hread : utsWalkProgram.instr c = read e (c + 1) onFalse 35)
    (hinc : utsWalkProgram.instr (c + 1) = assign r (add (reg r) (const 1)) c)
    (regs : ℕ → List ℕ)
    (hset : ∀ k, (regs k).set r ((regs k).getD r 0 + 1) = regs (k + 1))
    (heval : ∀ k, e.eval (regs k) = 2 * adv.length + 1 + (off + k))
    (hbound : ∀ k ≤ x.length, ∀ rv ∈ regs k, rv ≤ B) :
    (∃ k, (∀ i < k, x[off + i]? = some true) ∧ x[off + k]? = some false ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨c, regs 0⟩ ⟨onFalse, regs k⟩) ∨
    (∃ k ≤ x.length, (∀ i < k, x[off + i]? = some true) ∧ x[off + k]? = none ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨c, regs 0⟩ ⟨35, regs k⟩) := by
  set tail := x.drop off
  have htail_len : tail.length ≤ x.length := by simp [tail]
  suffices h : ∀ k ≤ tail.length,
      (∀ i < k, x[off + i]? = some true) →
      (∃ m, (∀ i < m, x[off + i]? = some true) ∧ x[off + m]? = some false ∧
            utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
              ⟨c, regs k⟩ ⟨onFalse, regs m⟩) ∨
      (∃ m ≤ x.length, (∀ i < m, x[off + i]? = some true) ∧ x[off + m]? = none ∧
            utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
              ⟨c, regs k⟩ ⟨35, regs m⟩) by
    exact h 0 (Nat.zero_le _) (fun _ hi => absurd hi (by omega))
  intro k hk hpre
  induction hrem : tail.length - k generalizing k with
  | zero =>
    have hnone : x[off + k]? = none := List.getElem?_eq_none (by simp [tail] at hk hrem; omega)
    refine Or.inr ⟨k, by omega, hpre, hnone, ?_⟩
    refine Reaches.read hread (hbound k (by omega)) ?_
    simp only [heval k, getElem?_delimit_append_boundary, hnone, readLabel]
    exact Reaches.refl _
  | succ rem ih =>
    have hlt : off + k < x.length := by simp [tail] at hk hrem; omega
    have hsome : x[off + k]? = some x[off + k] := List.getElem?_eq_getElem hlt
    cases hb : x[off + k] with
    | false =>
      have hfl : x[off + k]? = some false := by rw [hsome, hb]
      refine Or.inl ⟨k, hpre, hfl, ?_⟩
      refine Reaches.read hread (hbound k (by omega)) ?_
      simp only [heval k, getElem?_delimit_append_boundary, hfl, readLabel]
      exact Reaches.refl _
    | true =>
      have htr : x[off + k]? = some true := by rw [hsome, hb]
      have hstep : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨c, regs k⟩ ⟨c, regs (k + 1)⟩ := by
        refine Reaches.read hread (hbound k (by omega)) ?_
        simp only [heval k, getElem?_delimit_append_boundary, htr, readLabel]
        refine Reaches.assign hinc (hbound k (by omega)) ?_
        simp only [eval_add, eval_reg, eval_const, hset k]
        exact Reaches.refl _
      have hpre' : ∀ i < k + 1, x[off + i]? = some true := fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | rfl
        · exact hpre i hlt'
        · exact htr
      rcases ih (k + 1) (by omega) hpre' (by omega) with
        ⟨m, hm1, hm2, hm3⟩ | ⟨m, hm0, hm1, hm2, hm3⟩
      · exact Or.inl ⟨m, hm1, hm2, hstep.trans hm3⟩
      · exact Or.inr ⟨m, hm0, hm1, hm2, hstep.trans hm3⟩

/-- Scan one unary header field at `(c, c + 1)` and run its range-check `lt` instruction at
`c + 2`, either reaching `c + 3` with the validated value or rejecting at `35`. -/
private theorem reaches_scanAndCheckField (adv x : List Bool) {B c r off : ℕ}
    {e lhs rhs : Expr} {P : ℕ → Prop}
    (hread : utsWalkProgram.instr c = read e (c + 1) (c + 2) 35)
    (hinc : utsWalkProgram.instr (c + 1) = assign r (add (reg r) (const 1)) c)
    (hlt_instr : utsWalkProgram.instr (c + 2) = lt lhs rhs (c + 3) 35)
    (regs : ℕ → List ℕ)
    (hset : ∀ k, (regs k).set r ((regs k).getD r 0 + 1) = regs (k + 1))
    (heval : ∀ k, e.eval (regs k) = 2 * adv.length + 1 + (off + k))
    (hcheck : ∀ k, lhs.eval (regs k) < rhs.eval (regs k) ↔ P k)
    (hbound : ∀ k ≤ x.length, ∀ rv ∈ regs k, rv ≤ B)
    (hbad_none : ∀ k, (∀ i < k, x[off + i]? = some true) → x[off + k]? = none →
      ¬ ∃ I : USTCONInstance, x = encUSTCON I)
    (hbad_lt : ∀ k, (∀ i < k, x[off + i]? = some true) → x[off + k]? = some false → ¬ P k →
      ¬ ∃ I : USTCONInstance, x = encUSTCON I) :
    (∃ k, P k ∧ off + k < x.length ∧
          (∀ i < k, x[off + i]? = some true) ∧ x[off + k]? = some false ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨c, regs 0⟩ ⟨c + 3, regs k⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs', (∀ rv ∈ regs', rv ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨c, regs 0⟩ ⟨35, regs'⟩) := by
  rcases reaches_scanXUnary adv x hread hinc regs hset heval hbound with
    ⟨k, hk_bits, hk_sep, hreach⟩ | ⟨k, hk_le, hk_bits, hk_none, hreach⟩
  · have hk_lt : off + k < x.length := (List.getElem?_eq_some_iff.mp hk_sep).1
    have hbk : ∀ rv ∈ regs k, rv ≤ B := hbound k (by omega)
    by_cases hPk : P k
    · refine Or.inl ⟨k, hPk, hk_lt, hk_bits, hk_sep, hreach.trans ?_⟩
      refine Reaches.lt hlt_instr hbk ?_
      simp only [(hcheck k).mpr hPk, ↓reduceIte]
      exact Reaches.refl _
    · refine Or.inr ⟨hbad_lt k hk_bits hk_sep hPk, regs k, hbk, hreach.trans ?_⟩
      refine Reaches.lt hlt_instr hbk ?_
      simp only [mt (hcheck k).mp hPk, ↓reduceIte]
      exact Reaches.refl _
  · exact Or.inr ⟨hbad_none k hk_bits hk_none, regs k, hbound k hk_le, hreach⟩

private theorem length_encUSTCON (I : USTCONInstance) :
    (encUSTCON I).length = I.n + I.s + I.t + 3 + I.n * I.n :=
  I.toSTCONInstance.length_encode

private theorem getElem?_encUSTCON_n (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.n) :
    (encUSTCON I)[i]? = some (decide (i < I.n)) :=
  I.toSTCONInstance.getElem?_encode_n hi

private theorem getElem?_encUSTCON_s (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.s) :
    (encUSTCON I)[I.n + 1 + i]? = some (decide (i < I.s)) :=
  I.toSTCONInstance.getElem?_encode_s hi

private theorem getElem?_encUSTCON_t (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.t) :
    (encUSTCON I)[I.n + I.s + 2 + i]? = some (decide (i < I.t)) := by
  have h : (encUSTCON I)[I.n + 1 + I.s + 1 + i]? = some (decide (i < I.t)) :=
    I.toSTCONInstance.getElem?_encode_t hi
  rwa [show I.n + 1 + I.s + 1 + i = I.n + I.s + 2 + i by omega] at h

private theorem getElem?_encUSTCON_matrix (I : USTCONInstance) {u v : ℕ}
    (hu : u < I.n) (hv : v < I.n) :
    (encUSTCON I)[I.n + I.s + I.t + 3 + (u * I.n + v)]? = some (I.adj ⟨u, hu⟩ ⟨v, hv⟩) :=
  I.toSTCONInstance.getElem?_encode_matrix hu hv

private theorem unary_field_eq {x : List Bool} {off a b : ℕ}
    (ha : ∀ i ≤ a, x[off + i]? = some (decide (i < a)))
    (hb_bits : ∀ i < b, x[off + i]? = some true) (hb_sep : x[off + b]? = some false) :
    a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hb_bits a hlt
    have h2 := ha a le_rfl
    rw [h1] at h2
    simp at h2
  · have h1 := ha b hgt.le
    rw [hb_sep] at h1
    simp [hgt] at h1

private theorem unary_field_ne_of_none {x : List Bool} {off a k : ℕ}
    (ha_sep : x[off + a]? = some false) (ha_lt : off + a < x.length)
    (hk_bits : ∀ i < k, x[off + i]? = some true) (hk_none : x[off + k]? = none) : False := by
  have hge : x.length ≤ off + k := List.getElem?_eq_none_iff.mp hk_none
  have h2 := hk_bits a (by omega)
  rw [h2] at ha_sep
  cases ha_sep

private theorem header_fields_eq {I : USTCONInstance} {n s t : ℕ}
    (hn_bits : ∀ i < n, (encUSTCON I)[i]? = some true) (hn_sep : (encUSTCON I)[n]? = some false)
    (hs_bits : ∀ i < s, (encUSTCON I)[n + 1 + i]? = some true)
    (hs_sep : (encUSTCON I)[n + 1 + s]? = some false)
    (ht_bits : ∀ i < t, (encUSTCON I)[n + s + 2 + i]? = some true)
    (ht_sep : (encUSTCON I)[n + s + 2 + t]? = some false) :
    I.n = n ∧ I.s.val = s ∧ I.t.val = t := by
  have hIn : I.n = n := unary_field_eq (off := 0)
    (fun i hi => by simpa using getElem?_encUSTCON_n I hi)
    (fun i hi => by simpa using hn_bits i hi) (by simpa using hn_sep)
  have hIs : I.s.val = s := unary_field_eq (off := n + 1)
    (fun i hi => by simpa [hIn] using getElem?_encUSTCON_s I hi) hs_bits hs_sep
  have hIt : I.t.val = t := unary_field_eq (off := n + s + 2)
    (fun i hi => by simpa [hIn, hIs] using getElem?_encUSTCON_t I hi) ht_bits ht_sep
  exact ⟨hIn, hIs, hIt⟩

/-- Phase 2: parsing and range-checking the unary header `(n, s, t)` from label `2`. -/
private theorem reaches_parseHeader (adv x : List Bool) {B : ℕ}
    (hadv_le : adv.length ≤ B) (hx_le : 2 * adv.length + 1 + x.length ≤ B) :
    (∃ n s t, ParsedHeader x n s t ∧ n + s + t + 3 ≤ x.length + 1 ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩
          ⟨12, [adv.length, n, s, t, 0, 0, 0, 2 * adv.length + 1 + (n + s + t + 3)]⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨35, regs⟩) := by
  have hb8 (a b c : ℕ) (ha : a ≤ x.length) (hb : b ≤ x.length) (hc : c ≤ x.length) :
      ∀ r ∈ [adv.length, a, b, c, 0, 0, 0, 0], r ≤ B :=
    bounded8 hadv_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases reaches_scanAndCheckField adv x (B := B) (c := 2) (r := 1) (off := 0)
      (P := fun n => 0 < n) rfl rfl rfl (fun k => [adv.length, k, 0, 0, 0, 0, 0, 0])
      (fun _ => by simp) (fun k => by simp [xOffExpr]) (fun _ => by simp)
      (fun k hk => hb8 k 0 0 hk (by omega) (by omega))
      (fun k hk_bits hk_none ⟨I, hIx⟩ => by
        subst hIx
        exact unary_field_ne_of_none (off := 0) (a := I.n)
          (by simpa using getElem?_encUSTCON_n I le_rfl)
          (by have := length_encUSTCON I; omega) hk_bits hk_none)
      (fun n hn_bits hn_sep hnp ⟨I, hIx⟩ => by
        subst hIx
        have hIn : I.n = n := unary_field_eq (off := 0)
          (fun i hi => by simpa using getElem?_encUSTCON_n I hi) hn_bits hn_sep
        have := I.n_pos
        omega) with
    ⟨n, hn_pos, hn_lt, hn_bits, hn_sep, hreachN⟩ | hrej
  · simp only [Nat.zero_add] at hn_bits hn_sep
    have hIn_eq (I : USTCONInstance) (hIx : encUSTCON I = x) : I.n = n := by
      subst hIx
      exact unary_field_eq (off := 0)
        (fun i hi => by simpa using getElem?_encUSTCON_n I hi)
        (fun i hi => by simpa using hn_bits i hi) (by simpa using hn_sep)
    rcases reaches_scanAndCheckField adv x (B := B) (c := 5) (r := 2) (off := n + 1)
        (P := fun s => s < n) rfl rfl rfl (fun k => [adv.length, n, k, 0, 0, 0, 0, 0])
        (fun _ => by simp) (fun k => by simp [xOffExpr]; omega) (fun _ => by simp)
        (fun k hk => hb8 n k 0 (by omega) hk (by omega))
        (fun k hk_bits hk_none ⟨I, hIx⟩ => by
          have hIn := hIn_eq I hIx.symm
          subst hIx
          exact unary_field_ne_of_none (off := n + 1) (a := I.s.val)
            (by simpa [hIn] using getElem?_encUSTCON_s I le_rfl)
            (by have := length_encUSTCON I; omega) hk_bits hk_none)
        (fun s hs_bits hs_sep hslt ⟨I, hIx⟩ => by
          have hIn := hIn_eq I hIx.symm
          subst hIx
          have hIs : I.s.val = s := unary_field_eq (off := n + 1)
            (fun i hi => by simpa [hIn] using getElem?_encUSTCON_s I hi) hs_bits hs_sep
          have := I.s.isLt
          omega) with
      ⟨s, hs_lt, hs_len, hs_bits, hs_sep, hreachS⟩ | ⟨hnot, regs, hregs, hreachS⟩
    · rcases reaches_scanAndCheckField adv x (B := B) (c := 8) (r := 3) (off := n + s + 2)
          (P := fun t => t < n) rfl rfl rfl (fun k => [adv.length, n, s, k, 0, 0, 0, 0])
          (fun _ => by simp) (fun k => by simp [xOffExpr]; omega) (fun _ => by simp)
          (fun k hk => hb8 n s k (by omega) (by omega) hk)
          (fun k hk_bits hk_none ⟨I, hIx⟩ => by
            have hIn := hIn_eq I hIx.symm
            subst hIx
            have hIs : I.s.val = s := unary_field_eq (off := n + 1)
              (fun i hi => by simpa [hIn] using getElem?_encUSTCON_s I hi)
              hs_bits hs_sep
            exact unary_field_ne_of_none (off := n + s + 2) (a := I.t.val)
              (by simpa [hIn, hIs] using getElem?_encUSTCON_t I le_rfl)
              (by have := length_encUSTCON I; omega) hk_bits hk_none)
          (fun t ht_bits ht_sep htlt ⟨I, hIx⟩ => by
            subst hIx
            obtain ⟨hIn, _, hIt⟩ :=
              header_fields_eq hn_bits hn_sep hs_bits hs_sep ht_bits ht_sep
            have := I.t.isLt
            omega) with
        ⟨t, ht_lt, ht_len, ht_bits, ht_sep, hreachT⟩ | ⟨hnot, regs, hregs, hreachT⟩
      · have hstep11 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨11, [adv.length, n, s, t, 0, 0, 0, 0]⟩
            ⟨12, [adv.length, n, s, t, 0, 0, 0, 2 * adv.length + 1 + (n + s + t + 3)]⟩ := by
          cp_step [xOffExpr, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        exact Or.inl ⟨n, s, t,
          ⟨hn_pos, hs_lt, ht_lt, hn_bits, hn_sep, hs_bits, hs_sep, ht_bits, ht_sep⟩,
          by omega, ((hreachN.trans hreachS).trans hreachT).trans hstep11⟩
      · exact Or.inr ⟨hnot, regs, hregs, (hreachN.trans hreachS).trans hreachT⟩
    · exact Or.inr ⟨hnot, regs, hregs, hreachN.trans hreachS⟩
  · exact Or.inr hrej

/-- Phase 3 single-cell check at `(u, w)` from label `14`: advances to `w + 1` iff valid, else
rejects at `35`. -/
private theorem reaches_checkCell (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B)
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    (MatrixCellValid x n s t u w ∧
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
        ⟨14, [adv.length, n, s, t, u, w + 1, 0, hdr]⟩) ∨
    (¬ MatrixCellValid x n s t u w ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  have hb : ∀ r ∈ [adv.length, n, s, t, u, w, 0, hdr], r ≤ B :=
    bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2
  have h1 : hdr + (u * n + w) = 2 * adv.length + 1 + (n + s + t + 3 + (u * n + w)) := by omega
  have h2 : hdr + (w * n + u) = 2 * adv.length + 1 + (n + s + t + 3 + (w * n + u)) := by omega
  cases hx1 : x[n + s + t + 3 + (u * n + w)]? with
  | none =>
    refine Or.inr ⟨(fun ⟨_, h, _⟩ => by simp [hx1] at h), _, hb, ?_⟩
    cp_step
    cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
  | some b =>
    by_cases hdiag : b = true ∧ u = w
    · obtain ⟨rfl, rfl⟩ := hdiag
      refine Or.inr ⟨(fun ⟨_, hb1, hne, _⟩ => by
          rw [hx1] at hb1
          exact hne (Option.some.inj hb1).symm rfl), _, hb, ?_⟩
      cp_step
      cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
      cp_step [eval_eqB, decide_true, Bool.toNat_true]
    · have hne : b = true → u ≠ w := fun hb' huw => hdiag ⟨hb', huw⟩
      have h17_18 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
          ⟨if b then 17 else 18, [adv.length, n, s, t, u, w, 0, hdr]⟩ := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cp_step
          cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
        · simp only [↓reduceIte]
          have huw : u ≠ w := hne rfl
          cp_step
          cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
          cp_step [eval_eqB, huw, decide_false, Bool.toNat_false]
      have hread_symm : utsWalkProgram.instr (if b then 17 else 18) =
          read (matEntryExpr (reg 5) (reg 4)) (if b then 19 else 35) (if b then 35 else 19) 35 := by
        cases b <;> rfl
      cases hx2 : x[n + s + t + 3 + (w * n + u)]? with
      | some b2 =>
        by_cases hbb : b2 = b
        · subst hbb
          refine Or.inl ⟨⟨b2, hx1, hne, hx2⟩, h17_18.trans ?_⟩
          refine Reaches.read hread_symm hb ?_
          simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, h2, getElem?_delimit_append_boundary, hx2, readLabel]
          cases b2 <;> cp_step
        · refine Or.inr ⟨(fun ⟨_, hb1, _, hb2⟩ => by
              rw [hx1] at hb1
              rw [hx2] at hb2
              exact hbb ((Option.some.inj hb2).trans (Option.some.inj hb1).symm)),
            _, hb, h17_18.trans ?_⟩
          refine Reaches.read hread_symm hb ?_
          simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, h2, getElem?_delimit_append_boundary, hx2, readLabel]
          cases b <;> cases b2 <;> simp_all [Reaches.refl]
      | none =>
        refine Or.inr ⟨(fun ⟨_, _, _, hb2⟩ => by simp [hx2] at hb2),
          _, hb, h17_18.trans ?_⟩
        refine Reaches.read hread_symm hb ?_
        simp only [matEntryExpr, eval_add, eval_mul, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ, h2, getElem?_delimit_append_boundary, hx2, readLabel]
        exact Reaches.refl _

/-- Phase 3 inner loop: validates row `u` across columns `w, …, n - 1`. -/
private theorem reaches_checkRow (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) (u : ℕ) (hu : u < n) :
    ∀ w ≤ n, (∀ w' < w, MatrixCellValid x n s t u w') →
      ((∀ w' < n, MatrixCellValid x n s t u w') ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
          ⟨20, [adv.length, n, s, t, u, n, 0, hdr]⟩) ∨
      ((¬ ∀ w' < n, MatrixCellValid x n s t u w') ∧
        ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  intro w hw hpre
  induction hrem : n - w generalizing w with
  | zero =>
    obtain rfl : w = n := by omega
    refine Or.inl ⟨hpre, ?_⟩
    cp_step
  | succ rem ih =>
    have hw_lt : w < n := by omega
    rcases reaches_checkCell adv x hhdr hB hu hw_lt with
      ⟨hcell, hstep⟩ | ⟨hncell, regs, hregs, hstep⟩
    · have hpre' : ∀ w' < w + 1, MatrixCellValid x n s t u w' := fun w' hw' => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw') with hlt' | rfl
        · exact hpre w' hlt'
        · exact hcell
      rcases ih (w + 1) (by omega) hpre' (by omega) with
        ⟨hall, hreach⟩ | ⟨hnall, regs, hregs, hreach⟩
      · exact Or.inl ⟨hall, hstep.trans hreach⟩
      · exact Or.inr ⟨hnall, regs, hregs, hstep.trans hreach⟩
    · exact Or.inr ⟨fun hall => hncell (hall w hw_lt), regs, hregs, hstep⟩

/-- Phase 3 outer loop: validates rows `u, …, n - 1` of the adjacency matrix. -/
private theorem reaches_checkMatrix (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) :
    ∀ u w : ℕ, u ≤ n → w ≤ n → (∀ u' < u, ∀ w' < n, MatrixCellValid x n s t u' w') →
      ((∀ u' < n, ∀ w' < n, MatrixCellValid x n s t u' w') ∧
        ∃ w', w' ≤ n ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩
            ⟨21, [adv.length, n, s, t, n, w', 0, hdr]⟩) ∨
      ((¬ ∀ u' < n, ∀ w' < n, MatrixCellValid x n s t u' w') ∧
        ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  intro u w hu hw hpre
  induction hrem : n - u generalizing u w with
  | zero =>
    obtain rfl : u = n := by omega
    refine Or.inl ⟨hpre, w, hw, ?_⟩
    cp_step
  | succ rem ih =>
    have hu_lt : u < n := by omega
    have hstep12 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨14, [adv.length, n, s, t, u, 0, 0, hdr]⟩ := by
      cp_step
      cp_step
    rcases reaches_checkRow adv x hhdr hB u hu_lt 0 (Nat.zero_le _)
        (fun _ h => absurd h (by omega)) with
      ⟨hrow, hreach_row⟩ | ⟨hnrow, regs, hregs, hreach_row⟩
    · have hstep20 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨20, [adv.length, n, s, t, u, n, 0, hdr]⟩
          ⟨12, [adv.length, n, s, t, u + 1, n, 0, hdr]⟩ := by
        cp_step
      have hpre' : ∀ u' < u + 1, ∀ w' < n, MatrixCellValid x n s t u' w' := fun u' hu' => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu') with hlt' | rfl
        · exact hpre u' hlt'
        · exact hrow
      rcases ih (u + 1) n (by omega) le_rfl hpre' (by omega) with
        ⟨hall, w', hw', hrest⟩ | ⟨hnall, regs, hregs, hrest⟩
      · exact Or.inl ⟨hall, w', hw', (hstep12.trans hreach_row).trans (hstep20.trans hrest)⟩
      · exact Or.inr ⟨hnall, regs, hregs, (hstep12.trans hreach_row).trans (hstep20.trans hrest)⟩
    · exact Or.inr ⟨fun hall => hnrow (hall u hu_lt), regs, hregs, hstep12.trans hreach_row⟩

/-- Reconstructing `I : USTCONInstance` from a bitstring `x` that passed Phases 2–3. -/
private theorem eq_encUSTCON_of_valid {x : List Bool} {n s t : ℕ}
    (hh : ParsedHeader x n s t)
    (hmat : ∀ u < n, ∀ w < n, MatrixCellValid x n s t u w)
    (hend : x[n + s + t + 3 + n * n]? = none) :
    ∃ I : USTCONInstance, x = encUSTCON I ∧ I.n = n ∧ I.s.val = s ∧ I.t.val = t := by
  have hn_pos : 0 < n := hh.n_pos
  let adj : Fin n → Fin n → Bool := fun a b => x.getD (n + s + t + 3 + (a.val * n + b.val)) false
  have hadj_get : ∀ a b : Fin n, x[n + s + t + 3 + (a.val * n + b.val)]? = some (adj a b) := by
    intro a b
    obtain ⟨bit, hbit, -⟩ := hmat a.val a.isLt b.val b.isLt
    have hval : adj a b = bit := by
      dsimp only [adj]
      rw [List.getD_eq_getElem?_getD, hbit]
      rfl
    rw [hval, hbit]
  have hsymm : ∀ a b : Fin n, adj a b = adj b a := fun a b => by
    obtain ⟨bit, hbit1, -, hbit2⟩ := hmat a.val a.isLt b.val b.isLt
    have h1 := hadj_get a b
    have h2 := hadj_get b a
    rw [hbit1] at h1
    rw [hbit2] at h2
    exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
  have hloop : ∀ a : Fin n, adj a a = false := fun a => by
    obtain ⟨bit, hbit1, hne, -⟩ := hmat a.val a.isLt a.val a.isLt
    have h1 := hadj_get a a
    rw [hbit1] at h1
    cases h : adj a a
    · rfl
    · exact absurd rfl (hne ((Option.some.inj h1).trans h))
  let I : USTCONInstance := ⟨n, adj, hsymm, hloop, ⟨s, hh.s_lt⟩, ⟨t, hh.t_lt⟩⟩
  have hx_len : x.length = n + s + t + 3 + n * n := by
    have hle : x.length ≤ n + s + t + 3 + n * n := List.getElem?_eq_none_iff.mp hend
    obtain ⟨_, hlast, -⟩ := hmat (n - 1) (by omega) (n - 1) (by omega)
    have hlt_last := (List.getElem?_eq_some_iff.mp hlast).1
    have hprod : (n - 1) * n + (n - 1) + 1 = n * n := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  refine ⟨I, List.ext_getElem (by rw [length_encUSTCON]; exact hx_len) fun i hi1 hi2 => ?_,
    rfl, rfl, rfl⟩
  have hEq : x[i]? = (encUSTCON I)[i]? := by
    by_cases h1 : i ≤ n
    · rw [getElem?_encUSTCON_n I h1]
      rcases lt_or_eq_of_le h1 with hlt | rfl
      · simpa [I, hlt] using hh.n_bits i hlt
      · simpa [I] using hh.n_sep
    · by_cases h2 : i ≤ n + 1 + s
      · have hj : i - (n + 1) ≤ s := by omega
        rw [show i = n + 1 + (i - (n + 1)) by omega, getElem?_encUSTCON_s I hj]
        rcases lt_or_eq_of_le hj with hlt | heq
        · simpa [I, hlt] using hh.s_bits _ hlt
        · simpa [I, heq] using hh.s_sep
      · by_cases h3 : i ≤ n + s + 2 + t
        · have hj : i - (n + s + 2) ≤ t := by omega
          rw [show i = n + s + 2 + (i - (n + s + 2)) by omega, getElem?_encUSTCON_t I hj]
          rcases lt_or_eq_of_le hj with hlt | heq
          · simpa [I, hlt] using hh.t_bits _ hlt
          · simpa [I, heq] using hh.t_sep
        · have hmat_idx : i - (n + s + t + 3) < n * n := by omega
          set q := (i - (n + s + t + 3)) / n
          set r := (i - (n + s + t + 3)) % n
          have hq : q < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr : r < n := Nat.mod_lt _ hn_pos
          have hqr : q * n + r = i - (n + s + t + 3) := by
            rw [Nat.mul_comm]
            exact Nat.div_add_mod _ n
          have hi_eq : n + s + t + 3 + (q * n + r) = i := by omega
          rw [← hi_eq, hadj_get ⟨q, hq⟩ ⟨r, hr⟩, getElem?_encUSTCON_matrix I hq hr]
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
  exact Option.some.inj hEq

/-- Phase 3 wrapper: validates the matrix and trailing boundary from label `12`, reconstructing `I`
at label `25` or rejecting at label `35`. -/
private theorem reaches_validateBody (adv x : List Bool) {n s t hdr B : ℕ}
    (hh : ParsedHeader x n s t)
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) :
    (∃ I : USTCONInstance, x = encUSTCON I ∧ I.n = n ∧ I.s.val = s ∧ I.t.val = t ∧
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨12, [adv.length, n, s, t, 0, 0, 0, hdr]⟩
        ⟨25, [adv.length, n, s, t, s, 0, 0, hdr]⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨12, [adv.length, n, s, t, 0, 0, 0, hdr]⟩ ⟨35, regs⟩) := by
  rcases reaches_checkMatrix adv x hhdr hB 0 0 (Nat.zero_le _) (Nat.zero_le _)
      (fun _ h => absurd h (by omega)) with
    ⟨hmat, w', hw', hreachM⟩ | ⟨hnmat, regs, hregs, hreachM⟩
  · have hb21 : ∀ r ∈ [adv.length, n, s, t, n, w', 0, hdr], r ≤ B :=
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.1 (by omega) (by omega) hB.2.2.2.2
    have hend_idx : hdr + n * n = 2 * adv.length + 1 + (n + s + t + 3 + n * n) := by omega
    cases hend : x[n + s + t + 3 + n * n]? with
    | none =>
      obtain ⟨I, hIx, hIn, hIs, hIt⟩ := eq_encUSTCON_of_valid hh hmat hend
      refine Or.inl ⟨I, hIx, hIn, hIs, hIt, hreachM.trans ?_⟩
      cp_step [hend_idx, getElem?_delimit_append_boundary, hend]
      cp_step
      cp_step
      cp_step
    | some bit =>
      refine Or.inr ⟨?_, _, hb21, hreachM.trans ?_⟩
      · rintro ⟨I, rfl⟩
        obtain ⟨hIn, hIs, hIt⟩ := header_fields_eq hh.n_bits hh.n_sep hh.s_bits hh.s_sep
          hh.t_bits hh.t_sep
        have hlenI : (encUSTCON I).length = n + s + t + 3 + n * n := by
          have h := length_encUSTCON I
          have hmul : I.n * I.n = n * n := by rw [hIn]
          omega
        have hnone : (encUSTCON I)[n + s + t + 3 + n * n]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hnone] at hend
        cases hend
      · cp_step [hend_idx, getElem?_delimit_append_boundary, hend]
        cases bit <;> exact Reaches.refl _
  · refine Or.inr ⟨?_, regs, hregs, hreachM⟩
    rintro ⟨I, rfl⟩
    obtain ⟨hIn, hIs, hIt⟩ := header_fields_eq hh.n_bits hh.n_sep hh.s_bits hh.s_sep
      hh.t_bits hh.t_sep
    refine hnmat fun u hu v hv => ?_
    have huI : u < I.n := by omega
    have hvI : v < I.n := by omega
    refine ⟨I.adj ⟨u, huI⟩ ⟨v, hvI⟩, ?_, ?_, ?_⟩
    · simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I huI hvI
    · intro htrue huv
      subst huv
      have := I.loopless ⟨u, huI⟩
      rw [htrue] at this
      cases this
    · rw [I.symm]
      simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I hvI huI

/-- Phase 4 single advice-bit transition from label `25` when `v ≠ I.t` and `j < adv.length`. -/
private theorem reaches_walkStep (adv : List Bool) (I : USTCONInstance) {B : ℕ}
    (hB : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B)
    {j v p : ℕ} (hj : j < adv.length) (hv : v < I.n) (hp : p ≤ j) (hvt : v ≠ I.t.val) :
    ∃ v' p', v' < I.n ∧ p' ≤ j + 1 ∧
      runAdviceWalk I v p (adv.drop j) = runAdviceWalk I v' p' (adv.drop (j + 1)) ∧
      utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
        ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, 2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩
        ⟨25, [adv.length, I.n, I.s, I.t, v', j + 1, p',
          2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩ := by
  set hdr := 2 * adv.length + 1 + (I.n + I.s + I.t + 3)
  have hdrop : adv.drop j = adv[j] :: adv.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hstep27 : utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
      ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, hdr]⟩
      ⟨if adv[j] then 28 else 29, [adv.length, I.n, I.s, I.t, v, j, p, hdr]⟩ := by
    cp_step [eval_eqB, hvt]
    cp_step
    cases hbit : adv[j]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cp_step [(getElem?_delimit_append adv (encUSTCON I) hj).2, hbit]
    · simp only [↓reduceIte]
      cp_step [(getElem?_delimit_append adv (encUSTCON I) hj).2, hbit]
  cases hbit : adv[j] with
  | true =>
    rw [hbit] at hstep27
    refine ⟨v, p + 1, hv, by omega, ?_, hstep27.trans ?_⟩
    · conv_lhs => unfold runAdviceWalk
      simp only [hvt, ↓reduceIte, hdrop, hbit]
    · cp_step
      cp_step
  | false =>
    rw [hbit] at hstep27
    by_cases hpn : p < I.n
    · have hmat_bit : (delimit adv ++ encUSTCON I)[hdr + (v * I.n + p)]? =
          some (I.adj ⟨v, hv⟩ ⟨p, hpn⟩) := by
        rw [show hdr + (v * I.n + p) =
          2 * adv.length + 1 + (I.n + I.s + I.t + 3 + (v * I.n + p)) by omega,
          getElem?_delimit_append_boundary]
        exact I.toSTCONInstance.getElem?_encode_matrix hv hpn
      cases hadj : I.adj ⟨v, hv⟩ ⟨p, hpn⟩ with
      | true =>
        refine ⟨p, 0, hpn, Nat.zero_le _, ?_, hstep27.trans ?_⟩
        · conv_lhs => unfold runAdviceWalk
          simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, hv, ↓reduceDIte, hadj]
        · cp_step
          cp_step [matEntryExpr, hmat_bit, hadj]
          cp_step
          cp_step
          cp_step
      | false =>
        refine ⟨v, 0, hv, Nat.zero_le _, ?_, hstep27.trans ?_⟩
        · conv_lhs => unfold runAdviceWalk
          simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, hv, ↓reduceDIte, hadj, Bool.false_eq_true]
        · cp_step
          cp_step [matEntryExpr, hmat_bit, hadj]
          cp_step
          cp_step
    · refine ⟨v, 0, hv, Nat.zero_le _, ?_, hstep27.trans ?_⟩
      · conv_lhs => unfold runAdviceWalk
        simp only [hvt, ↓reduceIte, hdrop, hbit, hpn, ↓reduceDIte]
      · cp_step
        cp_step
        cp_step

/-- Phase 4: the walk loop from label `25` matches `runAdviceWalk I v p (adv.drop j)` exactly. -/
private theorem reaches_walkLoop (adv : List Bool) (I : USTCONInstance) {B : ℕ}
    (hB : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B) :
    ∀ (j v p : ℕ), j ≤ adv.length → v < I.n → p ≤ j →
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
          ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, 2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩
          ⟨if runAdviceWalk I v p (adv.drop j) then 34 else 35, regs⟩ := by
  set hdr := 2 * adv.length + 1 + (I.n + I.s + I.t + 3)
  intro j v p hj hv hp
  induction hrem : adv.length - j generalizing j v p with
  | zero =>
    obtain rfl : j = adv.length := by omega
    refine ⟨[adv.length, I.n, I.s, I.t, v, adv.length, p, hdr],
      bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) hB.1 (by omega) hB.2.2.2.2, ?_⟩
    by_cases hvt : v = I.t.val
    · have hrun : runAdviceWalk I v p (adv.drop adv.length) = true := by
        unfold runAdviceWalk
        simp [hvt]
      rw [hrun]
      simp only [↓reduceIte]
      cp_step [eval_eqB, hvt, decide_true, Bool.toNat_true]
    · have hrun : runAdviceWalk I v p (adv.drop adv.length) = false := by
        unfold runAdviceWalk
        simp [hvt]
      rw [hrun]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cp_step [eval_eqB, hvt]
      cp_step
  | succ rem ih =>
    by_cases hvt : v = I.t.val
    · refine ⟨[adv.length, I.n, I.s, I.t, v, j, p, hdr],
        bounded8 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (by omega) (by omega) (by omega) hB.2.2.2.2, ?_⟩
      have hrun : runAdviceWalk I v p (adv.drop j) = true := by
        unfold runAdviceWalk
        simp [hvt]
      rw [hrun]
      simp only [↓reduceIte]
      cp_step [eval_eqB, hvt, decide_true, Bool.toNat_true]
    · obtain ⟨v', p', hv', hp', hrun_eq, hstep⟩ :=
        reaches_walkStep adv I hB (by omega) hv hp hvt
      obtain ⟨regs, hregs, hnext⟩ := ih (j + 1) v' p' (by omega) hv' hp' (by omega)
      exact ⟨regs, hregs, by rw [hrun_eq]; exact hstep.trans hnext⟩

/-- Complete correctness proof of `utsWalkProgram`: on every pair `(adv, x)`, it halts with
`encBool (utsDecider (adv, x))`, keeping all 8 registers at most the encoded pair length + 1. -/
private theorem computableInLogSpace_utsDecider :
    ComputableInLogSpace utsDecider (encProd encBits encBits) encBool := by
  refine utsWalkProgram.computableInLogSpace_of_reaches 1 fun ⟨adv, x⟩ => ?_
  set w := encProd encBits encBits (adv, x)
  have hw_eq : w = delimit adv ++ x := rfl
  have hw_len : w.length = 2 * adv.length + 1 + x.length := by
    rw [hw_eq, length_delimit_append]
  set B := (w.length + 1) ^ 1
  have hB_eq : B = w.length + 1 := pow_one _
  have hphase1 : utsWalkProgram.Reaches w (utsWalkProgram.Running B) utsWalkProgram.init
      ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ := by
    simpa [CounterProgram.init, utsWalkProgram, hw_eq] using
      reaches_scanFrame adv x (by omega) 0 (Nat.zero_le _)
  rcases reaches_parseHeader adv x (B := B) (by omega) (by omega) with
    ⟨n, s, t, hh, hlen_hdr, hphase2⟩ | ⟨hnot, regs, hregs, hphase2⟩
  · set hdr := 2 * adv.length + 1 + (n + s + t + 3)
    have hB5 : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B :=
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    rcases reaches_validateBody adv x hh (rfl : hdr = _) hB5 with
      ⟨I, hIx, hIn, hIs, hIt, hphase3⟩ | ⟨hnot, regs, hregs, hphase3⟩
    · have hB5I : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
          2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B :=
        ⟨hB5.1, by omega, by omega, by omega, by omega⟩
      obtain ⟨regs, hregs, hwalk⟩ := reaches_walkLoop adv I hB5I 0 I.s.val 0
        (Nat.zero_le _) I.s.isLt (Nat.zero_le _)
      rw [List.drop_zero] at hwalk
      have hwalk' : utsWalkProgram.Reaches w (utsWalkProgram.Running B)
          ⟨25, [adv.length, n, s, t, s, 0, 0, hdr]⟩
          ⟨if runAdviceWalk I I.s.val 0 adv then 34 else 35, regs⟩ := by
        simpa only [hw_eq, hIx, hIn, hIs, hIt, hdr] using hwalk
      refine ⟨⟨_, regs⟩, (hphase1.trans (hphase2.trans hphase3)).trans hwalk', ?_, hregs⟩
      rw [hIx, utsDecider_encUSTCON]
      cases runAdviceWalk I I.s.val 0 adv <;> rfl
    · refine ⟨⟨35, regs⟩, hphase1.trans (hphase2.trans hphase3), ?_, hregs⟩
      rw [utsDecider_of_not_encUSTCON adv x hnot]
      rfl
  · refine ⟨⟨35, regs⟩, hphase1.trans hphase2, ?_, hregs⟩
    rw [utsDecider_of_not_encUSTCON adv x hnot]
    rfl

end ProgramVerification

/-! ### Part 3: Direct `USTCON ∈ L/poly` from Universal Traversal Sequences -/

/-- **Undirected `s`–`t` connectivity in `L/utsAdviceLen`** via polynomial-length Universal
Traversal Sequences [AleliunasEtAl1979], proved directly without Reingold's `USTCON ∈ L`. -/
theorem USTCON_mem_LWithAdvice_of_universalTraversal :
    encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen := by
  refine ⟨utsAdvice, length_utsAdvice, {p | utsDecider p = true},
    ⟨utsDecider, computableInLogSpace_utsDecider, fun _ => Iff.rfl⟩, fun x => ?_⟩
  change x ∈ encUSTCON '' USTCON ↔ utsDecider (utsAdvice x.length, x) = true
  by_cases hx : ∃ I : USTCONInstance, x = encUSTCON I
  · obtain ⟨I, rfl⟩ := hx
    rw [utsDecider_encUSTCON]
    change encUSTCON I ∈ encUSTCON '' USTCON ↔
      runAdviceWalk I I.s.val 0 (utsAdvice I.encode.length) = true
    rw [← mem_USTCON_iff_runAdviceWalk_utsAdvice I]
    exact ⟨fun ⟨J, hJ, hEq⟩ => encUSTCON.injective hEq ▸ hJ, fun hI => ⟨I, hI, rfl⟩⟩
  · rw [utsDecider_of_not_encUSTCON _ _ hx]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨I, -, rfl⟩
    exact hx ⟨I, rfl⟩

/-- **Aleliunas–Karp–Lipton–Lovász–Rackoff Theorem (`USTCON ∈ L/poly`)** [AleliunasEtAl1979]:
the encoded undirected `s`–`t` connectivity language belongs to `L/poly`, proved directly from
polynomial-length Universal Traversal Sequences and a deterministic log-space traversal verifier
(independent of Reingold's `USTCON ∈ L`; general randomized log-space inclusions for `RL` and
`BPL` are tracked in #459). -/
theorem USTCON_image_mem_LPoly_of_universalTraversal :
    encUSTCON '' USTCON ∈ LPoly :=
  WithAdvice_subset_WithPolyAdvice polynomiallyBounded_utsAdviceLen
    USTCON_mem_LWithAdvice_of_universalTraversal

end Cslib.Complexity
