/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.CompressionPolyTime
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Checked `ACC⁰` decoders for polynomial-time functions under `P ⊆ ACC⁰`

If every language in `P` has `AC⁰[m]` circuits of depth `d` and quasi-polynomial size, then every
function `F` computed in polynomial time on inputs `(x, i)`, with `|i| = a x`, has checked
decoders (`Cslib.Circuits.Boolean.SymAnd.exists_checkedDecoders`): a
`Cslib.Circuits.Boolean.SymAnd.CheckedACC0Decoders`, polynomial-time families of a depth-`(d + 5)`
check circuit `C₁ (x, e)` and a depth-`(d + 2)` decoder `D (x, e)` on the `a x` bits of `i`, such
that `D (x, e)` computes the bits of `F (x, i)` whenever `C₁ (x, e)` is unsatisfiable, and some `e`
of quasi-polynomial length makes `C₁ (x, e)` unsatisfiable. This is the
compression step of [Williams2014], Lemma 3.1, for decoders computed in polynomial time, with the
size of the circuits for `P` allowed to be quasi-polynomial; the construction is in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compression`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_checkedDecoderFamily`: unconditional polynomial-time
  checked decoder family for a polynomial-time function, with per-instance completeness from any
  small circuit for its run-bit predicate.
* `Cslib.Circuits.Boolean.SymAnd.exists_checkedDecoders`: checked decoders for a polynomial-time
  function, assuming that every language in `P` has depth-`d` `AC⁰[m]` circuits of
  quasi-polynomial size.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Lemma 3.1]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.CookLevin Cslib.Logic.PL
  Compression

/-- The certificate length for a guessed circuit on `delimit x` and `nG x` further inputs whose code
has length at most `2 ^ (c (log₂ N + 1) ^ k)` on `N` inputs in all: it is computable in binary in
polynomial time and quasi-polynomial in `|x|`. -/
private theorem certificateLength_polyTime_and_le {nG : List Bool → ℕ}
    (hnG : ComputableInPolyTime nG encBits encUnary) (c k : ℕ) :
    ComputableInPolyTime
        (fun x => 2 * 2 ^ (c * (Nat.log 2 ((2 * x.length + 1) + nG x) + 1) ^ k) + 1)
        encBits encNat ∧
      ∃ slack degree : ℕ, ∀ x : List Bool,
        2 * 2 ^ (c * (Nat.log 2 ((2 * x.length + 1) + nG x) + 1) ^ k) + 1 ≤
          2 ^ (slack * (Nat.log 2 x.length + 1) ^ degree) := by
  let Q : ℕ → ℕ := fun N => 2 ^ (c * (Nat.log 2 N + 1) ^ k)
  have hlenx : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
    fun_prop
  refine ⟨?_, ?_⟩
  · have hlog := unary_log_two
    have hpow := binary_two_pow
    polytime
  obtain ⟨cn, kn, hn_le⟩ := hnG.polyBounded_length.exists_le
  have hQ : QuasipolynomiallyBounded Q := .of_le_two_pow_log_succ fun _ => le_rfl
  have hbudget : QuasipolynomiallyBounded
      fun n => 2 * Q ((2 * n + 1) + cn * (n + 1) ^ kn) + 1 :=
    ((QuasipolynomiallyBounded.const 2).mul
      (hQ.comp (.of_polynomiallyBounded (by fun_prop)))).add (.const 1)
  obtain ⟨slack, degree, hle⟩ := hbudget.exists_le_two_pow_log_succ
  refine ⟨slack, degree, fun x => le_trans ?_ (hle x.length)⟩
  have h := hn_le x
  simp only [encUnary_apply, List.length_replicate] at h
  change nG x ≤ cn * (x.length + 1) ^ kn at h
  dsimp only [Q]
  gcongr

/-- **Unconditional checked `ACC⁰` decoder family for a polynomial-time function** ([Williams2014],
Lemma 3.1, compression step): for every polynomial-time `F` and polynomial-time widths `a`, `J`,
every depth `d` and modulus `m`, there exist a polynomial-time width `nG`, a polynomial-time
run-bit predicate `run`, and polynomial-time check and decoder circuit families of depths at most
`d + 5` and `d + 2` such that whenever `check (x, e)` is unsatisfiable, `decoder (x, e)` computes
the first `J x` bits of `F (x, i)`, and at any instance `x` and budget `ℓ`, any depth-`≤ d + 1`
circuit `G` on `nG x` inputs computing `run (delimit x ++ List.ofFn z)` whose framed code fits in
`ℓ` yields a certificate `e` of length `ℓ` making `check (x, e)` unsatisfiable. -/
theorem exists_checkedDecoderFamily (m d : ℕ)
    {a J : List Bool → ℕ} (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary)
    {F : List Bool × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits) :
    ∃ (nG : List Bool → ℕ) (run : List Bool → Bool)
      (check : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (a p.1) 1)
      (decoder : (p : List Bool × List Bool) → Circuit Unbounded.extSignature (a p.1) (J p.1)),
      ComputableInPolyTime nG encBits encUnary ∧
      ComputableInPolyTime run encBits encBool ∧
      ComputableInPolyTime (fun p => (check p).code) (encProd encBits encBits)
        (Circuit.encCode Unbounded.encExtOp) ∧
      ComputableInPolyTime (fun p => (decoder p).code) (encProd encBits encBits)
        (Circuit.encCode Unbounded.encExtOp) ∧
      (∀ p, (check p).depth ≤ d + 5) ∧
      (∀ p, (decoder p).depth ≤ d + 2) ∧
      (∀ x e, ⟨a x, check (x, e)⟩ ∉
          SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
        ∀ (i : BitString (a x)) (j : Fin (J x)),
          (decoder (x, e)).eval (Unbounded.extInterpretation (modGate m)) i j =
            (F (x, List.ofFn i)).getD j false) ∧
      ∀ (x : List Bool) (ℓ : ℕ) (G : Circuit Unbounded.extSignature (nG x) 1),
        G.depth ≤ d + 1 →
        (delimit (Circuit.encCode Unbounded.encExtOp G.code)).length ≤ ℓ →
        (∀ z : BitString (nG x),
          G.eval (Unbounded.extInterpretation (modGate m)) z 0 =
            run (delimit x ++ List.ofFn z)) →
        ∃ e : List Bool, e.length = ℓ ∧
          ⟨a x, check (x, e)⟩ ∉
            SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := computableInPolyTime_queryBit hJ hF
  obtain ⟨cT, dT, ht⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  classical
  have hrun : ∀ w, (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).state = none ∧
      (tm.runFrom (tm.initCfg w) (cT * (w.length + 1) ^ dT)).output = [queryBit J F w] :=
    fun w => (htm w).runFrom_of_le (ht _)
  obtain ⟨cI, hI⟩ := exists_index_lt_of_determined k State
  set W := width cT dT cI a J
  have hW := computableInPolyTime_width cT dT cI ha hJ
  have hout : ∀ x, outVar (k := k) (State := State) cT dT a J x ≤ W x := fun x =>
    (index_lt_width hI (Or.inr (Or.inl ⟨_, le_rfl, _, Feature.out_mem_basic _, rfl⟩))).le
  refine ⟨fun x => J x + W x + a x, runBit tm cT dT J W,
    fun p => checkCircuit tm cT dT cI a J (d + 1) p.1 p.2,
    fun p => decoderCircuit (k := k) (State := State) cT dT cI a J (d + 1) p.1 p.2,
    by fun_prop, computableInPolyTime_runBit tm cT dT hJ hW,
    computableInPolyTime_checkCircuit_code tm cT dT cI ha hJ (d + 1),
    computableInPolyTime_decoderCircuit_code k State cT dT cI ha hJ (d + 1) hout,
    fun p => (depth_checkCircuit_le _ _ _).trans (by omega),
    fun p => (depth_decoderCircuit_le _ _ _).trans (by omega),
    fun x e hx i j => eval_decoderCircuit_of_not_mem m hrun hI (d + 1) x e hx i j,
    fun x ℓ G hGd hfl hGeval => ?_⟩
  set u := Circuit.encCode Unbounded.encExtOp G.code
  refine ⟨delimit u ++ List.replicate (ℓ - (delimit u).length) false, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · have hdec : Unbounded.decodeExtCircuit (d + 1) (J x + W x + a x) 1
        (delimit u ++ List.replicate (ℓ - (delimit u).length) false) = some G :=
      Unbounded.decodeExtCircuit_delimit_append G hGd _
    refine checkCircuit_not_mem m hI (d + 1) x _ fun z => ?_
    rw [guessed, hdec, Option.getD_some, hGeval]

/-- **Checked `ACC⁰` decoders for polynomial-time functions** ([Williams2014], Lemma 3.1, for
decoders computed in polynomial time). If every language in `P` has `AC⁰[m]` circuits of depth `d`
and quasi-polynomial size, then for every polynomial-time `F` and polynomial-time widths `a`, `J`,
there are checked decoders on `a x` inputs, with check circuits of depth `d + 5` and decoders of
depth `d + 2`, such that `D (x, e)` computes the first `J x` bits of `F (x, i)` whenever
`C₁ (x, e)` is unsatisfiable, and for every `x` some `e` of the certificate length,
quasi-polynomial in `|x|`, makes `C₁ (x, e)` unsatisfiable. The assumption is used once, for the
language of the run bits of a machine computing the bits of `F`, which is in `P`
(`computableInPolyTime_runBit`). -/
theorem exists_checkedDecoders {m d : ℕ} (hm : 0 < m)
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → ∃ s : ℕ → ℕ,
      QuasipolynomiallyBounded s ∧ ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ s n)
    {a J : List Bool → ℕ} (ha : ComputableInPolyTime a encBits encUnary)
    (hJ : ComputableInPolyTime J encBits encUnary)
    {F : List Bool × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits) :
    ∃ R : CheckedACC0Decoders (d + 5) (d + 2) a a J,
      (∀ x e, ⟨a x, R.check (x, e)⟩ ∉
          SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
        ∀ (i : BitString (a x)) (j : Fin (J x)),
          (R.decoder (x, e)).eval (Unbounded.extInterpretation (modGate m)) i j =
            (F (x, List.ofFn i)).getD j false) ∧
      ∀ x, ∃ e : List Bool, e.length = R.certLength x ∧
        ⟨a x, R.check (x, e)⟩ ∉
          SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) := by
  obtain ⟨nG, run, check, decoder, hnG, hrun, hcheck, hdec, hdC, hdD, hsound, hcomp⟩ :=
    exists_checkedDecoderFamily m d ha hJ hF
  let L : Language Bool := {w | run w = true}
  obtain ⟨s, hs, hC⟩ := hP L ⟨run, hrun, fun _ => Iff.rfl⟩
  obtain ⟨c₀, hG⟩ := Unbounded.exists_hardwirePrefix_code_le hm hC
  have hcodeQ : QuasipolynomiallyBounded fun N => c₀ * (N + s N + 1) ^ 3 :=
    (QuasipolynomiallyBounded.const c₀).mul
      ((((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add hs).add
        (.const 1)).pow 3)
  obtain ⟨cG, kG, hcode⟩ := hcodeQ.exists_le_two_pow_log_succ
  let Q : ℕ → ℕ := fun N => 2 ^ (cG * (Nat.log 2 N + 1) ^ kG)
  let ℓ : List Bool → ℕ := fun x => 2 * Q ((2 * x.length + 1) + nG x) + 1
  obtain ⟨hℓ, cℓ, kℓ, hℓ_le⟩ := certificateLength_polyTime_and_le hnG cG kG
  refine ⟨{ certLength := ℓ, slack := cℓ, degree := kℓ, check := check, decoder := decoder,
            certLength_polyTime := hℓ, certLength_le := hℓ_le, check_polyTime := hcheck,
            decoder_polyTime := hdec, depth_check_le := hdC, depth_decoder_le := hdD },
    hsound, fun x => ?_⟩
  obtain ⟨G, hGeval, hGdepth, hGcode⟩ := hG (delimit x) (nG x)
  replace hGcode := hGcode.trans (hcode ((delimit x).length + nG x))
  have hfl : (delimit (Circuit.encCode Unbounded.encExtOp G.code)).length ≤ ℓ x := by
    rw [length_delimit] at hGcode ⊢
    dsimp only [ℓ, Q]
    omega
  exact hcomp x (ℓ x) G hGdepth hfl fun z => Bool.eq_iff_iff.2 (hGeval z)

end Cslib.Circuits.Boolean.SymAnd
