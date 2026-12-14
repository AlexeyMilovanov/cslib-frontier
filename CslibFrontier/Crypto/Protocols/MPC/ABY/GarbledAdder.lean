/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
public import CslibFrontier.Foundations.Data.BitString.RippleCarry
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY arithmetic–Yao algebraic conversions (`A2Y`, `A2B`, `Y2A`) and ideal-oracle `Y2A` masking step

Formalizes the algebraic arithmetic–Yao share conversions built on the verified `k`-bit
Kolesnikov–Schneider ripple-carry adder `rippleAdd`, together with an ideal-oracle additive-masking
step for `Y2A` (tracking issue #13261 covers instantiating the garbled-circuit `A2Y`, `A2B`, and
`Y2A` protocols of [DemmlerSchneiderZohner2015] Sections IV-C, IV-D, and IV-F over
`CslibFrontier.Crypto.Protocols.MPC.Yao`):

1. **Algebraic Arithmetic-to-Yao (`a2y`, Section IV-C, p. 7):** given arithmetic shares
   `a : AShare k` and fresh garbler material `g : YGarblerShare k L`, evaluates `rippleAdd` on the
   bit decompositions `(BitString.equivZModPow2 k).symm a.share0` and
   `(BitString.equivZModPow2 k).symm a.share1` to form a valid `YShare k L` encoding
   `(BitString.equivZModPow2 k).symm a.secret` (`a2y_correct`).
2. **Algebraic Arithmetic-to-Boolean (`a2b = y2b ∘ a2y`, Section IV-D, p. 7):** extracts Boolean
   shares encoding `(BitString.equivZModPow2 k).symm a.secret` (`a2b_correct`).
3. **Algebraic sign-flipped garbled-adder `Y2A` (`y2a`, Section IV-F, p. 8):** given a Yao share
   `y : YShare k L` and mask `r : ZMod (2 ^ k)`, outputs `AShare k` with `P₀`'s share `-r` and
   `P₁`'s share
   `BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))`
   (`y2a_correct`). Compared to the subtraction circuit `(r, x - r)` described in
   [DemmlerSchneiderZohner2015] Section IV-F (p. 8), negating `P₀`'s share reuses `rippleAdd`
   directly. (ABY's preferred OT-hybrid `Y2A = B2A ∘ Y2B` protocol is in
   `CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions`.)
4. **Ideal-oracle additive-masking step (`y2aIdealAdderProtocol`, not DSZ15 §IV-F garbled-circuit
   `Y2A`; tracked in #13261):** given an ideal opened-addition oracle `idealOpenedAdderWorld` that
   directly decodes `y.secret` from colour bits and adds `r` without garbled tables or wire-key
   checks, proves that uniform additive masking `(-r, x + r)` satisfies `PerfectSemiHonestPrivate`
   against every static coalition (`y2aIdealAdderProtocol_correct`,
   `perfectSemiHonestPrivate_y2aIdealAdder`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.a2y`, `Cslib.Crypto.Protocols.MPC.ABY.a2b`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2a`: algebraic arithmetic–Yao conversions using `rippleAdd`.
* `Cslib.Crypto.Protocols.MPC.ABY.idealOpenedAdderSpec`,
  `Cslib.Crypto.Protocols.MPC.ABY.idealOpenedAdderAnswer`,
  `Cslib.Crypto.Protocols.MPC.ABY.idealOpenedAdderWorld`: ideal opened-addition oracle for the
  `Y2A` additive-masking step (tracked in #13261).
* `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdderSchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdderProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdderFunctionality`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdderSim`: ideal-oracle `Y2A` masking step.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.a2y_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2b_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2a_correct`: algebraic correctness of `a2y`, `a2b`, and `y2a`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdderProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2aIdealAdder`: correctness and exact
  semi-honest privacy of the ideal-oracle `Y2A` additive-masking step (tracked in #13261).

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D, and
  IV-F (pp. 7–8).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.BitString Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Section 1: Algebraic Arithmetic–Yao Conversions (`a2y`, `a2b`, `y2a`) -/

/-- Algebraic ABY `A2Y` conversion ([DemmlerSchneiderZohner2015], Section IV-C, p. 7): evaluates
`rippleAdd` on the bit decompositions of `a.share0` and `a.share1` and assigns wire labels under
fresh garbler material `g`. -/
@[expose] def a2y {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active :=
    let sumBits :=
      rippleAdd ((BitString.equivZModPow2 k).symm a.share0)
        ((BitString.equivZModPow2 k).symm a.share1)
    fun j => g.label j (sumBits j)

/-- **ABY `A2Y` Algebraic Correctness**: `a2y a g` is a valid `YShare k L` encoding
`(BitString.equivZModPow2 k).symm a.secret`. -/
theorem a2y_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2y a g).Valid ((BitString.equivZModPow2 k).symm a.secret) := by
  intro j
  simp only [a2y, AShare.secret, rippleAdd_equivZModPow2_symm]

/-- Algebraic ABY `A2B` conversion ([DemmlerSchneiderZohner2015], Section IV-D, p. 7):
`a2b a g = y2b (a2y a g)`. -/
@[expose] def a2b {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : BShare k :=
  y2b (a2y a g)

/-- **ABY `A2B` Algebraic Correctness**: `(a2b a g).secret = (BitString.equivZModPow2 k).symm
a.secret`. -/
theorem a2b_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2b a g).secret = (BitString.equivZModPow2 k).symm a.secret :=
  y2b_correct (a2y_correct a g)

/-- Algebraic sign-flipped garbled-adder `Y2A` conversion ([DemmlerSchneiderZohner2015],
Section IV-F, p. 8, using `(-r, x + r)` to reuse `rippleAdd` directly): `P₀` outputs `-r` and `P₁`
outputs `BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))`. -/
@[expose] def y2a (k : ℕ) {L : Type} (y : YShare k L) (r : ZMod (2 ^ k)) : AShare k where
  share0 := -r
  share1 := BitString.equivZModPow2 k (rippleAdd y.secret ((BitString.equivZModPow2 k).symm r))

/-- **ABY `Y2A` Algebraic Correctness**: on any valid `YShare k L` encoding `x`,
`(y2a k y r).secret = BitString.equivZModPow2 k x`. -/
theorem y2a_correct (k : ℕ) {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) (r : ZMod (2 ^ k)) :
    (y2a k y r).secret = BitString.equivZModPow2 k x := by
  simp only [AShare.secret, y2a, y.secret_of_valid hv, equivZModPow2_rippleAdd,
    Equiv.apply_symm_apply, add_comm _ r, neg_add_cancel_left]

/-! ### Section 2: Ideal-Oracle `Y2A` Additive-Masking Step (Tracked in #13261) -/

/-- Ideal opened-addition oracle specification for the `Y2A` additive-masking step (not a garbled
circuit; tracked in #13261): `P₀` submits `(g, rBits)` and `P₁` submits active labels `act`, and
the oracle returns `()` to `P₀` and `rippleAdd (YShare.secret ⟨g, act⟩) rBits` to `P₁`. -/
@[expose, reducible] def idealOpenedAdderSpec (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases (YGarblerShare k L × BitString k) (fun _ => Fin k → L × Bool)
  Answer _ := Fin.cases Unit (fun _ => BitString k)

/-- Deterministic answer function of `idealOpenedAdderSpec k L`: decodes colour bits via
`YShare.secret` (without checking wire keys or `YShare.Valid`) and adds `P₀`'s mask bits with
`rippleAdd`. -/
@[expose] def idealOpenedAdderAnswer {k : ℕ} {L : Type}
    (q : (s : Fin 2) → (idealOpenedAdderSpec k L).Query () s) (s : Fin 2) :
    (idealOpenedAdderSpec k L).Answer () s :=
  Fin.cases () (fun _ => rippleAdd (YShare.secret ⟨(q 0).1, q 1⟩) (q 0).2) s

/-- Deterministic ideal opened-addition oracle world for the `Y2A` additive-masking step
(tracked in #13261). -/
@[expose] def idealOpenedAdderWorld (k : ℕ) (L : Type) :
    MultiOracleWorld (idealOpenedAdderSpec k L) :=
  fun _ q => pure (idealOpenedAdderAnswer q)

/-- One-round `idealOpenedAdderSpec k L` schedule for `y2aIdealAdderProtocol`. -/
@[expose, reducible] def y2aIdealAdderSchedule (k : ℕ) (L : Type) :
    Schedule 2 (idealOpenedAdderSpec k L) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Ideal-oracle additive-masking step for `Y2A` (not DSZ15 §IV-F garbled-circuit `Y2A`; tracked in
#13261): `P₀` samples a uniform mask `r : ZMod (2 ^ k)`, submits `(g, equivZModPow2.symm r)` to
`idealOpenedAdderWorld`, and outputs `-r`, while `P₁` submits its active labels and converts the
opened sum bit-string to `ZMod (2 ^ k)`. -/
@[expose] noncomputable def y2aIdealAdderProtocol (k : ℕ) (L : Type) :
    Protocol 2 (idealOpenedAdderSpec k L) (y2aIdealAdderSchedule k L)
      (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) where
  sampleCoins := sampleTwoPartyCoins (ZMod (2 ^ k))
  steps := .oracle
    (fun s st => Fin.cases
      (motive := fun s => YaoPartyType k L s × TwoPartyCoins (ZMod (2 ^ k)) s →
        (idealOpenedAdderSpec k L).Query () s)
      (fun (st : YGarblerShare k L × ZMod (2 ^ k)) =>
        (st.1, (BitString.equivZModPow2 k).symm st.2))
      (fun _ (st : (Fin k → L × Bool) × Unit) => st.1) s st)
    (.done fun i st => Fin.cases
      (motive := fun i => (YaoPartyType k L i × TwoPartyCoins (ZMod (2 ^ k)) i) ×
        (Round.oracle (spec := idealOpenedAdderSpec k L) ()
          (Function.Embedding.refl (Fin 2))).Received i → ZMod (2 ^ k))
      (fun st => Prod.casesOn st fun p _ => Prod.casesOn p fun _ (r : ZMod (2 ^ k)) => -r)
      (fun j st => Prod.casesOn st fun _ recv => BitString.equivZModPow2 k (recv j.succ rfl))
      i st)

/-- Ideal randomized functionality for the `Y2A` additive-masking step: outputs fresh uniform
two-party additive shares of `BitString.equivZModPow2 k (YShare.secret ⟨x 0, x 1⟩)`. -/
@[expose] noncomputable def y2aIdealAdderFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (YaoPartyType k L) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (BitString.equivZModPow2 k (YShare.secret ⟨x 0, x 1⟩))

private def y2aIdealAdderViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : YaoPartyType k L i) (yi : ZMod (2 ^ k)) :
    PartyView (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (y2aIdealAdderSchedule k L) i :=
  match i, xi with
  | 0, g =>
      { input := g
        coins := -yi
        received := (Round.receivedOracleRefl (spec := idealOpenedAdderSpec k L) (op := ()) 0 (),
          ()) }
  | 1, act =>
      { input := act
        coins := ()
        received := (Round.receivedOracleRefl (spec := idealOpenedAdderSpec k L) (op := ()) 1
          ((BitString.equivZModPow2 k).symm yi), ()) }

/-- Static coalition simulator for the ideal-oracle `Y2A` additive-masking step
`y2aIdealAdderProtocol`: `P₀`'s coin is `-y₀` and `P₁`'s opened oracle output is
`(BitString.equivZModPow2 k).symm y₁`. -/
def y2aIdealAdderSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (y2aIdealAdderSchedule k L)
      (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I :=
  fun xI yI => pure fun i => y2aIdealAdderViewOfInOut k L i.val (xI i) (yI i)

private theorem evalWith_y2aIdealAdderProtocol (k : ℕ) (L : Type)
    (x : (i : Fin 2) → YaoPartyType k L i) :
    (y2aIdealAdderProtocol k L).evalWith (idealOpenedAdderWorld k L) x =
      (ProbComp.eval (y2aIdealAdderFunctionality k L x)).map fun y =>
        (fun i => y2aIdealAdderViewOfInOut k L i (x i) (y i), y) := by
  set s : ZMod (2 ^ k) := BitString.equivZModPow2 k (YShare.secret ⟨x 0, x 1⟩)
  rw [Protocol.evalWith_eq, y2aIdealAdderProtocol, eval_pi_sampleTwoPartyCoins,
    y2aIdealAdderFunctionality, ProbComp.eval_sampleAdditiveShares_two s]
  simp only [pmf_norm, idealOpenedAdderWorld, Steps.evalWith_oracle, Steps.evalWith_done]
  change (PMF.uniformOfFintype (ZMod (2 ^ k))).map _ =
    (PMF.uniformOfFintype (ZMod (2 ^ k))).map _
  relabel_uniform (Equiv.neg (ZMod (2 ^ k))) with u₀
  have hsum : BitString.equivZModPow2 k
      (rippleAdd (YShare.secret ⟨x 0, x 1⟩) ((BitString.equivZModPow2 k).symm u₀)) =
      s - (Equiv.neg (ZMod (2 ^ k))) u₀ := by
    simp only [equivZModPow2_rippleAdd, Equiv.apply_symm_apply, Equiv.neg_apply, s, sub_neg_eq_add]
  have hbits : rippleAdd (YShare.secret ⟨x 0, x 1⟩) ((BitString.equivZModPow2 k).symm u₀) =
      (BitString.equivZModPow2 k).symm (s - (Equiv.neg (ZMod (2 ^ k))) u₀) := by
    rw [← hsum, Equiv.symm_apply_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      exact PartyView.ext rfl (neg_neg u₀).symm (Prod.ext (Round.deliverOracle_refl_eq _ 0) rfl)
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ((Round.deliverOracle_refl_eq _ 1).trans ?_) rfl)
      exact congrArg (Round.receivedOracleRefl (spec := idealOpenedAdderSpec k L) (op := ()) 1)
        hbits
  · match i with
    | 0 => rfl
    | 1 => exact hsum

/-- Correctness of the ideal-oracle `Y2A` additive-masking step (`y2aIdealAdderProtocol`, tracked
in #13261): on any valid `YShare k L` encoding `x`, every execution outputs additive shares
summing to `BitString.equivZModPow2 k x`. -/
theorem y2aIdealAdderProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : BitString k)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k)))
      (y2aIdealAdderSchedule k L) i) × (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((y2aIdealAdderProtocol k L).evalWith (idealOpenedAdderWorld k L)
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = BitString.equivZModPow2 k x := by
  rw [evalWith_y2aIdealAdderProtocol, y2aIdealAdderFunctionality,
    ProbComp.eval_sampleAdditiveShares_two] at hres
  supp_cases hres with ⟨_, ⟨u₀, -, rfl⟩, rfl⟩
  change u₀ + (BitString.equivZModPow2 k y.secret - u₀) = BitString.equivZModPow2 k x
  rw [add_sub_cancel, y.secret_of_valid hv]

/-- Ideal-oracle additive-masking privacy step for `Y2A` (not DSZ15 §IV-F garbled-circuit `Y2A`,
which is tracked in #13261): in `idealOpenedAdderWorld k L`, `y2aIdealAdderProtocol k L` realizes
`y2aIdealAdderFunctionality k L` with exact distribution equality against every static coalition
`I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_y2aIdealAdder (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (y2aIdealAdderProtocol k L) (idealOpenedAdderWorld k L)
      (y2aIdealAdderFunctionality k L) (y2aIdealAdderSim k L) := by
  intro I x
  rw [Protocol.realJoint, evalWith_y2aIdealAdderProtocol, eval_idealJoint]
  simp only [y2aIdealAdderSim, pmf_norm]
  rfl

end Cslib.Crypto.Protocols.MPC.ABY
