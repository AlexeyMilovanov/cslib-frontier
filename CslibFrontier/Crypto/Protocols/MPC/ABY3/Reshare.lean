/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.NoOracle
public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Self-Contained 3PC Replicated Resharing, Multiplication, and Constant-Communication Dot Product

This module builds on `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` (`RSS3Share`,
`reconstruct`, `partyHold`, `rss3MulLocalOfHold`, `rss3MulLocal`) to formalize the self-contained
1-private 3-party resharing, multiplication, and length-`m` vector dot-product protocols of
[Mohassel and Rindal][MohasselRindal2018] (building on
[Araki, Furukawa, Lindell, Nof, and Ohara][ArakiFurukawaLindellNofOhara2016]) in `noOracleWorld`
without a trusted zero-sharing setup:

1. **Coin-bijection 1-privacy engine** (`singlePartySim`, `idealJoint_eq_realJoint_of_equiv`,
   built on the deterministic `noOracleSpec` execution of `Cslib.Crypto.Protocols.MPC.NoOracle`):
   for any 3-party `noOracleSpec` protocol with uniform party coins, an explicit coin-space
   bijection `((j : Fin 3) → Coins j) ≃ IdealR × SimC i` certifies exact distributional equality
   of ideal and real joint view-and-output distributions for every static coalition `I` with
   `I.card ≤ 1`.
2. **Self-contained resharing (`reshareProtocol`, `reshareProtocol_one_private`):** given any
   per-party local share map `loc : (i : Fin 3) → In i → R` over a finite additive commutative
   group `R`, the three parties generate a correlated zero-sharing `c i - c (i + 1)` from uniform
   local coins `c i` and reshare `z i = loc i (x i) + c i - c (i + 1)`. `reshareSchedule` has 6
   messages: 3 for the coin exchange, which does not depend on the inputs, and 3 online messages of
   **1 ring element per party**. `reshareProtocol_one_private` proves exact
   `PerfectSemiHonestPrivateLe 1` against `rss3ViewFunctionality`.
3. **Multiplication and length-`m` dot product (`mulProtocol`, `dotProdLocal`, `dotProdShare`,
   `reconstruct_dotProdShare`, `dotProdProtocol`, `dotProdProtocol_one_private`):** instantiates
   `reshareProtocol` for single ring multiplication and length-`m` vector inner products over any
   finite ring `R` (the correctness identity `reconstruct_dotProdShare` uses commutativity), keeping
   online resharing communication at 1 ring element per party independent of vector length `m`.

## Scope

* Standalone formalization motivated by [MohasselRindal2018] and [ArakiFurukawaLindellNofOhara2016]
  rather than tied to numbered theorem statements in those papers.
* `reshareProtocol_one_private`, `mulProtocol_one_private`, and `dotProdProtocol_one_private` prove
  exact information-theoretic `PerfectSemiHonestPrivateLe 1` in `noOracleWorld` using
  `noncomputable` simulators (no PPT efficiency certificate, `#5293`).
* `mulProtocol` and `dotProdProtocol` are share-to-share protocols whose ideal functionality sums
  each party's local cross-product term; on consistent replicated inputs `fun i => partyHold x i`,
  that sum equals `reconstruct x * reconstruct y` (respectively
  `∑ j, reconstruct (x j) * reconstruct (y j)`) by `reconstruct_rss3MulLocal` and
  `reconstruct_dotProdShare`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY3.rss3ViewFunctionality`: ideal 3-party functionality dealing
  uniform replicated share pairs `partyHold z i` via `ProbComp.sampleAdditiveShares 3`.
* `Cslib.Crypto.Protocols.MPC.ABY3.singlePartySim`: generic 1-party coalition simulator.
* `Cslib.Crypto.Protocols.MPC.ABY3.reshareSchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reshareProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reshareRecv`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reshareSimView`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reshareEquiv`: self-contained 3-party resharing protocol and
  coin-space bijection.
* `Cslib.Crypto.Protocols.MPC.ABY3.mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdLocal`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol`: 3PC replicated multiplication and length-`m`
  dot-product protocol.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY3.idealJoint_eq_realJoint_of_equiv`: coin-bijection 1-privacy
  engine for 3-party `noOracleSpec` protocols.
* `Cslib.Crypto.Protocols.MPC.ABY3.eval_sampleAdditiveShares_three`,
  `Cslib.Crypto.Protocols.MPC.ABY3.eval_idealJoint_rss3ViewFunctionality`: uniform-pair form of
  3-party additive sharing and of the `rss3ViewFunctionality` ideal joint distribution.
* `Cslib.Crypto.Protocols.MPC.ABY3.reshareProtocol_one_private`,
  `Cslib.Crypto.Protocols.MPC.ABY3.mulProtocol_one_private`: exact `PerfectSemiHonestPrivateLe 1`
  simulation without trusted zero-sharing setup.
* `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_dotProdShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_one_private`: exact length-`m` dot-product
  correctness and `PerfectSemiHonestPrivateLe 1` with 1-element-per-party online resharing.

## References

* [P. Mohassel, P. Rindal, *ABY3: A Mixed Protocol Framework for Machine
  Learning*][MohasselRindal2018].
* [T. Araki, J. Furukawa, Y. Lindell, A. Nof, K. Ohara, *High-Throughput Semi-Honest Secure
  Three-Party Computation with an Honest Majority*][ArakiFurukawaLindellNofOhara2016].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY3

open Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC

/-! ### 1. 1-Party Simulation Engine for `noOracleSpec` Protocols -/

/-- Complete two shares `(p.fst, p.snd)` and a secret `s` into a 3-party replicated sharing
summing to `s`. -/
@[expose] def shareOfPair {R : Type*} [AddCommGroup R] (s : R) (p : R × R) : RSS3Share R :=
  fun i => match i with
  | 0 => p.fst
  | 1 => p.snd
  | 2 => s - p.fst - p.snd

@[simp] theorem reconstruct_shareOfPair {R : Type*} [AddCommGroup R] (s : R) (p : R × R) :
    reconstruct (shareOfPair s p) = s := by
  simp only [reconstruct, shareOfPair]
  abel

private def eraseTwoEquiv (R : Type*) :
    ((k : Finset.univ.erase (2 : Fin 3)) → R) ≃ R × R where
  toFun v := (v ⟨0, by decide⟩, v ⟨1, by decide⟩)
  invFun p k := if k.val = 0 then p.fst else p.snd
  left_inv v := by
    ext ⟨k, hk⟩
    fin_cases k
    · rfl
    · rfl
    · exact absurd hk (by decide)
  right_inv _ := rfl

/-- `ProbComp.sampleAdditiveShares 3 s` has the same distribution as `shareOfPair s` applied to
uniform `(R × R)`. -/
theorem eval_sampleAdditiveShares_three {R : Type} [AddCommGroup R] [Fintype R] (s : R) :
    ProbComp.eval (ProbComp.sampleAdditiveShares 3 s) =
      (PMF.uniformOfFintype (R × R)).map (shareOfPair s) := by
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase (2 : Fin 3)]
  relabel_uniform (eraseTwoEquiv R) with v
  funext i
  fin_cases i
  · change ProbComp.completeSharesErase (2 : Fin 3) s v 0 = v ⟨0, by decide⟩
    exact congrFun (ProbComp.restrict_erase_completeSharesErase (2 : Fin 3) s v) ⟨0, by decide⟩
  · change ProbComp.completeSharesErase (2 : Fin 3) s v 1 = v ⟨1, by decide⟩
    exact congrFun (ProbComp.restrict_erase_completeSharesErase (2 : Fin 3) s v) ⟨1, by decide⟩
  · have hsum := ProbComp.sum_completeSharesErase (2 : Fin 3) s v
    have h0 : ProbComp.completeSharesErase (2 : Fin 3) s v 0 = v ⟨0, by decide⟩ :=
      congrFun (ProbComp.restrict_erase_completeSharesErase (2 : Fin 3) s v) ⟨0, by decide⟩
    have h1 : ProbComp.completeSharesErase (2 : Fin 3) s v 1 = v ⟨1, by decide⟩ :=
      congrFun (ProbComp.restrict_erase_completeSharesErase (2 : Fin 3) s v) ⟨1, by decide⟩
    rw [Fin.sum_univ_three, h0, h1] at hsum
    change ProbComp.completeSharesErase (2 : Fin 3) s v 2 = s - v ⟨0, by decide⟩ - v ⟨1, by decide⟩
    generalize ProbComp.completeSharesErase (2 : Fin 3) s v 2 = x at hsum ⊢
    rw [← hsum]
    abel

/-- Ideal randomized 3-party functionality outputting fresh uniform replicated share pairs
`partyHold z i` of `target x` via `ProbComp.sampleAdditiveShares 3`. -/
@[expose] noncomputable def rss3ViewFunctionality {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (target : ((j : Fin 3) → In j) → R) :
    Functionality 3 In (fun _ => R × R) :=
  fun x => (fun z i => partyHold z i) <$> ProbComp.sampleAdditiveShares 3 (target x)

private theorem eval_rss3ViewFunctionality {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (target : ((j : Fin 3) → In j) → R) (x : (j : Fin 3) → In j) :
    ProbComp.eval (rss3ViewFunctionality target x) =
      (PMF.uniformOfFintype (R × R)).map
        (fun p j => partyHold (shareOfPair (target x) p) j) := by
  rw [rss3ViewFunctionality, ProbComp.eval_map, eval_sampleAdditiveShares_three, PMF.map_comp]
  rfl

/-- The ideal joint distribution of `rss3ViewFunctionality target` agrees with that of the
functionality dealing `partyHold (shareOfPair (target y) p)` from a uniform pair `p : R × R`. -/
theorem eval_idealJoint_rss3ViewFunctionality {R : Type} [AddCommGroup R] [Fintype R]
    {spec : MultiOracleSpec} {sc : Schedule 3 spec} {X In Coins : Fin 3 → Type}
    (target : ((j : Fin 3) → X j) → R) (I : Finset (Fin 3))
    (S : SetupSimulator sc X In Coins (fun _ => R × R) I) (x : (j : Fin 3) → X j) :
    ProbComp.eval (idealJoint (rss3ViewFunctionality target) I S x) =
      ProbComp.eval (idealJoint
        (fun y => (fun p j => partyHold (shareOfPair (target y) p) j) <$>
          ProbComp.uniform (R × R)) I S x) := by
  simp only [eval_idealJoint, eval_rss3ViewFunctionality, ProbComp.eval_map,
    ProbComp.eval_uniform]

/-- Cast a single-party view onto a singleton coalition `I = {i}`. -/
private def mkSingletonView {sc : Schedule 3 noOracleSpec} {In Coins : Fin 3 → Type}
    {I : Finset (Fin 3)} {i : Fin 3} (hI : I = {i}) (v : PartyView In Coins sc i) :
    (k : I) → PartyView In Coins sc k.val :=
  fun k =>
    cast (congrArg (PartyView In Coins sc) (Finset.mem_singleton.mp (hI ▸ k.property)).symm) v

/-- Generic 1-party coalition simulator for 3-party `noOracleSpec` protocols. -/
noncomputable def singlePartySim {sc : Schedule 3 noOracleSpec}
    {In Coins Out : Fin 3 → Type} (SimC : Fin 3 → Type)
    [∀ i, Fintype (SimC i)] [∀ i, Nonempty (SimC i)]
    (simView : (i : Fin 3) → In i → Out i → SimC i → PartyView In Coins sc i)
    (I : Finset (Fin 3)) : CoalitionSimulator sc In Coins Out I :=
  fun xI yI =>
    if hI : I.card = 1 then
      let i := (Finset.card_eq_one.mp hI).choose
      have hi : I = {i} := (Finset.card_eq_one.mp hI).choose_spec
      (fun s => mkSingletonView hi (simView i (xI ⟨i, hi ▸ Finset.mem_singleton_self i⟩)
        (yI ⟨i, hi ▸ Finset.mem_singleton_self i⟩) s)) <$> ProbComp.uniform (SimC i)
    else
      pure fun k => simView k.val (xI k) (yI k) (Classical.arbitrary (SimC k.val))

/-- Pointwise 1-privacy engine at input `x` for 3-party `noOracleSpec` protocols with uniform coins:
an explicit coin-space bijection `((j : Fin 3) → Coins j) ≃ IdealR × SimC i` certifies exact
equality of ideal and real joint distributions for every coalition `I` with `I.card ≤ 1`. -/
theorem idealJoint_eq_realJoint_of_equiv {sc : Schedule 3 noOracleSpec}
    {In Coins Out : Fin 3 → Type} [∀ j, Fintype (Coins j)] [∀ j, Nonempty (Coins j)]
    (proto : Protocol 3 noOracleSpec sc In Coins Out)
    (hCoins : ∀ j, proto.sampleCoins j = ProbComp.uniform (Coins j))
    {IdealR : Type} [Fintype IdealR] [Nonempty IdealR]
    (idealOut : ((j : Fin 3) → In j) → IdealR → ((j : Fin 3) → Out j))
    (SimC : Fin 3 → Type) [∀ i, Fintype (SimC i)] [∀ i, Nonempty (SimC i)]
    (simView : (i : Fin 3) → In i → Out i → SimC i → PartyView In Coins sc i)
    {x : (j : Fin 3) → In j}
    (hEquiv : ∀ i : Fin 3, ∃ e : ((j : Fin 3) → Coins j) ≃ IdealR × SimC i, ∀ r,
        protocolOutDet proto x r = idealOut x (e r).fst ∧
        protocolViewDet proto x r i = simView i (x i) (idealOut x (e r).fst i) (e r).snd)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    ProbComp.eval (idealJoint (fun y => idealOut y <$> ProbComp.uniform IdealR)
      I (singlePartySim SimC simView I) x) = proto.realJoint noOracleWorld I x := by
  have hreal : proto.realJoint noOracleWorld I x =
      (PMF.uniformOfFintype ((j : Fin 3) → Coins j)).map fun r =>
        (I.restrict (protocolViewDet proto x r), protocolOutDet proto x r) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq,
      show proto.sampleCoins = fun j => ProbComp.uniform (Coins j) from funext hCoins,
      ProbComp.eval_pi_uniform]
    simp only [stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.map_bind]
    rfl
  rw [hreal, eval_idealJoint]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
  · obtain rfl : I = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨e, he⟩ := hEquiv 0
    have hsim : ∀ y, singlePartySim SimC simView ∅ ((∅ : Finset (Fin 3)).restrict x)
        ((∅ : Finset (Fin 3)).restrict y) =
        pure (fun k : (∅ : Finset (Fin 3)) => (Finset.notMem_empty _ k.property).elim) :=
      fun _ => by
      simp only [singlePartySim, Finset.card_empty, zero_ne_one, ↓reduceDIte]
      congr 1
      funext k
      exact (Finset.notMem_empty _ k.property).elim
    simp only [hsim, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_map, PMF.bind_map]
    change (PMF.uniformOfFintype IdealR).map (fun ir =>
      (fun k : (∅ : Finset (Fin 3)) => (Finset.notMem_empty _ k.property).elim,
        idealOut x ir)) = _
    rw [← PMF.uniformOfFintype_prod_map_fst (β := SimC 0), PMF.map_comp]
    symm
    relabel_uniform e with r
    exact Prod.ext (funext fun k => (Finset.notMem_empty _ k.property).elim) (he r).1
  · set i := (Finset.card_eq_one.mp h1).choose
    have hi : I = {i} := (Finset.card_eq_one.mp h1).choose_spec
    obtain ⟨e, he⟩ := hEquiv i
    rw [show (ProbComp.eval (idealOut x <$> ProbComp.uniform IdealR)).bind
        (fun y => (ProbComp.eval (singlePartySim SimC simView I (I.restrict x) (I.restrict y))).map
          (·, y)) = (PMF.uniformOfFintype (IdealR × SimC i)).map fun p =>
          (mkSingletonView hi (simView i (x i) (idealOut x p.fst i) p.snd), idealOut x p.fst) by
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [singlePartySim, h1, ↓reduceDIte, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.bind_map, PMF.map_comp, Function.comp_def, Finset.restrict]
      rfl]
    symm
    relabel_uniform e with r
    refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) (he r).1
    obtain rfl : k = i := Finset.mem_singleton.mp (hi ▸ hk)
    exact (he r).2

/-! ### 2. Self-Contained 3-Party Resharing, Multiplication, and Dot Product -/

/-- Self-contained `noOracleSpec` resharing schedule: an input-independent zero-sharing coin
exchange (each party `j` sends its coin to `j + 2`) followed by the online round, in which each
party `j` sends **1 ring element** to `j + 2`. -/
@[expose] def reshareSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [.message 0 2 R, .message 1 0 R, .message 2 1 R, .message 0 2 R, .message 1 0 R, .message 2 1 R]

/-- Self-contained `noOracleSpec` 3-party resharing protocol from per-party local shares `loc`. -/
noncomputable def reshareProtocol {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (loc : (i : Fin 3) → In i → R) :
    Protocol 3 noOracleSpec (reshareSchedule R) In (fun _ => R) (fun _ => R × R) where
  sampleCoins _ := ProbComp.uniform R
  steps :=
    .message (sender := 0) (receiver := 2) (fun (_, c) => c) <|
    .message (sender := 1) (receiver := 0) (fun ((_, c), _) => c) <|
    .message (sender := 2) (receiver := 1) (fun (((_, c), _), _) => c) <|
    .message (sender := 0) (receiver := 2) (fun ((((x, c), _), r1), _) => loc 0 x + c - r1 rfl) <|
    .message (sender := 1) (receiver := 0)
      (fun (((((x, c), _), _), r2), _) => loc 1 x + c - r2 rfl) <|
    .message (sender := 2) (receiver := 1)
      (fun ((((((x, c), r0), _), _), _), _) => loc 2 x + c - r0 rfl) <|
    .done fun i st => match i, st with
      | 0, (((((((x, c), _), r1), _), _), z1), _) => (loc 0 x + c - r1 rfl, z1 rfl)
      | 1, (((((((x, c), _), _), r2), _), _), z2) => (loc 1 x + c - r2 rfl, z2 rfl)
      | 2, (((((((x, c), r0), _), _), z0), _), _) => (loc 2 x + c - r0 rfl, z0 rfl)

/-- Each party's coin sampler in `reshareProtocol` is `ProbComp.uniform R`. -/
@[simp] theorem sampleCoins_reshareProtocol {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (loc : (i : Fin 3) → In i → R) (i : Fin 3) :
    (reshareProtocol loc).sampleCoins i = ProbComp.uniform R := by
  rfl

/-- Received transcript of `reshareSchedule` for party `i` receiving `(cnext, znext)`. -/
@[expose] def reshareRecv {R : Type} (i : Fin 3) (cnext znext : R) :
    (reshareSchedule R).Received i :=
  match i with
  | 0 => ((fun h => nomatch h), (fun _ => cnext), (fun h => nomatch h),
      (fun h => nomatch h), (fun _ => znext), (fun h => nomatch h), ())
  | 1 => ((fun h => nomatch h), (fun h => nomatch h), (fun _ => cnext),
      (fun h => nomatch h), (fun h => nomatch h), (fun _ => znext), ())
  | 2 => ((fun _ => cnext), (fun h => nomatch h), (fun h => nomatch h),
      (fun _ => znext), (fun h => nomatch h), (fun h => nomatch h), ())

/-- Extensionality for `reshareSchedule` received transcripts on party `i`'s two incoming slots. -/
theorem reshareRecv_ext {R : Type} (i : Fin 3) {r₁ r₂ : (reshareSchedule R).Received i}
    (h1 : match i, r₁, r₂ with
      | 0, (_, a, _), (_, b, _) => a rfl = b rfl
      | 1, (_, _, a, _), (_, _, b, _) => a rfl = b rfl
      | 2, (a, _), (b, _) => a rfl = b rfl)
    (h2 : match i, r₁, r₂ with
      | 0, (_, _, _, _, a, _), (_, _, _, _, b, _) => a rfl = b rfl
      | 1, (_, _, _, _, _, a, _), (_, _, _, _, _, b, _) => a rfl = b rfl
      | 2, (_, _, _, a, _), (_, _, _, b, _) => a rfl = b rfl) : r₁ = r₂ := by
  fin_cases i
  · rcases r₁ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    rcases r₂ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    exact Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl
  · rcases r₁ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    rcases r₂ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    exact Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) rfl
  · rcases r₁ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    rcases r₂ with ⟨_, _, _, _, _, _, ⟨⟩⟩
    exact Prod.ext (Round.received_message_ext fun _ => h1) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => h2) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl

/-- The 1-party simulator view function for `reshareProtocol`. -/
@[expose] def reshareSimView {R : Type} [AddCommGroup R] {In : Fin 3 → Type}
    (loc : (i : Fin 3) → In i → R) (i : Fin 3) (xi : In i) (yi : R × R) (ci : R) :
    PartyView In (fun _ => R) (reshareSchedule R) i :=
  ⟨xi, ci, reshareRecv i (loc i xi + ci - yi.fst) yi.snd⟩

/-- Coin-space bijection for 3-party correlated zero-sharing over any `AddCommGroup R`: maps
`(c 0, c 1, c 2)` to `((loc 0 + c 0 - c 1, loc 1 + c 1 - c 2), c i)`. -/
@[expose] def reshareEquiv {R : Type*} [AddCommGroup R] (loc : Fin 3 → R) (i : Fin 3) :
    (Fin 3 → R) ≃ (R × R) × R where
  toFun c := ((loc 0 + c 0 - c 1, loc 1 + c 1 - c 2), c i)
  invFun p :=
    let z := shareOfPair (loc 0 + loc 1 + loc 2) p.fst
    match i with
    | 0 => fun j => match j with
        | 0 => p.snd
        | 1 => loc 0 + p.snd - z 0
        | 2 => loc 1 + (loc 0 + p.snd - z 0) - z 1
    | 1 => fun j => match j with
        | 0 => loc 2 + (loc 1 + p.snd - z 1) - z 2
        | 1 => p.snd
        | 2 => loc 1 + p.snd - z 1
    | 2 => fun j => match j with
        | 0 => loc 2 + p.snd - z 2
        | 1 => loc 0 + (loc 2 + p.snd - z 2) - z 0
        | 2 => p.snd
  left_inv c := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [shareOfPair]
    all_goals abel
  right_inv := fun ⟨⟨_, _⟩, _⟩ => by
    fin_cases i <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [shareOfPair]
    all_goals abel

private theorem reshareEquiv_apply {R : Type*} [AddCommGroup R] (loc : Fin 3 → R) (i : Fin 3)
    (c : Fin 3 → R) :
    reshareEquiv loc i c = ((loc 0 + c 0 - c 1, loc 1 + c 1 - c 2), c i) := rfl

/-- **Exact 1-party semi-honest privacy (`PerfectSemiHonestPrivateLe 1`) of `reshareProtocol`**
in `noOracleWorld`, without trusted zero-sharing setup. -/
theorem reshareProtocol_one_private {R : Type} [AddCommGroup R] [Fintype R] {In : Fin 3 → Type}
    (loc : (i : Fin 3) → In i → R) :
    PerfectSemiHonestPrivateLe 1 (reshareProtocol loc) noOracleWorld
      (rss3ViewFunctionality fun x => loc 0 (x 0) + loc 1 (x 1) + loc 2 (x 2))
      (singlePartySim (fun _ => R) (reshareSimView loc)) := fun I hI x => by
  rw [eval_idealJoint_rss3ViewFunctionality]
  refine idealJoint_eq_realJoint_of_equiv (reshareProtocol loc) (fun _ => rfl)
    (fun y p j => partyHold (shareOfPair (loc 0 (y 0) + loc 1 (y 1) + loc 2 (y 2)) p) j)
    (fun _ => R) (reshareSimView loc) (fun i =>
      ⟨reshareEquiv (fun j => loc j (x j)) i, fun c => ⟨?_, ?_⟩⟩) I hI
  · ext j
    · fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
        reshareProtocol, stepsExecDet, Steps.outputAt, reshareEquiv_apply, partyHold, shareOfPair]
      abel
    · fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
        reshareProtocol, stepsExecDet, Steps.outputAt, reshareEquiv_apply, partyHold, shareOfPair]
      abel
  · refine PartyView.ext rfl rfl (reshareRecv_ext i ?_ ?_)
    · fin_cases i <;> simp [protocolViewDet, reshareProtocol, stepsExecDet, reshareSimView,
        reshareRecv, reshareEquiv_apply, partyHold, shareOfPair]
      abel
    · fin_cases i <;> simp [protocolViewDet, reshareProtocol, stepsExecDet, reshareSimView,
        reshareRecv, reshareEquiv_apply, partyHold, shareOfPair]
      abel

/-- Self-contained `noOracleSpec` 3PC replicated multiplication protocol (no trusted setup). -/
@[expose] noncomputable def mulProtocol (R : Type) [Ring R] [Fintype R] :
    Protocol 3 noOracleSpec (reshareSchedule R)
      (fun _ => (R × R) × (R × R)) (fun _ => R) (fun _ => R × R) :=
  reshareProtocol fun _ p => rss3MulLocalOfHold p.fst p.snd 0

/-- **1-Privacy of self-contained 3PC multiplication** (`PerfectSemiHonestPrivateLe 1`). -/
theorem mulProtocol_one_private (R : Type) [Ring R] [Fintype R] :
    PerfectSemiHonestPrivateLe 1 (mulProtocol R) noOracleWorld
      (rss3ViewFunctionality fun inp =>
        rss3MulLocalOfHold (inp 0).fst (inp 0).snd 0 +
        rss3MulLocalOfHold (inp 1).fst (inp 1).snd 0 +
        rss3MulLocalOfHold (inp 2).fst (inp 2).snd 0)
      (singlePartySim (fun _ => R)
        (reshareSimView fun _ p => rss3MulLocalOfHold p.fst p.snd 0)) :=
  reshareProtocol_one_private _

/-- Local dot-product term computed by party `i` for length-`m` vectors of replicated share pairs.
-/
@[expose] def dotProdLocal {m : ℕ} {R : Type*} [Ring R]
    (vx vy : Fin m → R × R) : R :=
  ∑ j : Fin m, rss3MulLocalOfHold (vx j) (vy j) 0

/-- ABY3 length-`m` vector dot-product sharing with a single correlated zero-sharing
`α : RSS3Share R`. Online resharing communicates **1 single ring element per party**, independent
of `m`. -/
@[expose] def dotProdShare {m : ℕ} {R : Type*} [Ring R]
    (x y : Fin m → RSS3Share R) (α : RSS3Share R) : RSS3Share R :=
  fun i => dotProdLocal (fun j => partyHold (x j) i) (fun j => partyHold (y j) i) + α i

/-- **ABY3 Dot-Product Correctness:** when `reconstruct α = 0`, `dotProdShare x y α` reconstructs
to `∑ j, reconstruct (x j) * reconstruct (y j)`. -/
theorem reconstruct_dotProdShare {m : ℕ} {R : Type*} [CommRing R]
    (x y : Fin m → RSS3Share R) (α : RSS3Share R) (hα : reconstruct α = 0) :
    reconstruct (dotProdShare x y α) = ∑ j : Fin m, reconstruct (x j) * reconstruct (y j) := by
  have hsum :
      dotProdLocal (fun j => partyHold (x j) 0) (fun j => partyHold (y j) 0) +
      dotProdLocal (fun j => partyHold (x j) 1) (fun j => partyHold (y j) 1) +
      dotProdLocal (fun j => partyHold (x j) 2) (fun j => partyHold (y j) 2) =
      ∑ j : Fin m, reconstruct (x j) * reconstruct (y j) := by
    simp only [dotProdLocal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [reconstruct, rss3MulLocal, Pi.zero_apply] using
      reconstruct_rss3MulLocal (x := x j) (y := y j) (α := 0) (by simp)
  rw [show reconstruct (dotProdShare x y α) =
      (dotProdLocal (fun j => partyHold (x j) 0) (fun j => partyHold (y j) 0) +
        dotProdLocal (fun j => partyHold (x j) 1) (fun j => partyHold (y j) 1) +
        dotProdLocal (fun j => partyHold (x j) 2) (fun j => partyHold (y j) 2)) +
        reconstruct α by simp only [reconstruct, dotProdShare]; abel,
    hsum, hα, add_zero]

/-- Self-contained `noOracleSpec` 3PC protocol for length-`m` dot product (1 online element/party,
independent of `m`). -/
@[expose] noncomputable def dotProdProtocol (m : ℕ) (R : Type) [Ring R] [Fintype R] :
    Protocol 3 noOracleSpec (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) :=
  reshareProtocol fun _ p => dotProdLocal p.fst p.snd

/-- **ABY3 Dot-Product 1-Privacy** (`PerfectSemiHonestPrivateLe 1`, independent of `m`). -/
theorem dotProdProtocol_one_private (m : ℕ) (R : Type) [Ring R] [Fintype R] :
    PerfectSemiHonestPrivateLe 1 (dotProdProtocol m R) noOracleWorld
      (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
      (singlePartySim (fun _ => R)
        (reshareSimView fun _ p => dotProdLocal p.fst p.snd)) :=
  reshareProtocol_one_private _

end Cslib.Crypto.Protocols.MPC.ABY3
