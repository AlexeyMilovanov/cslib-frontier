/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.ICSignature

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Cut-and-Choose Verification of Information-Checking Check Vectors

The information-checking protocol of [RabinBenOr1989] has a dealer `D`, an intermediary `INT` and
a receiver `R`. In its *verification of check vectors* (section "The Information Checking
Protocol", subsection "Verification of Check Vectors", p. 76) the dealer hands `INT` the value `s`
with `2 * k` masks `y i` and hands `R` the `2 * k` check vectors `(b i, c i)`. `INT` picks `k` of
the `2 * k` indices at random, `R` reveals those check vectors, and `INT` concludes that `R` will
accept `s` exactly when all `k` revealed vectors satisfy `s + y i * b i = c i`. Later `R` accepts
a value handed over by `INT` when at least one of the `k` unrevealed check vectors satisfies the
equation.

This module formalizes that procedure and its two guarantees (properties 1 and 2 of the
information-checking protocol, p. 75). They are steps toward the weak secret-sharing theorem of
[RabinBenOr1989] (#10426), not that theorem.

1. **Cut-and-choose detection (`eval_cutChooseFooledGame_eq`)**, after Lemma 2 (p. 76): for
   arbitrary, possibly inconsistent, dealer data, `INT` is satisfied although `R` will reject
   exactly when the revealed set is the set of consistent indices, which happens with probability
   `1 / (2 * k).choose k` when exactly `k` indices are consistent and never otherwise.
2. **Unforgeability of the unrevealed check vectors (`eval_cutChooseForgeGame_le`)**: with an
   honest dealer, a cheating `INT` that chooses the revealed set and sees the revealed check
   vectors makes `R` accept a value other than `s` with probability at most `k / (|F| - 1)`. The
   source proves the single-check-vector bound `1 / (p - 1)` (Lemma 1, pp. 75–76) and does not
   restate it for the acceptance rule on `k` unrevealed vectors; the union bound over those `k`
   vectors is our analysis.

## Mapping to the source

* `INT`'s data `(s, y 1), …, (s, y (2 * k))` is a `BatchSignature F (2 * k)` and `R`'s check
  vectors are a function `Fin (2 * k) → CheckVec F`; neither is assumed to come from an honest
  dealer.
* The source's `k` distinct random indices are a uniformly random `k`-element subset
  (`CutChoose.Challenge k`); only the set of revealed indices matters to either party.
* The source works over `ZMod p` for a large prime `p`. The definitions and the counting argument
  need only `+`, `*` and decidable equality; the unforgeability bound holds over any finite field.
* A cheating `INT` is a pair of functions (`CutChoose.Forger`): it has no efficiency bound, so a
  randomized strategy does no better than its best deterministic one.

## Scope

`R` is honest here: it reveals the check vectors it holds. The broadcast-based modified
verification of the weak secret-sharing protocol and that protocol itself are not formalized in
this module (#10426).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.Challenge`: the `k`-element sets of revealed
  indices among `2 * k`.
* `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.IntAccepts`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.RecvAccepts`: `INT`'s conclusion from the
  revealed check vectors and `R`'s acceptance rule on the unrevealed ones.
* `Cslib.Crypto.Protocols.MPC.ICSignature.cutChooseFooledGame`: the experiment that draws the
  challenge and reports whether `INT` is satisfied although `R` will reject.
* `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.revealed`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.Forger`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.cutChooseForgeGame`: the revealed check vectors, a
  cheating intermediary, and the forging experiment with an honest dealer.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.accepts_of_batchVerify`: with consistent dealer
  data and `0 < k`, `INT` is satisfied and `R` accepts for every challenge.
* `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.intAccepts_and_not_recvAccepts_iff`: `INT` is
  satisfied although `R` rejects exactly when the revealed set is the set of consistent indices.
* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_cutChooseFooledGame_eq`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.CutChoose.toOuterMeasure_fooled_le`: the exact
  probability of that event, and the bound `1 / (2 * k).choose k` on the uniform challenge set.
* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_cutChooseForgeGame_le`: a cheating intermediary
  makes the receiver accept a wrong value with probability at most `k / (|F| - 1)`.

## References

* [T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*][RabinBenOr1989], STOC 1989, pp. 73–85: properties 1 and 2 of the information-checking
  protocol (p. 75), Lemma 1 (pp. 75–76), "Verification of Check Vectors" and Lemma 2 (p. 76).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICSignature

open Cslib.Probability
open scoped ENNReal

namespace CutChoose

/-- A cut-and-choose challenge: the set of `k` indices, among the `2 * k` check vectors, that the
intermediary asks the receiver to reveal. -/
abbrev Challenge (k : ℕ) : Type := {D : Finset (Fin (2 * k)) // D.card = k}

instance (k : ℕ) : Nonempty (Challenge k) :=
  let ⟨D, _, hD⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * k)))) (n := k)
    ((Nat.le_mul_of_pos_left k two_pos).trans (Finset.card_fin (2 * k)).ge)
  ⟨⟨D, hD⟩⟩

variable {F : Type} [Add F] [Mul F] {k : ℕ}

/-- The intermediary's conclusion that the receiver will accept: every revealed check vector
(index in `D`) satisfies the verification equation for the intermediary's value and mask. -/
@[expose] def IntAccepts (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : Prop :=
  ∀ i ∈ D, (checks i).Verify ⟨sig.val, sig.masks i⟩

/-- The receiver's acceptance rule: some unrevealed check vector (index outside `D`) satisfies
the verification equation for the value and mask handed over by the intermediary. -/
@[expose] def RecvAccepts (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : Prop :=
  ∃ i, i ∉ D ∧ (checks i).Verify ⟨sig.val, sig.masks i⟩

instance [DecidableEq F] (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : Decidable (IntAccepts sig checks D) :=
  inferInstanceAs (Decidable (∀ i ∈ D, (checks i).Verify ⟨sig.val, sig.masks i⟩))

instance [DecidableEq F] (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : Decidable (RecvAccepts sig checks D) :=
  inferInstanceAs (Decidable (∃ i, i ∉ D ∧ (checks i).Verify ⟨sig.val, sig.masks i⟩))

/-- With consistent dealer data and `0 < k`, the intermediary is satisfied and the receiver
accepts, whichever `k` check vectors are revealed. -/
theorem accepts_of_batchVerify (hk : 0 < k) {sig : BatchSignature F (2 * k)}
    {checks : Fin (2 * k) → CheckVec F} (h : BatchVerify sig checks) (D : Challenge k) :
    IntAccepts sig checks D ∧ RecvAccepts sig checks D := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := D.val) (t := Finset.univ) (by simp [D.property, hk])
  exact ⟨fun i _ => h i, i, hi, h i⟩

/-- The intermediary is satisfied although the receiver rejects exactly when the revealed set `D`
is the set of indices whose check vector satisfies the verification equation. -/
theorem intAccepts_and_not_recvAccepts_iff [DecidableEq F] (sig : BatchSignature F (2 * k))
    (checks : Fin (2 * k) → CheckVec F) (D : Finset (Fin (2 * k))) :
    IntAccepts sig checks D ∧ ¬ RecvAccepts sig checks D ↔
      D = Finset.univ.filter fun i => (checks i).Verify ⟨sig.val, sig.masks i⟩ := by
  constructor
  · rintro ⟨hint, hrecv⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hint i, fun hi => by_contra fun hD => hrecv ⟨i, hD, hi⟩⟩
  · rintro rfl
    refine ⟨fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rintro ⟨i, hD, hi⟩
    exact hD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The check vectors that the receiver reveals for the challenge set `D`: `some` on `D` and
`none` elsewhere. -/
@[expose] def revealed {F : Type} {k : ℕ} (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : Fin (2 * k) → Option (CheckVec F) :=
  fun i => if i ∈ D then some (checks i) else none

/-- A cheating intermediary in the cut-and-choose verification: it chooses the set of revealed
check vectors from its own data, and then chooses the value and masks that it hands to the
receiver from its own data and the revealed check vectors. -/
structure Forger (F : Type) (k : ℕ) where
  /-- The challenge set, chosen from the intermediary's value and masks. -/
  challenge : BatchSignature F (2 * k) → Challenge k
  /-- The value and masks handed to the receiver, chosen from the intermediary's data and the
  revealed check vectors. -/
  forge : BatchSignature F (2 * k) → (Fin (2 * k) → Option (CheckVec F)) → BatchSignature F (2 * k)

end CutChoose

/-- The cut-and-choose verification experiment for dealer data `(sig, checks)`: the intermediary
draws a uniformly random set `D` of `k` of the `2 * k` indices, and the experiment returns `true`
when the intermediary is satisfied by the revealed check vectors although the receiver will
reject on the unrevealed ones. -/
@[expose] noncomputable def cutChooseFooledGame {F : Type} [Add F] [Mul F] [DecidableEq F] {k : ℕ}
    (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F) : ProbComp Bool := do
  let D ← $ᵗ (CutChoose.Challenge k)
  return decide (CutChoose.IntAccepts sig checks D ∧ ¬ CutChoose.RecvAccepts sig checks D)

/-- **Cut-and-choose detection**, after Lemma 2 of [RabinBenOr1989] (p. 76); a step toward the
weak secret-sharing theorem there (#10426), not that theorem. For arbitrary dealer data, the
intermediary is satisfied although the receiver will reject with probability
`1 / (2 * k).choose k` when exactly `k` of the `2 * k` check vectors satisfy the verification
equation, and with probability `0` otherwise. In particular the probability is at most
`1 / (2 * k).choose k`. -/
theorem eval_cutChooseFooledGame_eq {F : Type} [Add F] [Mul F] [DecidableEq F] {k : ℕ}
    (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F) :
    (ProbComp.eval (cutChooseFooledGame sig checks)) true =
      if (Finset.univ.filter fun i => (checks i).Verify ⟨sig.val, sig.masks i⟩).card = k then
        ((2 * k).choose k : ℝ≥0∞)⁻¹
      else 0 := by
  have hiff : ∀ D : CutChoose.Challenge k,
      decide (CutChoose.IntAccepts sig checks D ∧ ¬ CutChoose.RecvAccepts sig checks D) =
        decide ((Finset.univ.filter fun i => (checks i).Verify ⟨sig.val, sig.masks i⟩) = D.val) :=
    fun D => decide_eq_decide.mpr
      ((CutChoose.intAccepts_and_not_recvAccepts_iff sig checks D.val).trans eq_comm)
  simp only [cutChooseFooledGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    hiff]
  split_ifs with hcard
  · have hpt : ∀ D : CutChoose.Challenge k,
        decide ((Finset.univ.filter fun i => (checks i).Verify ⟨sig.val, sig.masks i⟩) = D.val) =
          decide ((⟨_, hcard⟩ : CutChoose.Challenge k) = D) :=
      fun D => decide_eq_decide.mpr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [hpt, PMF.uniformOfFintype_bind_decide_eq_apply_true, Fintype.card_finset_len,
      Fintype.card_fin]
  · have hfalse : ∀ D : CutChoose.Challenge k,
        decide ((Finset.univ.filter fun i => (checks i).Verify ⟨sig.val, sig.masks i⟩) = D.val) =
          false :=
      fun D => decide_eq_false fun h => hcard (h ▸ D.property)
    simp only [hfalse, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

/-- Outer-measure form of `eval_cutChooseFooledGame_eq`, after Lemma 2 of [RabinBenOr1989] (p. 76);
a step toward the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that theorem. Over
uniformly random challenge sets, the intermediary is satisfied although the receiver will reject
with probability at most `1 / (2 * k).choose k`. -/
theorem CutChoose.toOuterMeasure_fooled_le {F : Type} [Add F] [Mul F] {k : ℕ}
    (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F) :
    (PMF.uniformOfFintype (CutChoose.Challenge k)).toOuterMeasure
        {D | CutChoose.IntAccepts sig checks D.val ∧ ¬ CutChoose.RecvAccepts sig checks D.val} ≤
      ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  classical
  have h := eval_cutChooseFooledGame_eq sig checks
  simp only [cutChooseFooledGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_pure_decide_apply_true] at h
  rw [h]
  split_ifs
  exacts [le_rfl, zero_le]

/-- The forging experiment against the cut-and-choose verification with an honest dealer: the
dealer generates `2 * k` check vectors for `s` (`icBatchGen`), the cheating intermediary `adv`
chooses the revealed set, sees the revealed check vectors and hands a value and masks to the
receiver, and the experiment returns `true` when that value differs from `s` and the receiver
accepts it on some unrevealed check vector. -/
@[expose] noncomputable def cutChooseForgeGame {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : F) (adv : CutChoose.Forger F k) : ProbComp Bool := do
  let (sig, checks) ← icBatchGen F (2 * k) s
  let D := adv.challenge sig
  let sig' := adv.forge sig (CutChoose.revealed checks D.val)
  return decide (sig'.val ≠ sig.val ∧ CutChoose.RecvAccepts sig' checks D.val)

/-- **Unforgeability of the unrevealed check vectors**, a step toward the weak secret-sharing
theorem of [RabinBenOr1989] (#10426), not that theorem; after Lemma 1 there (pp. 75–76), which
bounds a single check vector. With an honest dealer, every cheating intermediary makes the
receiver accept a value other than `s` with probability at most `k / (|F| - 1)`: each of the `k`
unrevealed keys is uniform on `Fˣ` given the intermediary's view and accepts a fixed wrong value
for at most one key. -/
theorem eval_cutChooseForgeGame_le {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (s : F) (adv : CutChoose.Forger F k) :
    (ProbComp.eval (cutChooseForgeGame s adv)) true ≤
      (k : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [cutChooseForgeGame, icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun masks _ => ?_
  rw [PMF.bind_pure_decide_apply_true]
  let D := adv.challenge ⟨s, masks⟩
  let checksOf (b : Fin (2 * k) → Fˣ) : Fin (2 * k) → CheckVec F :=
    fun j => ⟨(b j : F), s + masks j * (b j : F)⟩
  let forged (b : Fin (2 * k) → Fˣ) : BatchSignature F (2 * k) :=
    adv.forge ⟨s, masks⟩ (CutChoose.revealed (checksOf b) D.val)
  let bad (i : Fin (2 * k)) : Set (Fin (2 * k) → Fˣ) :=
    {b | (forged b).val ≠ s ∧ (checksOf b i).Verify ⟨(forged b).val, (forged b).masks i⟩}
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono fun b hb => ?_).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin (2 * k) → Fˣ)).toOuterMeasure) D.valᶜ bad).trans
      ((Finset.sum_le_card_nsmul _ _ (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹)
        fun i hi => ?_).trans ?_))
  · obtain ⟨hne, i, hiD, hv⟩ := hb
    exact Set.mem_biUnion (x := i) (Finset.mem_compl.mpr hiD) ⟨hne, hv⟩
  · have hiD : i ∉ D.val := Finset.mem_compl.mp hi
    refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update i (bad i) fun b => ?_
    refine (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton ?_).trans_eq
      (by rw [Fintype.card_units])
    have hforged (u : Fˣ) : forged (Function.update b i u) = forged b := by
      refine congrArg (adv.forge ⟨s, masks⟩) (funext fun j => ?_)
      by_cases hj : j ∈ D.val
      · have hji : j ≠ i := fun h => hiD (h ▸ hj)
        simp only [CutChoose.revealed, hj, ↓reduceIte, checksOf, Function.update_of_ne hji]
      · simp only [CutChoose.revealed, hj, ↓reduceIte]
    intro u₁ hu₁ u₂ hu₂
    simp only [Set.mem_ofPred_eq, bad, hforged, checksOf, Function.update_self] at hu₁ hu₂
    exact verify_forge_subsingleton ⟨s, masks i⟩ ⟨(forged b).val, (forged b).masks i⟩
      hu₁.1 hu₁.2 hu₂.2
  · rw [nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, D.property,
      show 2 * k - k = k by omega]

end Cslib.Crypto.Protocols.MPC.ICSignature
