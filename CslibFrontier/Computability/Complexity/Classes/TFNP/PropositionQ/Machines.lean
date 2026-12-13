/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Reduction.Levin
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.TFNP.SearchToDecision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# Q and Q′ for pairs of NP machines

Characterizations of Propositions Q and Q′ (`Cslib.Complexity.PropositionQ`,
`Cslib.Complexity.PropositionQ'`) by translations between the accepting computations of NP
machines [FennerFortnowNaikRogers2003], relative to every oracle language `A`. An NP machine is a
verifier `V` with certificates of length `p`, and its accepting computations on `x` are the
certificates `c` with `verifierSearch encBits p V x c`.

* Q holds exactly when, for NP machines `M` and `N` with `L(M) ⊆ L(N)`, an accepting computation of
  `M` on `x` is translated in polynomial time into one of `N` on `x`
  (`Cslib.Complexity.propositionQ_iff_translate`, Theorem 1, (1) ⇔ (7)).
* Q holds exactly when, for every problem `L` in `P` and every NP machine accepting `L`, an
  accepting computation on members of `L` is computable in polynomial time
  (`Cslib.Complexity.propositionQ_iff_P`, Theorem 1, (1) ⇔ (8)).
* Q′ holds exactly when the translation of the first item can be done for the first bit
  (`Cslib.Complexity.propositionQ'_iff_translate`, Theorem 3, (1) ⇔ (6)).
* Q holds exactly when every Karp reduction between NP relations is the instance map of a Levin
  reduction (`Cslib.Complexity.LevinReduction`), with polynomial-time maps of witnesses in both
  directions (`Cslib.Complexity.propositionQ_iff_levin`, Corollary 2), for Q relative to an oracle
  in `P`. The source's Levin reductions have only the forward witness map; that form is
  `Cslib.Complexity.propositionQ_iff_forwardWitness`.
* If `P = NP`, then Q holds relative to every oracle in `P`, in particular without an oracle
  (`Cslib.Complexity.propositionQ_of_NP_subset_P`, Proposition 9 (iii)): search reduces to
  decision (`Cslib.Complexity.FNP_subset_FPSearch_of_NP_subset_P`).

A pair `(x, c)` is presented to a solver for instances in `List Bool` as the word
`encProd encBits encBits (x, c) = delimit x ++ c`, which `undelimit` and `dropDelimited` take
apart.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.propositionQ_iff_translate`, `Cslib.Complexity.propositionQ_iff_P`,
  `Cslib.Complexity.propositionQ'_iff_translate`.
* `Cslib.Complexity.propositionQ_iff_forwardWitness`, `Cslib.Complexity.propositionQ_iff_levin`,
  `Cslib.Complexity.propositionQ_of_NP_subset_P`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Set (List Bool)}

/-- The word of a pair is computed in polynomial time from the pair. -/
private theorem computableInPolyTime_encPair :
    ComputableInPolyTime (fun xc : List Bool × List Bool => delimit xc.1 ++ xc.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- The NP machine that accepts every input with the empty certificate. -/
private theorem verifierSearch_trivial (x : List Bool) :
    verifierSearch encBits 0 (fun _ => true) x [] := ⟨by simp, rfl⟩

/-- For machines `M` and `N` with `L(M) ⊆ L(N)`, the relation between words `delimit x ++ c` and
certificates `d` of `N` on `x` of the right length that are accepted when `c` is accepted by `M`
is a total search problem in `TFNP` relative to `A`. -/
private theorem translate_mem_TFNPWithOracle {pM pN : Polynomial ℕ}
    {VM VN : List Bool × List Bool → Bool}
    (hVM : ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool)
    (hVN : ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool)
    (hMN : ∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) :
    (fun y d => d.length = pN.eval (undelimit y).length ∧
      (verifierSearch encBits pM VM (undelimit y) (dropDelimited y) →
        VN (undelimit y, d) = true)) ∈ TFNPWithOracle A encBits := by
  refine ⟨mem_FNPWithOracle.2
      ⟨⟨pN, fun y d h => h.1.le.trans (pN.eval_mono (Encoding.length_undelimit_le y))⟩,
    fun yd => decide (yd.2.length = pN.eval (undelimit yd.1).length) &&
      (!(decide ((dropDelimited yd.1).length = pM.eval (undelimit yd.1).length) &&
        VM (undelimit yd.1, dropDelimited yd.1)) || VN (undelimit yd.1, yd.2)), ?_,
    fun y d => ?_⟩, fun y => ?_⟩
  · exact ((hVM.preprocess (input := encProd encBits encBits)
      (g := fun yd : List Bool × List Bool => (undelimit yd.1, dropDelimited yd.1))
      (by fun_prop)).prod (hVN.preprocess (input := encProd encBits encBits)
      (g := fun yd : List Bool × List Bool => (undelimit yd.1, yd.2)) (by fun_prop))).map_with
      (output := encBool) (g := fun yd bb =>
        decide (yd.2.length = pN.eval (undelimit yd.1).length) &&
          (!(decide ((dropDelimited yd.1).length = pM.eval (undelimit yd.1).length) && bb.1) ||
            bb.2)) (by fun_prop)
  · simp only [verifierSearch, encBits_apply, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hM : (dropDelimited y).length = pM.eval (undelimit y).length ∧
          VM (undelimit y, dropDelimited y) = true
      · exact .inr (h2 hM)
      · rw [not_and_or, Bool.not_eq_true] at hM
        exact .inl hM
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hM => ?_⟩
      rcases h2 with h2 | h2
      · rcases h2 with h2 | h2
        · exact absurd hM.1 h2
        · simp [hM.2] at h2
      · exact h2
  · by_cases hM : verifierSearch encBits pM VM (undelimit y) (dropDelimited y)
    · obtain ⟨d, hd⟩ := hMN _ _ hM
      exact ⟨d, hd.1, fun _ => hd.2⟩
    · exact ⟨List.replicate (pN.eval (undelimit y).length) false, by simp, fun h => absurd h hM⟩

/-- **Q holds exactly when accepting computations translate between NP machines**, relative to
every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (7)): for NP machines
`M` and `N` with `L(M) ⊆ L(N)`, some function computable in polynomial time maps every accepting
computation `c` of `M` on `x`, together with `x`, to an accepting computation of `N` on `x`. -/
theorem propositionQ_iff_translate :
    PropositionQ A ↔ ∀ (pM pN : Polynomial ℕ) (VM VN : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool →
      ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool →
      (∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) →
        ∃ f : List Bool × List Bool → List Bool,
          ComputableInPolyTimeWithOracle A f (encProd encBits encBits) encBits ∧
            ∀ x c, verifierSearch encBits pM VM x c →
              verifierSearch encBits pN VN x (f (x, c)) := by
  constructor
  · intro hQ pM pN VM VN hVM hVN hMN
    have hT := translate_mem_TFNPWithOracle hVM hVN hMN
    obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
    refine ⟨fun xc => g (delimit xc.1 ++ xc.2),
      hg.preprocess computableInPolyTime_encPair, fun x c hc => ?_⟩
    have := hgR (delimit x ++ c)
    simp only [undelimit_delimit_append, dropDelimited_delimit_append] at this
    exact ⟨this.1, this.2 hc⟩
  · intro h
    refine propositionQ_iff_verifier.2 fun pN VN hVN hVu => ?_
    obtain ⟨f, hf, hfN⟩ := h 0 pN (fun _ => true) VN
      ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle A) hVN
      fun x _ _ => hVu x
    exact ⟨fun x => f (x, []), hf.preprocess (by fun_prop),
      fun x => hfN x [] (verifierSearch_trivial x)⟩

/-- **Q holds exactly when NP machines for problems in `P` have accepting computations computable in
polynomial time**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1,
(1) ⇔ (8)). -/
theorem propositionQ_iff_P :
    PropositionQ A ↔ ∀ L ∈ PWithOracle A encBits, ∀ (p : Polynomial ℕ)
      (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool →
      (∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = p.eval (encBits a).length ∧ V (a, w) = true) →
        ∃ f : List Bool → List Bool, ComputableInPolyTimeWithOracle A f encBits encBits ∧
          ∀ x ∈ L, verifierSearch encBits p V x (f x) := by
  constructor
  · rintro hQ L ⟨dL, hdL, hL⟩ p V hV hVL
    -- The decider of `L` is an NP machine with empty certificates.
    obtain ⟨f, hf, hfV⟩ := propositionQ_iff_translate.1 hQ 0 p (fun xc => dL xc.1) V
      (hdL.preprocess (by fun_prop)) hV fun x _ hc => (hVL x).1 ((hL x).2 hc.2)
    exact ⟨fun x => f (x, []), hf.preprocess (by fun_prop),
      fun x hx => hfV x [] ⟨by simp, (hL x).1 hx⟩⟩
  · intro h
    refine propositionQ_iff_verifier.2 fun p V hV hVu => ?_
    obtain ⟨f, hf, hfV⟩ := h Set.univ
      ⟨fun _ => true, (ComputableInPolyTime.const true).computableInPolyTimeWithOracle A,
        fun _ => by simp⟩ p V hV fun x => ⟨fun _ => hVu x, fun _ => trivial⟩
    exact ⟨f, hf, fun x => hfV x trivial⟩

/-- **Q′ holds exactly when the first bit of an accepting computation translates between NP
machines**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔
(6)): for NP machines `M` and `N` with `L(M) ⊆ L(N)`, some function computable in polynomial time
maps every accepting computation `c` of `M` on `x`, together with `x`, to the first bit of an
accepting computation of `N` on `x`. -/
theorem propositionQ'_iff_translate :
    PropositionQ' A ↔ ∀ (pM pN : Polynomial ℕ) (VM VN : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool →
      ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool →
      (∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) →
        ∃ f : List Bool × List Bool → List Bool,
          ComputableInPolyTimeWithOracle A f (encProd encBits encBits) encBits ∧
            ∀ x c, verifierSearch encBits pM VM x c →
              ∃ d, verifierSearch encBits pN VN x d ∧ d.take 1 = f (x, c) := by
  constructor
  · intro hQ pM pN VM VN hVM hVN hMN
    obtain ⟨g, hg, hgR⟩ := propositionQ'_iff_TFNP.1 hQ _
      (translate_mem_TFNPWithOracle hVM hVN hMN)
    refine ⟨fun xc => g (delimit xc.1 ++ xc.2),
      hg.preprocess computableInPolyTime_encPair, fun x c hc => ?_⟩
    obtain ⟨d, hd, hdg⟩ := hgR (delimit x ++ c)
    simp only [undelimit_delimit_append, dropDelimited_delimit_append] at hd
    exact ⟨d, ⟨hd.1, hd.2 hc⟩, hdg⟩
  · intro h
    refine propositionQ'_iff_verifier.2 fun pN VN hVN hVu => ?_
    obtain ⟨f, hf, hfN⟩ := h 0 pN (fun _ => true) VN
      ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle A) hVN
      fun x _ _ => hVu x
    exact ⟨fun x => f (x, []), hf.preprocess (by fun_prop),
      fun x => hfN x [] (verifierSearch_trivial x)⟩

/-- **If `P = NP`, then Q holds** relative to every oracle in `P`, in particular without an oracle
([FennerFortnowNaikRogers2003], 1995 version, Proposition 9 (iii)). An oracle in `P` adds nothing to
polynomial time, and search reduces to decision. -/
theorem propositionQ_of_NP_subset_P (h : ∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ P enc)
    (hA : A ∈ P encBits) : PropositionQ A := by
  refine propositionQ_iff_TFNP_subset_FPSearch.2 fun R ⟨⟨hp, V, hV, hRV⟩, htot⟩ => ?_
  have hR : R ∈ FNP encBits := ⟨hp, V, hV.computableInPolyTime hA, hRV⟩
  obtain ⟨-, f, hf, hsolve⟩ := FNP_subset_FPSearch_of_NP_subset_P (h _) hR
  exact ⟨⟨hp, V, hV, hRV⟩, f, hf.computableInPolyTimeWithOracle A, hsolve⟩

/-- **Q holds exactly when Karp reductions are Levin reductions** ([FennerFortnowNaikRogers2003],
1995 version, Corollary 2), for Q relative to an oracle in `P`, in particular without an oracle:
for NP relations `R` and `S`, every polynomial-time many-one reduction `f` of the language of `R`
to that of `S` is the instance map of a Levin reduction (`Cslib.Complexity.LevinReduction`). The
source's Eq. (1) (p. 4) asks only for the forward witness map, taking witnesses of `x` for `R` to
witnesses of `f x` for `S`; `LevinReduction` also carries the backward witness map, which equally
follows from Theorem 1, (1) ⇔ (7). So the forward direction is stronger than the source, and the
converse is stated with the stronger two-sided hypothesis. The source's forward-only form, with
both directions as in the source, is `propositionQ_iff_forwardWitness`. -/
theorem propositionQ_iff_levin (hA : A ∈ P encBits) :
    PropositionQ A ↔ ∀ (R S : NPRelation encBits) (f : List Bool → List Bool),
      ComputableInPolyTime f encBits encBits → (∀ x, x ∈ R.language ↔ f x ∈ S.language) →
        ∃ r : LevinReduction R S, r.toFun = f := by
  constructor
  · intro hQ R S f hf hRS
    -- `N` verifies `S` at `f x` with certificates padded to length `q (|x|) ≥ k x`.
    obtain ⟨q, hq⟩ := hf.exists_polynomial_eval_length_le S.certLength
    let k (x : List Bool) : ℕ := S.certLength.eval (f x).length
    let VN (xd : List Bool × List Bool) : Bool := S.verifier (f xd.1, xd.2.take (k xd.1))
    have hVN : ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool :=
      (S.computableInPolyTime_verifier.comp' (by fun_prop)).computableInPolyTimeWithOracle A
    have hN (x w) (hw : S.IsWitness (f x) w) : verifierSearch encBits q VN x
        (w ++ List.replicate (q.eval x.length - w.length) false) := by
      have hqx : k x ≤ q.eval x.length := hq x
      have hwl : w.length = k x := hw.1
      refine ⟨?_, ?_⟩
      · change (w ++ _).length = q.eval x.length
        simp only [List.length_append, List.length_replicate]
        omega
      · change S.verifier (f x, (w ++ _).take (k x)) = true
        rw [← hwl, List.take_left' rfl]
        exact hw.2
    have hN' (x d) (hd : verifierSearch encBits q VN x d) : S.IsWitness (f x) (d.take (k x)) := by
      have hqx : k x ≤ q.eval x.length := hq x
      have hdl : d.length = q.eval x.length := hd.1
      refine ⟨?_, hd.2⟩
      change (d.take (k x)).length = k x
      simp only [List.length_take, hdl]
      omega
    have hR := R.computableInPolyTime_verifier.computableInPolyTimeWithOracle A
    obtain ⟨g, hg, hgN⟩ := propositionQ_iff_translate.1 hQ R.certLength q R.verifier VN hR hVN
      fun x c hc => let ⟨d, hd⟩ := (hRS x).1 ⟨c, hc⟩; ⟨_, hN x d hd⟩
    obtain ⟨g', hg', hg'R⟩ := propositionQ_iff_translate.1 hQ q R.certLength VN R.verifier hVN hR
      fun x d hd => (hRS x).2 ⟨_, hN' x d hd⟩
    have hg := hg.computableInPolyTime hA
    have hg' := hg'.computableInPolyTime hA
    exact ⟨{ toFun := f
             forwardWitness := fun xw => (g xw).take (k xw.1)
             backwardWitness := fun xw =>
               g' (xw.1, xw.2 ++ List.replicate (q.eval xw.1.length - xw.2.length) false)
             computableInPolyTime_toFun := hf
             computableInPolyTime_forwardWitness := by fun_prop
             computableInPolyTime_backwardWitness := hg'.comp' (.prod (by fun_prop)
               (.bitsAppend (by fun_prop) ((bitsReplicate false).comp (by fun_prop))))
             isWitness_forwardWitness := fun x w hw => hN' x _ (hgN x w hw)
             isWitness_backwardWitness := fun x w hw => hg'R x _ (hN x w hw) }, rfl⟩
  · intro h
    refine propositionQ_iff_verifier.2 fun p V hV hVu => ?_
    let T : NPRelation encBits := ⟨0, fun _ => true, ComputableInPolyTime.const true⟩
    let S : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hA⟩
    obtain ⟨r, hr⟩ := h T S id ComputableInPolyTime.id' fun x =>
      ⟨fun _ => hVu x, fun _ => ⟨[], by simp [T, NPRelation.IsWitness]⟩⟩
    refine ⟨fun x => r.forwardWitness (x, []),
      (r.computableInPolyTime_forwardWitness.comp' (by fun_prop)).computableInPolyTimeWithOracle A,
      fun x => ?_⟩
    have hx := r.isWitness_forwardWitness x [] (by simp [T, NPRelation.IsWitness])
    rw [hr] at hx
    exact hx

/-- **Q holds exactly when Karp reductions carry forward witness maps**
([FennerFortnowNaikRogers2003], 1995 version, Corollary 2 with Levin reductions as in Eq. (1),
p. 4), for Q relative to an oracle in `P`, in particular without an oracle: for NP relations `R`
and `S`, every polynomial-time many-one reduction `f` of the language of `R` to that of `S` has a
polynomial-time map `g` taking every witness `w` of `x` for `R` to a witness `g (x, w)` of `f x`
for `S`. This is the source's notion of Levin reduction, which has no backward witness map;
`propositionQ_iff_levin` is the two-sided form. -/
theorem propositionQ_iff_forwardWitness (hA : A ∈ P encBits) :
    PropositionQ A ↔ ∀ (R S : NPRelation encBits) (f : List Bool → List Bool),
      ComputableInPolyTime f encBits encBits → (∀ x, x ∈ R.language ↔ f x ∈ S.language) →
        ∃ g : List Bool × List Bool → List Bool,
          ComputableInPolyTime g (encProd encBits encBits) encBits ∧
            ∀ x w, R.IsWitness x w → S.IsWitness (f x) (g (x, w)) := by
  constructor
  · intro hQ R S f hf hRS
    obtain ⟨r, rfl⟩ := (propositionQ_iff_levin hA).1 hQ R S f hf hRS
    exact ⟨r.forwardWitness, r.computableInPolyTime_forwardWitness, r.isWitness_forwardWitness⟩
  · intro h
    refine propositionQ_iff_verifier.2 fun p V hV hVu => ?_
    let T : NPRelation encBits := ⟨0, fun _ => true, ComputableInPolyTime.const true⟩
    let S : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hA⟩
    obtain ⟨g, hg, hgS⟩ := h T S id ComputableInPolyTime.id' fun x =>
      ⟨fun _ => hVu x, fun _ => ⟨[], by simp [T, NPRelation.IsWitness]⟩⟩
    exact ⟨fun x => g (x, []), (hg.comp' (by fun_prop)).computableInPolyTimeWithOracle A,
      fun x => hgS x [] (by simp [T, NPRelation.IsWitness])⟩

end Cslib.Complexity
