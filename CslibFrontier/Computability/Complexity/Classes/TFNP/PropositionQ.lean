/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Propositions Q and Q′

Fenner, Fortnow, Naik and Rogers [FennerFortnowNaikRogers2003] study two hypotheses about NP
machines that accept every input.

* **Proposition Q**: for every such machine, an accepting computation is computable in polynomial
  time (`Cslib.Complexity.PropositionQ`).
* **Proposition Q′**: for every such machine, the first bit of some accepting computation is
  computable in polynomial time (`Cslib.Complexity.PropositionQ'`).

An NP machine is a polynomially balanced witness set `W` in `P`, as in `Cslib.Complexity.NP`, and
an accepting computation on `x` is a witness `w` with `(x, w) ∈ W`; the machine accepts every
input when the projection of `W` is everything. In the source's wording, an NP machine is a
verifier `V` with certificates of length `p`, and an accepting computation is an accepted
certificate (`Cslib.Complexity.propositionQ_iff_verifier`).

Theorem and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*, against which the statements were
checked; in the 2003 journal version, Theorems 1 and 3 are Theorems 2 and 4. Every statement here
is relative to an arbitrary oracle language `A`: the machines, the solvers and the classes compute
in polynomial time relative to `A`. Relative to an oracle in `P`, in particular the empty oracle,
these are the unrelativized statements of the source, since such an oracle adds nothing to
polynomial time (`Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInPolyTime`). The
source works without oracles; all the proofs below relativize.

## Conventions

* The first bit of a word `w` is `w.take 1`, so the empty word has no first bit. The source does
  not consider empty accepting computations or empty solutions.
* For a total multivalued function, a refinement in `PF` (Selman's `∈c`) is a function computable
  in polynomial time that returns a value on every input
  (`Cslib.Complexity.PolyTimeSelectableWithOracle`).
* Partial multivalued functions are relations `α → List Bool → Prop`. `NPMV`
  (`Cslib.Complexity.NPMVWithOracle`) consists of the relations whose values have polynomially
  bounded length and whose graph is in `NP`. This is the standard characterization of Selman's
  class of functions computed by nondeterministic polynomial-time transducers. `NPbV`
  (`Cslib.Complexity.NPbVWithOracle`) consists of those whose values are single bits. The
  subscript `t` of the source, for total functions, is the hypothesis `IsTotalSearch R`.

## Main definitions

* `Cslib.Complexity.PolyTimeSelectableWithOracle`, `Cslib.Complexity.FirstBitSelectableWithOracle`.
* `Cslib.Complexity.NPMVWithOracle`, `Cslib.Complexity.NPbVWithOracle`.
* `Cslib.Complexity.PropositionQ`, `Cslib.Complexity.PropositionQ'`.

## Main results

* `Cslib.Complexity.NPMVWithOracle.exists_FNPWithOracle`: an `NPMV` function as an `FNP` relation of
  values with certificates.
* `Cslib.Complexity.propositionQ_iff_TFNP_subset_FPSearch`: Q holds exactly when
  `TFNP ⊆ FPSearch`, the form of Q used by Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026].
* `Cslib.Complexity.propositionQ_iff_verifier`, `Cslib.Complexity.propositionQ'_iff_verifier`: Q and
  Q′ with NP machines as verifiers with certificates of polynomial length, as in the source.
* `Cslib.Complexity.propositionQ_iff_NPMV`: Q holds exactly when total `NPMV` functions have
  refinements in `PF` ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (3)).
* `Cslib.Complexity.propositionQ'_iff_TFNP`: Q′ holds exactly when the first bit of a solution of
  every `TFNP` problem is computable in polynomial time.
* `Cslib.Complexity.propositionQ'_iff_NPbV`: Q′ holds exactly when total `NPbV` functions have
  refinements in `PF` ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔ (3)).
* `Cslib.Complexity.propositionQ'_iff_separable`: Q′ holds exactly when all disjoint pairs of `coNP`
  sets are `P`-separable ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔ (7), due to
  Fortnow and Rogers [FortnowRogers1994]).
* `Cslib.Complexity.PWithOracle_eq_NPWithOracle_inter_coNPWithOracle_of_propositionQ'`: Q′ implies
  `P = NP ∩ coNP` ([FennerFortnowNaikRogers2003], 1995 version, Proposition 9 (i)).

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
* [L. Fortnow, J. Rogers, *Separability and one-way functions*][FortnowRogers1994]
* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization barrier for the Q versus Q′
  question*][EgidyGlasserPleyer2026]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}

/-! ### Selection and the classes -/

/-- A function computable in polynomial time relative to `A` returns a solution of `R` on every
instance. For a total relation `R`, this says that `R`, read as a multivalued function, has a
refinement in `PF` relative to `A`. -/
def PolyTimeSelectableWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ f : α → List Bool, ComputableInPolyTimeWithOracle A f enc encBits ∧ ∀ a, R a (f a)

/-- A function computable in polynomial time relative to `A` returns the first bit `w.take 1` of
some solution `w` of `R` on every instance. -/
def FirstBitSelectableWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ f : α → List Bool, ComputableInPolyTimeWithOracle A f enc encBits ∧
    ∀ a, ∃ w, R a w ∧ w.take 1 = f a

/-- Selman's class `NPMV` relative to `A`: relations whose values have length polynomial in the
length of the encoded instance, and whose graph is in `NP` relative to `A`. -/
def NPMVWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | PolyBalanced enc (searchGraph R) ∧ searchGraph R ∈ NPWithOracle A (encProd enc encBits)}

/-- `NPMV` relative to `A` with a polynomial bound on the length of the values. -/
theorem mem_NPMVWithOracle {R : α → List Bool → Prop} : R ∈ NPMVWithOracle A enc ↔
    (∃ p : Polynomial ℕ, ∀ a w, R a w → w.length ≤ p.eval (enc a).length) ∧
      searchGraph R ∈ NPWithOracle A (encProd enc encBits) :=
  and_congr_left' polyBalanced_searchGraph_iff

/-- The class `NPbV` relative to `A`: the functions in `NPMV` relative to `A` whose values are
single bits. -/
def NPbVWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ NPMVWithOracle A enc ∧ ∀ a w, R a w → w.length = 1}

/-- **Proposition Q** relative to `A` [FennerFortnowNaikRogers2003]: for every NP machine accepting
every input, an accepting computation is computable in polynomial time. The accepting computations
of the machines are the polynomially balanced witness sets `W` decided in polynomial time relative
to `A`, and the machine accepts every input when the projection of `W` is everything. With the
machine as a verifier with certificates of length `p`, as in the source, this is
`propositionQ_iff_verifier`. -/
def PropositionQ (A : Set (List Bool)) : Prop :=
  ∀ W : Set (List Bool × List Bool), PolyBalanced encBits W →
    W ∈ PWithOracle A (encProd encBits encBits) → Prod.fst '' W = Set.univ →
      PolyTimeSelectableWithOracle A encBits fun x w => (x, w) ∈ W

/-- **Proposition Q′** relative to `A` [FennerFortnowNaikRogers2003]: for every NP machine
accepting every input, the first bit of some accepting computation is computable in polynomial
time. The machines are witness sets as in `PropositionQ`; with verifiers, this is
`propositionQ'_iff_verifier`. -/
def PropositionQ' (A : Set (List Bool)) : Prop :=
  ∀ W : Set (List Bool × List Bool), PolyBalanced encBits W →
    W ∈ PWithOracle A (encProd encBits encBits) → Prod.fst '' W = Set.univ →
      FirstBitSelectableWithOracle A encBits fun x w => (x, w) ∈ W

/-! ### Basic facts -/

variable {R : α → List Bool → Prop}

/-- The search problem of a polynomially balanced witness set in `P` relative to `A` with every
instance in its projection is in `TFNP` relative to `A`. -/
private theorem mem_TFNPWithOracle_of_image_fst_eq_univ {W : Set (α × List Bool)}
    (hbal : PolyBalanced enc W) (hW : W ∈ PWithOracle A (encProd enc encBits))
    (huniv : Prod.fst '' W = Set.univ) :
    (fun x w => (x, w) ∈ W) ∈ TFNPWithOracle A enc :=
  ⟨⟨hbal, hW⟩, isTotalSearch_iff_searchDomain_eq_univ.2 (image_fst_searchGraph.symm.trans huniv)⟩

/-- A total relation in `FNP` relative to `A` is in `FPSearch` relative to `A` exactly when it is
selectable in polynomial time relative to `A`. -/
theorem mem_FPSearchWithOracle_iff_polyTimeSelectable (hR : R ∈ FNPWithOracle A enc)
    (htot : IsTotalSearch R) :
    R ∈ FPSearchWithOracle A enc ↔ PolyTimeSelectableWithOracle A enc R := by
  constructor
  · rintro ⟨-, f, hf, hsolve⟩
    exact ⟨fun a => (f a).getD [], hf.map (g := fun o => o.getD []) (by fun_prop),
      fun a => hsolve.rel_getD htot a []⟩
  · rintro ⟨f, hf, hfR⟩
    exact ⟨hR, fun a => some (f a), hf.map (g := some) (by fun_prop), solvesSearch_some hfR⟩

/-- The graph of a relation in `FNP` relative to `A` is in `NP` relative to `A`. -/
theorem FNPWithOracle_subset_NPMVWithOracle : FNPWithOracle A enc ⊆ NPMVWithOracle A enc :=
  fun _ ⟨hR, hRP⟩ => ⟨hR, PWithOracle_subset_NPWithOracle A _ hRP⟩

/-- Whether the empty word is a solution is decided in polynomial time relative to `A`. -/
private theorem computableInPolyTimeWithOracle_nil {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool) :
    ComputableInPolyTimeWithOracle A (fun a => V (a, [])) enc encBool :=
  hV.preprocess (g := fun a => (a, ([] : List Bool))) (by fun_prop)

/-- Answering `[]` where a test holds, and `f a` elsewhere, stays polynomial time relative to
`A`. -/
private theorem computableInPolyTimeWithOracle_ite_nil {d : α → Bool} {f : α → List Bool}
    (hd : ComputableInPolyTimeWithOracle A d enc encBool)
    (hf : ComputableInPolyTimeWithOracle A f enc encBits) :
    ComputableInPolyTimeWithOracle A (fun a => if d a then [] else f a) enc encBits :=
  (hd.prod hf).map (g := fun bw : Bool × List Bool => if bw.1 then [] else bw.2) (by fun_prop)

/-- **An `NPMV` function as an `FNP` relation**, relative to every oracle: a value `w` of `R` at
`x`, framed and followed by a certificate for the membership of `(x, w)` in the graph, is a
solution of a relation in `FNP`, and every value arises in this way. -/
theorem NPMVWithOracle.exists_FNPWithOracle {R : α → List Bool → Prop}
    (hR : R ∈ NPMVWithOracle A enc) :
    ∃ T ∈ FNPWithOracle A enc, (∀ x z, T x z → R x (undelimit z)) ∧
      ∀ x w, R x w → ∃ z, T x z ∧ undelimit z = w := by
  obtain ⟨⟨p, hp⟩, hG⟩ := mem_NPMVWithOracle.1 hR
  obtain ⟨H, hH, hHG⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hG
  obtain ⟨⟨q, hq⟩, VH, hVH, hHV⟩ := mem_FNPWithOracle.1 hH
  -- The length bound `B` keeps the relation balanced.
  let B : Polynomial ℕ := 2 * p + 1 + q.comp (2 * Polynomial.X + 1 + p)
  refine ⟨fun x z => z.length ≤ B.eval (enc x).length ∧ H (x, undelimit z) (dropDelimited z),
    mem_FNPWithOracle.2 ⟨⟨B, fun x z hz => hz.1⟩,
      fun xz => decide (xz.2.length ≤ B.eval (enc xz.1).length) &&
      VH ((xz.1, undelimit xz.2), dropDelimited xz.2), ?_, fun x z => ?_⟩, ?_, ?_⟩
  · exact (hVH.preprocess (input := encProd enc encBits)
      (g := fun xz : α × List Bool => ((xz.1, undelimit xz.2), dropDelimited xz.2))
      (by fun_prop)).map_with (output := encBool)
      (g := fun xz b => decide (xz.2.length ≤ B.eval (enc xz.1).length) && b) (by fun_prop)
  · simp only [hHV, Bool.and_eq_true, decide_eq_true_eq]
  · intro x z hz
    have : (x, undelimit z) ∈ searchDomain H := ⟨_, hz.2⟩
    rw [hHG] at this
    exact this
  · intro x w hw
    have : (x, w) ∈ searchDomain H := by rw [hHG]; exact hw
    obtain ⟨c, hc⟩ := this
    have hw' := hp x w hw
    have hc' := hq _ _ hc
    simp only [length_encProd, encBits_apply] at hc'
    have hmono := q.eval_mono (show 2 * (enc x).length + 1 + w.length ≤
      2 * (enc x).length + 1 + p.eval (enc x).length by omega)
    refine ⟨delimit w ++ c, ⟨?_, by simpa [undelimit_delimit_append,
      dropDelimited_delimit_append] using hc⟩, undelimit_delimit_append w c⟩
    simp only [B, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X]
    omega

/-! ### Certificates that start with the first bit of a solution -/

/-- A certificate for the solution `w`: the first bit of `w` (or `false` for the empty word),
then `w` framed. Padding may follow. -/
private def firstBitCert (w : List Bool) : List Bool := w.headD false :: delimit w

/-- The solution read off a certificate. -/
private def certSolution (c : List Bool) : List Bool := undelimit c.tail

@[simp]
private theorem certSolution_firstBitCert_append (w u : List Bool) :
    certSolution (firstBitCert w ++ u) = w := by
  simp [certSolution, firstBitCert, undelimit_delimit_append]

/-- **A verifier whose certificates start with the first bit of a solution.** For a relation in
`FNP` relative to `A`, some verifier computed in polynomial time relative to `A` accepts only
certificates encoding a solution and starting with that solution's first bit, and every solution
is encoded by an accepted certificate. -/
private theorem exists_firstBit_verifier {R : List Bool → List Bool → Prop}
    (hR : R ∈ FNPWithOracle A encBits) :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool ∧
        (∀ x c, verifierSearch encBits p V x c →
          R x (certSolution c) ∧ c.take 1 = [(certSolution c).headD false]) ∧
        ∀ x w, R x w → ∃ c, verifierSearch encBits p V x c ∧ certSolution c = w := by
  obtain ⟨⟨q, hq⟩, W, hW, hRW⟩ := mem_FNPWithOracle.1 hR
  refine ⟨2 * q + 2, fun xc => W (xc.1, certSolution xc.2) &&
      (xc.2.headD true == (certSolution xc.2).headD false), ?_, ?_, ?_⟩
  · exact (hW.preprocess (input := encProd encBits encBits)
      (g := fun xc : List Bool × List Bool => (xc.1, certSolution xc.2))
      (by unfold certSolution; fun_prop)).map_with (output := encBool)
      (g := fun xc b => b && (xc.2.headD true == (certSolution xc.2).headD false))
      (by unfold certSolution; fun_prop)
  · rintro x c ⟨hlen, hV⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hV
    refine ⟨(hRW x _).2 hV.1, ?_⟩
    obtain ⟨b, c, rfl⟩ : ∃ b c', c = b :: c' := by
      cases c with
      | nil => simp [Polynomial.eval_add, Polynomial.eval_mul] at hlen
      | cons b c' => exact ⟨b, c', rfl⟩
    simpa using hV.2
  · intro x w hw
    have hwq := hq x w hw
    refine ⟨firstBitCert w ++ List.replicate
        ((2 * q + 2).eval x.length - (firstBitCert w).length) false, ⟨?_, ?_⟩, by simp⟩
    · have : (firstBitCert w).length ≤ (2 * q + 2).eval x.length := by
        simp only [firstBitCert, List.length_cons, length_delimit, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_ofNat]
        simp only [encBits_apply] at hwq
        omega
      simp only [encBits_apply, List.length_append,
        List.length_replicate]
      omega
    · simp only [certSolution_firstBitCert_append, Bool.and_eq_true, beq_iff_eq]
      exact ⟨(hRW x w).1 hw, by simp [firstBitCert]⟩

/-- A certificate of a relation without the empty solution starts with the first bit of its
solution. -/
private theorem take_one_certSolution {R : List Bool → List Bool → Prop} {x c : List Bool}
    (hc : R x (certSolution c) ∧ c.take 1 = [(certSolution c).headD false]) (hnil : ¬R x []) :
    (certSolution c).take 1 = c.take 1 := by
  rw [hc.2]
  cases h : certSolution c with
  | nil => exact absurd (h ▸ hc.1) hnil
  | cons b w => rfl

/-! ### Proposition Q -/

/-- **Q is `TFNP ⊆ FPSearch`**, relative to every oracle: Proposition Q of
[FennerFortnowNaikRogers2003] says that every total `TFNP` problem is solved in polynomial time,
the form in which Egidy, Glaßer and Pleyer state it [EgidyGlasserPleyer2026]. -/
theorem propositionQ_iff_TFNP_subset_FPSearch :
    PropositionQ A ↔ TFNPWithOracle A encBits ⊆ FPSearchWithOracle A encBits := by
  constructor
  · rintro hQ R ⟨hR, htot⟩
    rw [mem_FPSearchWithOracle_iff_polyTimeSelectable hR htot]
    exact hQ _ hR.1 hR.2
      (image_fst_searchGraph.trans (isTotalSearch_iff_searchDomain_eq_univ.1 htot))
  · intro h W hbal hW huniv
    have hT := mem_TFNPWithOracle_of_image_fst_eq_univ hbal hW huniv
    exact (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1 (h hT)

/-- **Proposition Q with NP machines as verifiers**, relative to every oracle, in the wording of
[FennerFortnowNaikRogers2003]: Q holds exactly when, for every NP machine accepting every input,
an accepting computation is computable in polynomial time. The machine is a verifier `V`, computed
in polynomial time relative to `A`, with certificates of length `p`; it accepts every input when
its search problem is total. -/
theorem propositionQ_iff_verifier :
    PropositionQ A ↔ ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool →
        IsTotalSearch (verifierSearch encBits p V) →
          PolyTimeSelectableWithOracle A encBits (verifierSearch encBits p V) := by
  rw [propositionQ_iff_TFNP_subset_FPSearch]
  constructor
  · intro h p V hV htot
    exact (mem_FPSearchWithOracle_iff_polyTimeSelectable (verifierSearch_mem_FNPWithOracle hV)
      htot).1 (h ⟨verifierSearch_mem_FNPWithOracle hV, htot⟩)
  · rintro hQ R ⟨hR, htot⟩
    rw [mem_FPSearchWithOracle_iff_polyTimeSelectable hR htot]
    obtain ⟨p, V, hV, hsound, hcomplete⟩ := exists_firstBit_verifier hR
    obtain ⟨f, hf, hfV⟩ := hQ p V hV fun x =>
      let ⟨w, hw⟩ := htot x
      let ⟨c, hc, _⟩ := hcomplete x w hw
      ⟨c, hc⟩
    exact ⟨fun x => certSolution (f x), hf.map (g := certSolution) (by
      unfold certSolution; fun_prop), fun x => (hsound x _ (hfV x)).1⟩

/-- Under Q every total relation in `FNP` is selectable in polynomial time. -/
private theorem PropositionQ.polyTimeSelectable {R : List Bool → List Bool → Prop}
    (hQ : PropositionQ A) (hR : R ∈ FNPWithOracle A encBits) (htot : IsTotalSearch R) :
    PolyTimeSelectableWithOracle A encBits R :=
  (mem_FPSearchWithOracle_iff_polyTimeSelectable hR htot).1
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ ⟨hR, htot⟩)

/-- **Q holds exactly when total `NPMV` functions have refinements in `PF`**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (3)). A value of a total
`NPMV` function together with a certificate for its membership in the graph is a solution of a
`TFNP` problem. -/
theorem propositionQ_iff_NPMV :
    PropositionQ A ↔ ∀ R ∈ NPMVWithOracle A encBits, IsTotalSearch R →
      PolyTimeSelectableWithOracle A encBits R := by
  constructor
  · rintro hQ R hR htot
    obtain ⟨T, hT, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hR
    obtain ⟨f, hf, hfT⟩ := hQ.polyTimeSelectable hT fun x => by
      obtain ⟨w, hw⟩ := htot x
      obtain ⟨z, hz, -⟩ := hRT x w hw
      exact ⟨z, hz⟩
    exact ⟨fun x => undelimit (f x), hf.map (g := undelimit) (by fun_prop),
      fun x => hTR x _ (hfT x)⟩
  · intro h W hbal hW huniv
    have hT := mem_TFNPWithOracle_of_image_fst_eq_univ hbal hW huniv
    exact h _ (FNPWithOracle_subset_NPMVWithOracle hT.1) hT.2

/-! ### Proposition Q′ -/

/-- **Q′ is about `TFNP`**, relative to every oracle: Q′ holds exactly when the first bit of some
solution of every `TFNP` problem is computable in polynomial time, the form in which Egidy, Glaßer
and Pleyer state it [EgidyGlasserPleyer2026]. -/
theorem propositionQ'_iff_TFNP :
    PropositionQ' A ↔ ∀ R ∈ TFNPWithOracle A encBits, FirstBitSelectableWithOracle A encBits R :=
  ⟨fun hQ _ ⟨hR, htot⟩ => hQ _ hR.1 hR.2
    (image_fst_searchGraph.trans (isTotalSearch_iff_searchDomain_eq_univ.1 htot)),
    fun h _ hbal hW huniv => h _ (mem_TFNPWithOracle_of_image_fst_eq_univ hbal hW huniv)⟩

/-- **Proposition Q′ with NP machines as verifiers**, relative to every oracle, in the wording of
[FennerFortnowNaikRogers2003]: Q′ holds exactly when, for every NP machine accepting every input,
the first bit of some accepting computation is computable in polynomial time. A solver for a
`TFNP` problem first tests whether the empty word is a solution; otherwise the first bit of an
accepted certificate is that of its solution. -/
theorem propositionQ'_iff_verifier :
    PropositionQ' A ↔ ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool →
        IsTotalSearch (verifierSearch encBits p V) →
          FirstBitSelectableWithOracle A encBits (verifierSearch encBits p V) := by
  rw [propositionQ'_iff_TFNP]
  constructor
  · intro h p V hV htot
    exact h _ ⟨verifierSearch_mem_FNPWithOracle hV, htot⟩
  · rintro hQ R ⟨hR, htot⟩
    obtain ⟨p, V, hV, hsound, hcomplete⟩ := exists_firstBit_verifier hR
    obtain ⟨-, W, hW, hRW⟩ := mem_FNPWithOracle.1 hR
    obtain ⟨f, hf, hfV⟩ := hQ p V hV fun x =>
      let ⟨w, hw⟩ := htot x
      let ⟨c, hc, _⟩ := hcomplete x w hw
      ⟨c, hc⟩
    refine ⟨_, computableInPolyTimeWithOracle_ite_nil (computableInPolyTimeWithOracle_nil hW) hf,
      fun x => ?_⟩
    by_cases hnil : R x []
    · exact ⟨[], hnil, by simp [(hRW x []).1 hnil]⟩
    · obtain ⟨c, hc, hcf⟩ := hfV x
      have hW' : W (x, []) = false := by simpa [hRW] using hnil
      exact ⟨_, (hsound x c hc).1, by
        rw [take_one_certSolution (hsound x c hc) hnil, hcf]; simp [hW']⟩

/-- Under Q′, the first bit of a solution of every `TFNP` problem is computable. -/
private theorem PropositionQ'.firstBitSelectable {R : List Bool → List Bool → Prop}
    (hQ : PropositionQ' A) (hR : R ∈ FNPWithOracle A encBits) (htot : IsTotalSearch R) :
    FirstBitSelectableWithOracle A encBits R :=
  propositionQ'_iff_TFNP.1 hQ R ⟨hR, htot⟩

/-- **Q′ holds exactly when total `NPbV` functions have refinements in `PF`**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔ (3)). -/
theorem propositionQ'_iff_NPbV :
    PropositionQ' A ↔ ∀ R ∈ NPbVWithOracle A encBits, IsTotalSearch R →
      PolyTimeSelectableWithOracle A encBits R := by
  constructor
  · rintro hQ R ⟨⟨-, hG⟩, hbit⟩ htot
    obtain ⟨H, hH, hHG⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hG
    obtain ⟨⟨q, hq⟩, VH, hVH, hHV⟩ := mem_FNPWithOracle.1 hH
    have hHR : ∀ x w c, H (x, w) c → R x w := fun x w c h => by
      have : (x, w) ∈ searchDomain H := ⟨c, h⟩
      rw [hHG] at this
      exact this
    -- A solution `b :: c` is a bit `b` with a certificate `c` for `(x, [b])`.
    let T : List Bool → List Bool → Prop := fun x z => z ≠ [] ∧ H (x, [z.headD false]) z.tail
    have hT : T ∈ FNPWithOracle A encBits := by
      refine mem_FNPWithOracle.2 ⟨⟨1 + q.comp (2 * Polynomial.X + 2), fun x z ⟨hz, hc⟩ => ?_⟩,
        fun xz => !xz.2.isEmpty && VH ((xz.1, [xz.2.headD false]), xz.2.tail), ?_, fun x z => ?_⟩
      · have hc' := hq _ _ hc
        simp only [encBits_apply, length_encProd, List.length_singleton,
          List.length_tail] at hc' ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        have := List.length_pos_of_ne_nil hz
        rw [show 2 * x.length + 1 + 1 = 2 * x.length + 2 by omega] at hc'
        omega
      · exact (hVH.preprocess (input := encProd encBits encBits)
          (g := fun xz : List Bool × List Bool => ((xz.1, [xz.2.headD false]), xz.2.tail))
          (by fun_prop)).map_with (output := encBool)
          (g := fun xz b => !xz.2.isEmpty && b) (by fun_prop)
      · simp only [T, hHV, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          ne_eq]
    have htotT : IsTotalSearch T := fun x => by
      obtain ⟨w, hw⟩ := htot x
      obtain ⟨b, rfl⟩ : ∃ b, w = [b] := List.length_eq_one_iff.1 (hbit x w hw)
      have : (x, [b]) ∈ searchDomain H := by rw [hHG]; exact hw
      obtain ⟨c, hc⟩ := this
      exact ⟨b :: c, List.cons_ne_nil _ _, hc⟩
    obtain ⟨f, hf, hfT⟩ := hQ.firstBitSelectable hT htotT
    refine ⟨f, hf, fun x => ?_⟩
    obtain ⟨z, ⟨hz, hc⟩, hzf⟩ := hfT x
    obtain ⟨b, z, rfl⟩ := List.exists_cons_of_ne_nil hz
    simp only [List.take_succ_cons, List.take_zero] at hzf
    exact hzf ▸ hHR _ _ _ hc
  · intro h
    refine propositionQ'_iff_TFNP.2 fun R ⟨hR, htot⟩ => ?_
    obtain ⟨⟨p, hp⟩, W, hW, hRW⟩ := mem_FNPWithOracle.1 hR
    -- The bits that are first bits of solutions, or any bit when the empty word is a solution.
    let B : List Bool → List Bool → Prop := fun x u =>
      u.length = 1 ∧ ∃ s, R x s ∧ (s = [] ∨ s.take 1 = u)
    let G : List Bool × List Bool → List Bool → Prop := fun xu s =>
      xu.2.length = 1 ∧ R xu.1 s ∧ (s = [] ∨ s.take 1 = xu.2)
    have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
      refine mem_FNPWithOracle.2 ⟨⟨p, fun xu s ⟨_, hs, _⟩ => ?_⟩,
        fun xus => decide (xus.1.2.length = 1) && W (xus.1.1, xus.2) &&
          (xus.2.isEmpty || decide (xus.2.take 1 = xus.1.2)), ?_, fun xu s => ?_⟩
      · refine (hp _ _ hs).trans (p.eval_mono ?_)
        simp only [encBits_apply, length_encProd]
        omega
      · exact (hW.preprocess (input := encProd (encProd encBits encBits) encBits)
          (g := fun xus : (List Bool × List Bool) × List Bool => (xus.1.1, xus.2))
          (by fun_prop)).map_with (output := encBool)
          (g := fun xus b => decide (xus.1.2.length = 1) && b &&
            (xus.2.isEmpty || decide (xus.2.take 1 = xus.1.2))) (by fun_prop)
      · simp only [G, hRW, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.isEmpty_iff, and_assoc]
    have hB : B ∈ NPbVWithOracle A encBits := by
      refine ⟨mem_NPMVWithOracle.2 ⟨⟨1, fun x u hu => by simp [hu.1]⟩, ?_⟩, fun x u hu => hu.1⟩
      have : searchDomain G = searchGraph B := by
        ext ⟨x, u⟩
        simp only [mem_searchDomain, mem_searchGraph, G, B]
        exact ⟨fun ⟨s, h1, h2, h3⟩ => ⟨h1, s, h2, h3⟩, fun ⟨h1, s, h2, h3⟩ => ⟨s, h1, h2, h3⟩⟩
      exact this ▸ searchDomain_mem_NPWithOracle hG
    have htotB : IsTotalSearch B := fun x => by
      obtain ⟨s, hs⟩ := htot x
      rcases s with _ | ⟨b, s⟩
      · exact ⟨[false], rfl, [], hs, .inl rfl⟩
      · exact ⟨[b], rfl, b :: s, hs, .inr (by simp)⟩
    obtain ⟨g, hg, hgB⟩ := h B hB htotB
    refine ⟨_, computableInPolyTimeWithOracle_ite_nil (computableInPolyTimeWithOracle_nil hW) hg,
      fun x => ?_⟩
    by_cases hnil : R x []
    · exact ⟨[], hnil, by simp [(hRW x []).1 hnil]⟩
    · have hW' : W (x, []) = false := by simpa [hRW] using hnil
      obtain ⟨-, s, hs, hsg⟩ := hgB x
      rcases hsg with rfl | hsg
      · exact absurd hs hnil
      · exact ⟨s, hs, by simp [hW', hsg]⟩

/-- **Q′ holds exactly when all disjoint pairs of `coNP` sets are `P`-separable**, relative to every
oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔ (7), due to Fortnow and Rogers
[FortnowRogers1994]). A pair is `P`-separable when some set in `P` contains its first set and is
disjoint from its second, which is membership of the promise problem in
`promiseClass (PWithOracle A encBits)`.

For a disjoint pair `(Y, N)`, a witness that `x ∉ N` or that `x ∉ Y` always exists, and its first
bit, telling which kind it is, separates the pair. Conversely, for a `TFNP` problem without the
empty solution at `x`, the instances all of whose solutions start with `true`, and those all of
whose solutions start with `false`, form a disjoint pair of `coNP` sets, and a separator gives the
first bit. -/
theorem propositionQ'_iff_separable :
    PropositionQ' A ↔ ∀ Q : PromiseProblem (List Bool), Q.yes ∈ coNPWithOracle A encBits →
      Q.no ∈ coNPWithOracle A encBits → Q ∈ promiseClass (PWithOracle A encBits) := by
  constructor
  · intro hQ Q hY hN
    obtain ⟨RY, hRY, hRYd⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hY
    obtain ⟨RN, hRN, hRNd⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hN
    have htot : IsTotalSearch (searchSum RN RY) := isTotalSearch_searchSum fun x => by
      rw [hRYd, hRNd]
      by_contra h
      simp only [Set.mem_compl_iff, not_or, not_not] at h
      exact Set.disjoint_left.1 Q.disjoint h.2 h.1
    obtain ⟨f, hf, hfT⟩ := hQ.firstBitSelectable (searchSum_mem_FNPWithOracle hRN hRY) htot
    refine ⟨{x | f x = [true]}, ⟨fun x => decide (f x = [true]),
      hf.map (g := fun w => decide (w = [true])) (by fun_prop), fun x => by simp⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hzf⟩ := hfT x
      rcases z with _ | ⟨_ | _, u⟩
      · exact hz.elim
      · have : x ∈ searchDomain RY := ⟨u, hz⟩
        rw [hRYd] at this
        exact absurd hx this
      · simpa using hzf.symm
    · refine Set.disjoint_left.2 fun x hx hxN => ?_
      obtain ⟨z, hz, hzf⟩ := hfT x
      rcases z with _ | ⟨_ | _, u⟩
      · exact hz.elim
      · simp [← hzf] at hx
      · have : x ∈ searchDomain RN := ⟨u, hz⟩
        rw [hRNd] at this
        exact this hxN
  · intro h
    refine propositionQ'_iff_TFNP.2 fun R ⟨hR, htot⟩ => ?_
    obtain ⟨⟨p, hp⟩, W, hW, hRW⟩ := mem_FNPWithOracle.1 hR
    -- The solutions of `x` that do not start with `b`.
    have hRb : ∀ b : Bool, (fun x s => R x s ∧ s.take 1 ≠ [b]) ∈ FNPWithOracle A encBits :=
      fun b => mem_FNPWithOracle.2 ⟨⟨p, fun x s hs => hp x s hs.1⟩,
        fun xs => W xs && !decide (xs.2.take 1 = [b]),
        hW.map_with (g := fun xs c => c && !decide (xs.2.take 1 = [b])) (by fun_prop),
        fun x s => by simp [hRW]⟩
    -- The instances all of whose solutions start with `b`.
    let S : Bool → Set (List Bool) := fun b => {x | ∀ s, R x s → s.take 1 = [b]}
    have hS : ∀ b, S b ∈ coNPWithOracle A encBits := fun b => by
      have : searchDomain (fun x s => R x s ∧ s.take 1 ≠ [b]) = (S b)ᶜ := by
        ext x
        simp [S, mem_searchDomain]
      change (S b)ᶜ ∈ NPWithOracle A encBits
      exact this ▸ searchDomain_mem_NPWithOracle (hRb b)
    have hdisj : Disjoint (S true) (S false) := Set.disjoint_left.2 fun x ht hf => by
      obtain ⟨s, hs⟩ := htot x
      simpa using (ht s hs).symm.trans (hf s hs)
    obtain ⟨L, ⟨d, hd, hdL⟩, hL1, hL2⟩ := h ⟨S true, S false, hdisj⟩ (hS true) (hS false)
    refine ⟨_, computableInPolyTimeWithOracle_ite_nil (computableInPolyTimeWithOracle_nil hW)
      (hd.map (g := fun b => [b]) (by fun_prop)), fun x => ?_⟩
    by_cases hnil : R x []
    · exact ⟨[], hnil, by simp [(hRW x []).1 hnil]⟩
    · have hW' : W (x, []) = false := by simpa [hRW] using hnil
      simp only [hW', Bool.false_eq_true, ↓reduceIte]
      -- `x` is not in the set of instances all of whose solutions start with `!d x`.
      have hnotS : x ∉ S (!d x) := by
        cases hdx : d x
        · exact fun hx => (by simpa [hdL] using hdx : x ∉ L) (hL1 hx)
        · exact fun hx => Set.disjoint_left.1 hL2 ((hdL x).2 hdx) hx
      simp only [S, Set.mem_ofPred_eq, not_forall] at hnotS
      obtain ⟨s, hs, hst⟩ := hnotS
      refine ⟨s, hs, ?_⟩
      rcases s with _ | ⟨b, s⟩
      · exact absurd hs hnil
      · revert hst
        cases b <;> cases d x <;> simp

/-- **Q′ implies `P = NP ∩ coNP`**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995
version, Proposition 9 (i)): a problem in `NP ∩ coNP` and its complement form a disjoint pair of
`coNP` sets, and a separator of the pair is the problem itself. -/
theorem PWithOracle_eq_NPWithOracle_inter_coNPWithOracle_of_propositionQ'
    (hQ : PropositionQ' A) :
    PWithOracle A encBits = NPWithOracle A encBits ∩ coNPWithOracle A encBits := by
  refine Set.Subset.antisymm (fun L hL => ⟨PWithOracle_subset_NPWithOracle A _ hL,
    PWithOracle_subset_coNPWithOracle A _ hL⟩) fun L ⟨hL, hL'⟩ => ?_
  have := propositionQ'_iff_separable.1 hQ (PromiseProblem.ofSet L) hL'
    (by simpa [coNPWithOracle] using hL)
  exact ofSet_mem_promiseClass.1 this

end Cslib.Complexity
