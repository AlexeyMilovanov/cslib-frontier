/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue
import CslibFrontier.Computability.Communication.AlgebraicQuery
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# `NP` is not contained in `BPP` relative to a multilinear extension

**Theorem 5.11(i)** of [AaronsonWigderson2009]: there is an oracle `A` such that `NP^A` is not
contained in `BPP^Ã`, where `Ã` is the multilinear extension of `A`. So a proof of `NP ⊆ BPP` would
need techniques that do not algebrize, and since `P ⊆ BPP`, so would a proof of `P = NP`, now with
a multilinear extension.

The source gives a sketch: queries to `Ã` are simulated by communication (Theorem 4.11),
disjointness needs linear communication even with randomness, and a standard diagonalization
finishes. The details supplied here are the following.

* **The separating language** (`Cslib.Complexity.unaryIntersectionLanguage`) is the set of words
  `1ⁿ` such that some `u` of length `n` has both `0u` and `1u` in `A`. This is the problem `DISJ`
  of the source's Section 4.3 which, despite the name, asks whether the two halves of `A` meet. It
  is in `NP` relative to `A` with two requests.
* **One stage.** For a clocked oracle machine with a polynomial number of random bits and a large
  `n`, only the words of length `n + 1` of `A` are still to be chosen: their two halves are Alice's
  and Bob's inputs. A request about a point with `n + 1` coordinates over a finite field is answered
  from one element of that field computed by each player, as in Theorem 4.11, here with the field
  varying from request to request; every other request is answered from the part of `A` already
  fixed. The field of a request of length at most `L` has at most `2 ^ (L * L)` elements. So if the
  machine decided the question with bounded error for every choice of the halves, drawing its random
  bits publicly would give a protocol for disjointness of `2 ^ n` bits of polynomial cost.
* **The diagonalization** is over all such machines and polynomials, with the lengths chosen
  increasing (`Cslib.Complexity.exists_forall_of_blocks`).

## Main definitions

* `Cslib.Complexity.unaryIntersectionLanguage`: the separating language.

## Main results

* `Cslib.Complexity.unaryIntersectionLanguage_mem_NPWithOracle`.
* `Cslib.Complexity.exists_unaryIntersectionLanguage_notMem_BPPWithOracle_multilinear`.
* `Cslib.Complexity.exists_not_NPWithOracle_subset_BPPWithOracle_multilinear`: Theorem 5.11(i).

Here one request returns one bit of a value of the extension. The source's machines receive whole
values; the separation holds for them too, since a verifier with whole values is computable in
polynomial time relative to the language
(`Cslib.Complexity.ExtensionOracle.PWithFunctionOracle_valueOracle_subset`). It also gives `NP` not
contained in `P` with a multilinear extension, by
`Cslib.Complexity.PWithOracle_subset_BPPWithOracle`.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Theorems 4.11 and 5.11(i).
-/

public section

open MvPolynomial

namespace Cslib.Complexity

open BitString Communication Probability Turing.MultiTapeTM

/-- The words `1ⁿ` such that for some word `u` of length `n` both `0u` and `1u` are in `A`. -/
@[expose] def unaryIntersectionLanguage (A : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = true) ∧
    ∃ u : List Bool, u.length = x.length ∧ false :: u ∈ A ∧ true :: u ∈ A}

open Classical in
/-- The language is in `NP` relative to its oracle: a certificate is the word `u`, checked with two
requests. -/
theorem unaryIntersectionLanguage_mem_NPWithOracle (A : Set (List Bool)) :
    unaryIntersectionLanguage A ∈ NPWithOracle A encBits := by
  have hquery (b : Bool) : ComputableInPolyTimeWithOracle A
      (fun xu : List Bool × List Bool => xu.1.all id && decide (b :: xu.2 ∈ A))
      (encProd encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_all_and_mem A).preprocess
      (g := fun xu : List Bool × List Bool => (xu.1, b :: xu.2)) (by fun_prop)
  refine mem_NPWithOracle.2 ⟨Polynomial.X, _,
    ((hquery false).prod (hquery true)).map ComputableInPolyTime.bool_and,
    fun x => ?_⟩
  simp only [unaryIntersectionLanguage, Set.mem_ofPred_eq, Polynomial.eval_X, encBits_apply,
    Bool.and_eq_true, List.all_eq_true, id, decide_eq_true_eq]
  exact ⟨fun ⟨hall, u, hu, h0, h1⟩ => ⟨u, hu, ⟨hall, h0⟩, hall, h1⟩,
    fun ⟨u, hu, ⟨hall, h0⟩, _, h1⟩ => ⟨hall, u, hu, h0, h1⟩⟩

/-- The oracle language whose words of each length `n` are given by the Boolean function `b n`. -/
private def oracleOf (b : ∀ n, (Fin n → Bool) → Bool) : Set (List Bool) :=
  {v | b v.length v.get = true}

private theorem ofFn_mem_oracleOf (b : ∀ n, (Fin n → Bool) → Bool) {k : ℕ} (z : Fin k → Bool) :
    List.ofFn z ∈ oracleOf b ↔ b k z = true := by
  have key : ∀ m (h : m = k), b m (fun i => z (i.cast h)) = b k z := by
    intro m h
    subst h
    rfl
  change b (List.ofFn z).length (List.ofFn z).get = true ↔ _
  rw [show (List.ofFn z).get = fun i => z (i.cast List.length_ofFn) from
    funext fun i => List.get_ofFn z i, key _ List.length_ofFn]

/-- The value of the multilinear extension at a point with `k` coordinates is that of the
multilinear extension of the function giving the words of length `k`. -/
private theorem value_multilinear_oracleOf (b : ∀ n, (Fin n → Bool) → Bool) (ν : FieldNaming)
    (c : FiniteFieldCode) (y : List (AdjoinRoot c.f)) {k : ℕ} (h : y.length = k) :
    (ExtensionOracle.multilinear (oracleOf b)).value ν c y =
      eval (fun i => y.get (i.cast h.symm))
        (multilinearExtension fun z : Fin k → Bool => bitVal (AdjoinRoot c.f) (b k z)) := by
  classical
  subst h
  rw [ExtensionOracle.value_multilinear]
  simp only [ofFn_mem_oracleOf, Bool.decide_eq_true]
  rfl

/-- Whether a word is in the language of the multilinear extension depends only on the words of the
oracle whose length is the number of coordinates of the point it asks about. -/
private theorem mem_language_oracleOf_congr {b b' : ∀ n, (Fin n → Bool) → Bool} (ν : FieldNaming)
    (v : List Bool)
    (h : ∀ e : ExtensionQuery, encExtensionQuery e = v → b e.point.length = b' e.point.length) :
    v ∈ (ExtensionOracle.multilinear (oracleOf b)).language ν ↔
      v ∈ (ExtensionOracle.multilinear (oracleOf b')).language ν := by
  refine ExtensionOracle.mem_language_congr fun e he => ?_
  rw [value_multilinear_oracleOf b ν _ _ rfl, value_multilinear_oracleOf b' ν _ _ rfl, h e he]

/-- The elements of the field of a query of length at most `L` can be written with `L * L` bits. -/
private theorem nonempty_embedding_bitString (e : ExtensionQuery) {L : ℕ}
    (he : (encExtensionQuery e).length ≤ L) :
    Nonempty (AdjoinRoot e.code.f ↪ BitString (L * L)) := by
  have := e.code.monic.finite_adjoinRoot
  have : Finite (AdjoinRoot e.code.f) := Module.finite_of_finite (ZMod e.code.p)
  have := Fintype.ofFinite (AdjoinRoot e.code.f)
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    e.code.natCard_adjoinRoot]
  have hdeg : e.code.f.natDegree ≤ L := e.natDegree_le_length.trans he
  have hsize : e.code.p.size ≤ L := by
    refine le_trans ?_ ((encExtensionQueryData_characteristic_length_le e.data).trans he)
    exact (Nat.size_eq_bits_len _).ge
  calc e.code.p ^ e.code.f.natDegree ≤ (2 ^ e.code.p.size) ^ e.code.f.natDegree :=
        Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = 2 ^ (e.code.p.size * e.code.f.natDegree) := (pow_mul ..).symm
    _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hsize hdeg)

/-- The oracle with the words of length `n + 1` replaced by those given by the two halves: `x` for
the words beginning with `false`, `w` for those beginning with `true`. -/
private abbrev withHalves (b : ∀ n, (Fin n → Bool) → Bool) (n : ℕ)
    (x w : (Fin n → Bool) → Bool) : ∀ n, (Fin n → Bool) → Bool :=
  Function.update b (n + 1) fun z => bif z 0 then w (Fin.tail z) else x (Fin.tail z)

open Classical in
/-- **Queries to the language of the multilinear extension are simulated by communication.** If only
the words of length `n + 1` depend on the players' halves, then a program whose requests number at
most `T` and have length at most `L` is simulated with `2 L²` bits per request. -/
private theorem exists_protocol_language {β : Type} [Nonempty β] (ν : FieldNaming)
    (b : ∀ n, (Fin n → Bool) → Bool) (n L T : ℕ) (program : WordQueryComp Unit β) :
    ∃ P : Protocol ((Fin n → Bool) → Bool) ((Fin n → Bool) → Bool) β,
      P.depth ≤ T * (2 * (L * L)) ∧ ∀ x w,
        let answer := languageOracle (Operation := Unit)
          ((ExtensionOracle.multilinear (oracleOf (withHalves b n x w))).language ν)
        (OracleComp.queriesWith answer program).length ≤ T →
          (∀ q ∈ OracleComp.queriesWith answer program, q.2.length ≤ L) →
            P.run x w = OracleComp.interpret (m := Id) answer program := by
  -- the requests that concern the halves
  let Concerns (v : List Bool) (e : ExtensionQuery) : Prop :=
    encExtensionQuery e = v ∧ e.point.length = n + 1 ∧ v.length ≤ L
  have code (v : List Bool) (e : ExtensionQuery) (h : Concerns v e) :
      AdjoinRoot e.code.f ↪ BitString (L * L) :=
    Classical.choice (nonempty_embedding_bitString e (h.1 ▸ h.2.2))
  let point (e : ExtensionQuery) (h : e.point.length = n + 1) : Fin (n + 1) → AdjoinRoot e.code.f :=
    fun i => e.point.get (i.cast h.symm)
  let part (e : ExtensionQuery) (h : e.point.length = n + 1) (g : (Fin n → Bool) → Bool) :
      AdjoinRoot e.code.f :=
    eval (Fin.tail (point e h))
      (multilinearExtension fun z => bitVal (AdjoinRoot e.code.f) (g z))
  let bitOf (e : ExtensionQuery) (a : AdjoinRoot e.code.f) : Bool :=
    ((AdjoinRoot.modByMonicHom e.code.monic a).coeff e.coefficient).val.testBit e.bit
  obtain ⟨P, hdepth, hrun⟩ := exists_protocol_run_eq_interpret
    (spec := fun _ : Unit × List Bool => List Bool)
    (fun (x : (Fin n → Bool) → Bool) q =>
      if h : ∃ e, Concerns q.2 e then
        code q.2 h.choose h.choose_spec
          ((1 - point h.choose h.choose_spec.2.1 0) * part h.choose h.choose_spec.2.1 x)
      else fun _ => false)
    (fun (w : (Fin n → Bool) → Bool) q =>
      if h : ∃ e, Concerns q.2 e then
        code q.2 h.choose h.choose_spec
          (point h.choose h.choose_spec.2.1 0 * part h.choose h.choose_spec.2.1 w)
      else fun _ => false)
    (fun q u v =>
      if h : ∃ e, Concerns q.2 e then
        [bitOf h.choose (Function.invFun (code q.2 h.choose h.choose_spec) u +
          Function.invFun (code q.2 h.choose h.choose_spec) v)]
      else languageOracle ((ExtensionOracle.multilinear (oracleOf b)).language ν) q)
    program T
  refine ⟨P, hdepth, fun x w hlen hlength => hrun x w _ hlen fun q hq => ?_⟩
  by_cases h : ∃ e, Concerns q.2 e
  · simp only [dite_eq_left h]
    set e := h.choose
    have he : Concerns q.2 e := h.choose_spec
    have hinv := Function.leftInverse_invFun (code q.2 e he).injective
    rw [hinv, hinv, languageOracle_apply]
    have hvalue : (ExtensionOracle.multilinear (oracleOf (withHalves b n x w))).value ν e.code
        e.point =
          (1 - point e he.2.1 0) * part e he.2.1 x + point e he.2.1 0 * part e he.2.1 w := by
      rw [value_multilinear_oracleOf _ ν _ _ he.2.1, eval_multilinearExtension_fin_succ]
      simp only [withHalves, Function.update_self, Fin.cons_zero, Fin.tail_cons, Bool.cond_false,
        Bool.cond_true, point, part]
    refine congrArg (· :: []) (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff]
    refine Iff.trans ?_ (iff_of_eq (congrArg (· ∈ _) he.1))
    rw [← hvalue]
    refine Iff.symm ?_
    exact encExtensionQuery.injective.mem_set_image.trans Iff.rfl
  · simp only [dite_eq_right h, languageOracle_apply]
    refine congrArg (· :: []) (decide_eq_decide.mpr
      (mem_language_oracleOf_congr ν q.2 fun e he => ?_))
    exact (Function.update_of_ne (fun hp => h ⟨e, he, hp, hlength q hq⟩) _ _).symm

/-- The verifier that a candidate gives relative to the oracle language `B`. -/
private noncomputable def verifier (candidate : ClockedOracleMachine) (B : Set (List Bool))
    (xr : List Bool × List Bool) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle B)
    (candidate.accept (encProd encBits encBits xr))

/-- Protocols of depth at most `D`, one for each of the `2 ^ m` random strings, that on every pair
of Boolean functions on `{0, 1} ^ n` tell for at least two thirds of the strings whether the two are
`true` at a common point, give a public-coin protocol for disjointness of `2 ^ n` bits of cost at
most `D`. -/
private theorem ecomplexityFun_disjointness_le_of_protocols {n m D : ℕ}
    (P : (Fin m → Bool) → Protocol ((Fin n → Bool) → Bool) ((Fin n → Bool) → Bool) Bool)
    (hdepth : ∀ r, (P r).depth ≤ D)
    (hmost : ∀ x w : (Fin n → Bool) → Bool, 2 * 2 ^ m ≤ 3 *
      (Finset.univ.filter fun r => (P r).run x w = decide (∃ u, x u = true ∧ w u = true)).card) :
    PublicCoin.ecomplexityFun (1 / 3)
      (disjointness : BitString (2 ^ n) → BitString (2 ^ n) → Bool) ≤ (D : ℕ) := by
  classical
  obtain ⟨index⟩ : Nonempty ((Fin n → Bool) ≃ Fin (2 ^ n)) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  let Q (r : Fin m → Bool) : Protocol (BitString (2 ^ n)) (BitString (2 ^ n)) Bool :=
    ((P r).comap (fun x u => x (index u)) fun w u => w (index u)).map not
  refine PublicCoin.ecomplexity_le_iff.mpr
    ⟨(PMF.uniformOfFintype (Fin m → Bool)).map Q, fun x _ w _ => ?_,
      PublicCoin.depth_le_iff.mpr fun R hR => ?_⟩
  · have hdisj : disjointness x w = !decide (∃ u : Fin n → Bool,
        x (index u) = true ∧ w (index u) = true) := by
      rw [Bool.eq_iff_iff]
      simp [disjointness, index.forall_congr_left]
    rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal, div_le_div_iff₀ (by positivity) three_pos,
      one_mul]
    set good := Finset.univ.filter fun r : Fin m → Bool =>
      (P r).run (fun u => x (index u)) (fun u => w (index u)) =
        decide (∃ u : Fin n → Bool, x (index u) = true ∧ w (index u) = true) with hgooddef
    have hbad : (Finset.univ.filter fun r => r ∈ Q ⁻¹'
        {R | ¬disjointness (x, w).1 (x, w).2 = R.run (x, w).1 (x, w).2}) = goodᶜ := by
      ext r
      simp only [Q, Protocol.run_map, Protocol.run_comap, hdisj, hgooddef,
        Set.preimage_ofPred_eq, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl]
      exact (by decide : ∀ a b : Bool, ¬(!a) = !b ↔ ¬b = a) _ _
    rw [hbad, Finset.card_compl]
    have hle := good.card_le_univ
    have hgood : 2 * 2 ^ m ≤ 3 * good.card := hmost _ _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle ⊢
    exact_mod_cast (by omega : (2 ^ m - good.card) * 3 ≤ 2 ^ m)
  · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hR
    exact_mod_cast (by simpa [Q] using hdepth r : (Q r).depth ≤ D)

/-- **No candidate decides every pair of halves.** For every candidate and polynomial and every
large `n`, if the candidate with `p n` random bits decides with bounded error, for every pair of
halves, whether they intersect, then disjointness of `2 ^ n` bits has too cheap a protocol. -/
private theorem eventually_exists_not_boundedErrorAt (candidate : ClockedOracleMachine)
    (p : Polynomial ℕ) (ν : FieldNaming) :
    ∀ᶠ n in Filter.atTop, ∀ b : ∀ n, (Fin n → Bool) → Bool,
      ∃ x w : (Fin n → Bool) → Bool,
        ¬BoundedErrorAt encBits p (verifier candidate
          ((ExtensionOracle.multilinear (oracleOf (withHalves b n x w))).language ν))
          (List.replicate n true) (decide (∃ u, x u = true ∧ w u = true)) := by
  -- the instance `1ⁿ` with its `p n` random bits is a word of length `2 n + 1 + p n`
  have hbound : PolynomiallyBounded fun n =>
      2 ^ 16 * (candidate.clock (2 * n + 1 + p.eval n) *
        (2 * (candidate.clock (2 * n + 1 + p.eval n) *
          candidate.clock (2 * n + 1 + p.eval n)))) + 2 ^ 12 := by
    fun_prop
  classical
  refine hbound.eventually_lt_two_pow.mono fun n hn b => ?_
  by_contra hall
  push Not at hall
  set L := candidate.clock (2 * n + 1 + p.eval n) with hL
  have hlength : p.eval (encBits (List.replicate n true)).length = p.eval n := by simp
  have hword (r : Fin (p.eval n) → Bool) :
      (encProd encBits encBits (List.replicate n true, List.ofFn r)).length =
        2 * n + 1 + p.eval n := by
    simp
  choose P hdepth hrun using fun r : Fin (p.eval n) → Bool =>
    exists_protocol_language ν b n L L
      (candidate.accept (encProd encBits encBits (List.replicate n true, List.ofFn r)))
  have hP (r : Fin (p.eval n) → Bool) (x w : (Fin n → Bool) → Bool) : (P r).run x w =
      verifier candidate ((ExtensionOracle.multilinear (oracleOf (withHalves b n x w))).language ν)
        (List.replicate n true, List.ofFn r) := by
    refine hrun r x w ?_ fun q hq => ?_
    · rw [hL, ← hword r]
      rw [ClockedOracleMachine.queriesWith_accept]
      exact candidate.length_queriesWith_run_le _ _
    · rw [hL, ← hword r]
      exact candidate.length_le_of_mem_queriesWith_run _ _ q
        (by simpa only [ClockedOracleMachine.queriesWith_accept] using hq)
  have hcost := ecomplexityFun_disjointness_le_of_protocols P hdepth fun x w => by
    have hgood := hall x w
    rw [BoundedErrorAt, hlength] at hgood
    simpa only [hP] using hgood
  have hlower := (PublicCoin.le_mul_ecomplexityFun_disjointness_add (2 ^ n)).trans
    (add_le_add_left (mul_le_mul_right hcost _) _)
  exact absurd hn (not_lt.mpr (by exact_mod_cast hlower))

/-- If the words of length `n + 1` are given by the halves `x` and `w`, then `1ⁿ` is in the
separating language exactly when the halves are `true` at a common point. -/
private theorem replicate_mem_unaryIntersectionLanguage_iff {c : ∀ n, (Fin n → Bool) → Bool}
    {n : ℕ} {x w : (Fin n → Bool) → Bool}
    (hc : c (n + 1) = fun z => bif z 0 then w (Fin.tail z) else x (Fin.tail z)) :
    List.replicate n true ∈ unaryIntersectionLanguage (oracleOf c) ↔
      ∃ u, x u = true ∧ w u = true := by
  have hhalf (t : Bool) (u : Fin n → Bool) :
      t :: List.ofFn u ∈ oracleOf c ↔ (bif t then w u else x u) = true := by
    rw [← List.ofFn_cons, ofFn_mem_oracleOf, hc]
    simp only [Fin.cons_zero, Fin.tail_cons]
  simp only [unaryIntersectionLanguage, Set.mem_ofPred_eq, List.length_replicate]
  rw [and_iff_right fun t ht => List.eq_of_mem_replicate ht]
  constructor
  · rintro ⟨u, hu, h0, h1⟩
    obtain ⟨v, rfl⟩ : ∃ v : Fin n → Bool, u = List.ofFn v :=
      ⟨fun j => u.get (j.cast hu.symm), List.ext_get (by simp [hu]) fun _ _ _ => by simp⟩
    exact ⟨v, (hhalf false v).mp h0, (hhalf true v).mp h1⟩
  · rintro ⟨v, h0, h1⟩
    exact ⟨_, List.length_ofFn, (hhalf false v).mpr h0, (hhalf true v).mpr h1⟩

open Classical in
/-- **Theorem 5.11(i) with its separating language** [AaronsonWigderson2009]: there is an oracle
language `A` such that under every naming of the finite fields the language
`unaryIntersectionLanguage A` is not in `BPP` relative to the language of the multilinear extension
of `A`. -/
theorem exists_unaryIntersectionLanguage_notMem_BPPWithOracle_multilinear :
    ∃ A : Set (List Bool), ∀ ν : FieldNaming, unaryIntersectionLanguage A ∉
      BPPWithOracle ((ExtensionOracle.multilinear A).language ν) encBits := by
  obtain ⟨ν₀⟩ : Nonempty FieldNaming := inferInstance
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (Block := fun n => (Fin n → Bool) → Bool)
    (fun _ _ => false)
    (fun (i : ClockedOracleMachine × Polynomial ℕ) c => ∃ n, ¬BoundedErrorAt encBits i.2
      (verifier i.1 ((ExtensionOracle.multilinear (oracleOf c)).language ν₀))
      (List.replicate n true)
      (decide (List.replicate n true ∈ unaryIntersectionLanguage (oracleOf c))))
    fun i b m hbm => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (eventually_exists_not_boundedErrorAt i.1 i.2 ν₀)
      set n := max N m with hn
      obtain ⟨x, w, hfail⟩ := hN n (le_max_left _ _) b
      set L := i.1.clock (2 * n + 1 + i.2.eval n) with hL
      refine ⟨max (n + 1) L, withHalves b n x w, fun k hk => ?_,
        fun k hk => Function.update_of_ne (by omega) _ _, fun c hc => ⟨n, fun h => hfail ?_⟩⟩
      · exact (Function.update_of_ne (show k ≠ n + 1 by omega) _ _).trans (hbm k (by omega))
      have hmember : decide (List.replicate n true ∈ unaryIntersectionLanguage (oracleOf c)) =
          decide (∃ u, x u = true ∧ w u = true) :=
        decide_eq_decide.mpr (replicate_mem_unaryIntersectionLanguage_iff
          ((hc (n + 1) (le_max_left _ _)).trans (Function.update_self ..)))
      rw [hmember] at h
      refine h.congr fun r => ?_
      refine (interpret_languageOracle_congr
        (i.1.accept (encProd encBits encBits (List.replicate n true, List.ofFn r)))
        fun q hq => ?_).1
      have hq' : q.2.length ≤ L := by
        refine (i.1.length_le_of_mem_queriesWith_run _ _ q
          (by simpa only [ClockedOracleMachine.queriesWith_accept] using hq)).trans_eq ?_
        rw [hL]
        congr 1
        simp
      exact mem_language_oracleOf_congr ν₀ q.2 fun e he => hc _
        ((he ▸ e.length_point_le_length).trans (hq'.trans (le_max_right _ _)))
  refine ⟨oracleOf b, fun ν hmem => ?_⟩
  rw [ExtensionOracle.language_multilinear_eq _ ν ν₀] at hmem
  obtain ⟨p, V, hV, hdecides⟩ := hmem
  obtain ⟨candidate, hcandidate⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  have hverifier : verifier candidate
      ((ExtensionOracle.multilinear (oracleOf b)).language ν₀) = V :=
    funext hcandidate
  obtain ⟨n, hn⟩ := hb (candidate, p)
  refine hn (hverifier ▸ ?_)
  by_cases h : List.replicate n true ∈ unaryIntersectionLanguage (oracleOf b)
  · rw [decide_eq_true h]
    exact (hdecides _).1 h
  · rw [decide_eq_false h]
    exact (hdecides _).2 h

/-- **Aaronson–Wigderson, Theorem 5.11(i)** [AaronsonWigderson2009]: there is an oracle language `A`
such that under every naming of the finite fields `NP` relative to `A` is not contained in `BPP`
relative to the language of the multilinear extension of `A`. So the inclusion `NP ⊆ BPP` does not
algebrize. -/
theorem exists_not_NPWithOracle_subset_BPPWithOracle_multilinear :
    ∃ A : Set (List Bool), ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆
      BPPWithOracle ((ExtensionOracle.multilinear A).language ν) encBits := by
  obtain ⟨A, h⟩ := exists_unaryIntersectionLanguage_notMem_BPPWithOracle_multilinear
  exact ⟨A, fun ν hsub => h ν (hsub (unaryIntersectionLanguage_mem_NPWithOracle A))⟩

end Cslib.Complexity
