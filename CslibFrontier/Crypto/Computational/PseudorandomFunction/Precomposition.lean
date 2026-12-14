/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Tactic.RealizePPT

/-!
# Pseudorandom functions under injective precomposition

An efficiently computable injection into the valid query domain of a secure word PRF preserves
pseudorandomness. The reduction forwards valid queries and rejects malformed requests. Its
ideal oracle rekeys the memo table, preserving the answers to repeated queries.

## Main definitions

* `Cslib.Crypto.PRF.reduction`: explicit query-translating function-oracle precomposition reduction.

## Main results

* `Cslib.Crypto.PRF.reduction_apply`, `Cslib.Crypto.PRF.isQueryBounded_reduction`,
  `Cslib.Crypto.PRF.isOraclePPT_reduction`, `Cslib.Crypto.PRF.ideal_reduction`,
  `Cslib.Crypto.PRF.real_reduction`: characterizing simulation equation, query-budget
  preservation, uniform strict oracle-PPT certificate, and ideal/real game identities for
  `PRF.reduction`.
* `Cslib.Crypto.PRF.nonemptyBlockWordValid_pad10star`: padding validity into nonempty aligned
  blocks.
* `Cslib.Crypto.PseudorandomFunctionOn.precompose_injective`: security over a general word domain.
* `Cslib.Crypto.PseudorandomFunctionOn.restrict`: domain restriction to an efficiently recognized
  subdomain.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding`:
  deterministic prefix-free encoding composition.
* `Cslib.Crypto.PseudorandomFunctionOn.toBitwise`: Theorem 6.10 ([BonehShoup2023], Version 0.6,
  §6.8, printed pp. 239–240) in the word model with bit blocks.

The key and output widths may differ from the block width. The security parameter is the key
length. Block sequences are represented by their concatenated bits, with a positive block width
and at most the prescribed number of blocks. The source's example padding adds a `true` bit and
enough `false` bits to reach the next block boundary.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encProd)

/-- Query-translating function-oracle precomposition reduction: forwards valid requests via
`encode n` (returning full replies) and answers invalid requests with `[]`. -/
def reduction (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (A : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (precomposeFunctionOracleQuery (valid n) (encode n) id) (A n aux)

/-- Characterizing equation unfolding `PRF.reduction` as guarded query-forwarding simulation. -/
theorem reduction_apply (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    reduction valid encode A n aux =
      ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          if valid n req.2 then ProbOracleComp.query ((), encode n req.2) else pure [])
        (A n aux) := by
  refine congrArg (fun f => ProbOracleComp.simulate f (A n aux)) (funext fun req => ?_)
  simp only [precomposeFunctionOracleQuery, id_map]

/-- `reduction` preserves every per-call external query bound `q`. -/
theorem isQueryBounded_reduction (valid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (A : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (A n aux).IsQueryBounded q) :
    (reduction valid encode A n aux).IsQueryBounded q := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hq
  unfold precomposeFunctionOracleQuery
  split
  · simpa only [OracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encode n req.2)
  · exact .pure _ 1

/-- Polynomial-time domain checking and encoding certify `reduction` as uniform strict
`IsOraclePPT`. -/
theorem isOraclePPT_reduction {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (reduction valid encode A) := by
  let requestInput := encProd (encProd encUnary encBits) (encProd encUnit encBits)
  have hInput : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Unit × List Bool) => (p.1.1, p.2.2))
      requestInput (encProd encUnary encBits) := by
    dsimp only [requestInput]
    fun_prop
  have hEncoded : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Unit × List Bool) => ((), encode p.1.1 p.2.2))
      requestInput (encProd encUnit encBits) :=
    (ComputableInPolyTime.const ()).prod (hencode.comp hInput)
  simpa only [reduction, precomposeFunctionOracleQuery, id_map'] using
    (hA.on.simulate_guardedQueries (hvalid.comp hInput) hEncoded).isOraclePPT

/-- `reduction` preserves the ideal PRF experiment whenever `encode n` is injective on valid
requests and maps them into `targetValid n`. -/
theorem ideal_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (hi : Set.InjOn (encode n) {q | valid n q = true})
    (ht : ∀ query, valid n query = true → targetValid n (encode n query) = true) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      ProbComp.eval (prfIdealGameOn targetValid outLen (reduction valid encode A) n) :=
  eval_prfIdealGameOn_injective_precomposition hi ht (fun _ _ => rfl) A

/-- `reduction` preserves the real PRF experiment whenever `encode n` maps valid requests into
`targetValid n`. -/
theorem real_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (F : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ)
    (ht : ∀ query, valid n query = true → targetValid n (encode n query) = true) :
    ProbComp.eval (prfRealGameOn valid (fun key q => F key (encode key.length q)) A n) =
      ProbComp.eval (prfRealGameOn targetValid F (reduction valid encode A) n) :=
  eval_prfRealGameOn_precomposition ht (fun _ _ _ _ => rfl) A

private theorem precompose {Admissible : OracleDistinguisher → Prop}
    {valid guard targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hpolyTime : ComputableInPolyTime (fun pair => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, targetValid key.length query = true →
      (F key query).length = outLen key.length)
    (hsecure : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfRealGameOn targetValid F adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn targetValid outLen adversary n))
      Admissible)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (haccept : ∀ n query, valid n query = true → guard n query = true)
    (hreflect : ∀ n query, guard n query = true → targetValid n (encode n query) = valid n query)
    (hi : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hB : ∀ A, IsOraclePPT encBool A → Admissible (reduction guard encode A)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) where
  polyTime := by realize_ppt
  length_eq key query hquery :=
    hlen key _ ((hreflect _ _ (haccept _ _ hquery)).trans hquery)
  secure := by
    intro A hA
    refine negligible_of_le (hsecure _ (hB A hA)) fun n => ?_
    have hideal : ProbComp.eval (prfIdealGameOn valid outLen A n) =
        ProbComp.eval (prfIdealGameOn targetValid outLen (reduction guard encode A) n) :=
      eval_prfIdealGameOn_injective_precomposition_of_guard
        (hi n) (haccept n) (hreflect n) A
    have hreal : ProbComp.eval (prfRealGameOn valid (fun key word => F key (encode key.length word))
        A n) = ProbComp.eval (prfRealGameOn targetValid F (reduction guard encode A) n) :=
      eval_prfRealGameOn_precomposition_of_guard (read := fun _ => id) (haccept n) (hreflect n)
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) A
    simp only [hreal, hideal, le_refl]

/-- An efficient injection from a recognized word domain to the valid query domain of a PRF
preserves pseudorandomness. The strict oracle-PPT simulation rejects invalid queries with empty
replies and gives repeated queries consistent answers. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {query | valid n query = true}) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) :=
  precompose (guard := valid) hF.polyTime hF.length_eq hF.secure hencode (fun _ _ h => h)
    (fun n query h => (ht n query h).trans h.symm) hi
    (fun _ => isOraclePPT_reduction hvalid hencode)

/-- Restricting a secure word PRF to an efficiently recognized subdomain preserves
pseudorandomness. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.restrict
    {valid targetValid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hsub : ∀ n query, valid n query = true → targetValid n query = true) :
    PseudorandomFunctionOn valid outLen F :=
  hF.precompose_injective (encode := fun _ query => query) hvalid
    (ComputableInPolyTime.snd encUnary encBits) hsub (fun _ => Function.injective_id.injOn)

/-- Prefix-free precomposition with an efficiently recognized forwarding domain. The guard
allows all valid source queries. The target domain decides final validity for forwarded queries,
so rejection at the target returns the same empty reply as rejection at the source. Only valid
source words must have prefix-free encodings. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding_of_guard
    {valid guard targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn targetValid outLen F)
    (hguard : ComputableInPolyTime (fun p => guard p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (haccept : ∀ n query, valid n query = true → guard n query = true)
    (hreflect : ∀ n query, guard n query = true → targetValid n (encode n query) = valid n query)
    (hprefix : ∀ n, IsPrefixFreeEncoding (fun q : {q // valid n q = true} => encode n q.val)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) := by
  refine precompose hF.polyTime hF.length_eq hF.secure hencode haccept hreflect ?_ ?_
  · intro n x hx y hy heq
    have hxy : (⟨x, hx⟩ : {q // valid n q = true}) = ⟨y, hy⟩ :=
      (hprefix n).injective heq
    exact congrArg Subtype.val hxy
  · intro A hA
    refine ⟨isOraclePPT_reduction hguard hencode hA, ?_⟩
    intro n oracle _ _ result hr x hx hxValid y hy hyValid hne hpre
    have hQueries := ProbOracleComp.queriesSatisfy_simulate
      (fun request => queriesSatisfy_precomposeFunctionOracleQuery
        (valid := guard n) (encode := encode n) (read := id)
        (P := fun word => ∃ input, guard n input = true ∧ encode n input = word)
        (fun h => ⟨request.2, h, rfl⟩)) (A n [])
    obtain ⟨a, ha, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hx
    obtain ⟨b, hb, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hy
    have haValid := (hreflect n a ha).symm.trans hxValid
    have hbValid := (hreflect n b hb).symm.trans hyValid
    exact hne ((hprefix n).isPrefixFree_range _
      ⟨⟨a, haValid⟩, rfl⟩ _ ⟨⟨b, hbValid⟩, rfl⟩ hpre)

/-- Word-model composition lemma toward [BonehShoup2023], v0.6, §6.6, Theorem 6.8
(printed p. 235). The independent source check and registration of the cited result are tracked
in #5801.

Encode each valid message into a nonempty word in the target domain, representing a block
sequence by its concatenated bits. The reduction forwards only encodings of valid messages, so
its oracle queries are prefix-free. It forwards full replies and uses the adversary's oracle-PPT
clock to bound their inspection. The real and ideal game laws are preserved exactly,
including repeated valid queries and empty replies to malformed queries. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hprefix : ∀ n, IsPrefixFreeEncoding (fun q : {q // valid n q = true} => encode n q.val)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) :=
  hF.precompose_prefixFreeEncoding_of_guard (guard := valid) hvalid hencode
    (fun _ _ h => h) (fun n query h => (ht n query h).trans h.symm) hprefix

/-- The collision reductions require positive width on every admitted word. -/
@[expose] def positiveBlockDomain (width : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (n : ℕ) (word : List Bool) : Bool :=
  decide (0 < width n) && valid n word

/-- Guard a polynomial-time word domain by positive block width. -/
theorem computableInPolyTime_positiveBlockDomain
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (fun p : ℕ × List Bool => positiveBlockDomain width valid p.1 p.2)
      (encProd encUnary encBits) encBool := by
  realize_ppt [positiveBlockDomain]

/-- An accepted word has positive block width and lies in the original domain. -/
theorem positiveBlockDomain_spec {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {word : List Bool} (h : positiveBlockDomain width valid n word = true) :
    0 < width n ∧ valid n word = true :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

/-- Test whether the bit length fits the block limit. At width zero all words are rejected. -/
@[expose] def boundedBitWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  decide (0 < blockWidth n ∧ word.length ≤ blockWidth n * maxBlocks n)

/-- `BitString.pad10star` maps valid bounded bit words into `nonemptyBlockWordValid` with one
extra block. -/
theorem nonemptyBlockWordValid_pad10star {blockWidth maxBlocks : ℕ → ℕ} {n : ℕ}
    {word : List Bool} (hword : boundedBitWordValid blockWidth maxBlocks n word = true) :
    nonemptyBlockWordValid blockWidth (fun n => maxBlocks n + 1) n
      (BitString.pad10star (blockWidth n) word) = true := by
  obtain ⟨hpos, hlen⟩ := of_decide_eq_true hword
  refine nonemptyBlockWordValid_spec.mpr ⟨?_, BitString.dvd_length_pad10star hpos word, ?_⟩
  · rw [BitString.length_pad10star hpos]
    exact Nat.mul_pos (Nat.succ_pos _) hpos
  · rw [BitString.length_pad10star hpos]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_of_le_mul hlen))

/-- Theorem 6.10 ([BonehShoup2023], v0.6, §6.8, printed pp. 239–240) for concatenated bit
blocks. With positive block width, a secure PRF on nonempty aligned words of up to
`maxBlocks n + 1` blocks yields a secure PRF on arbitrary bit words of length at most
`blockWidth n * maxBlocks n`. The block width and limit use unary inputs and outputs. At a
parameter with zero block width the derived game rejects all queries. The encoding uses the
delimiter padding from the source. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.toBitwise {blockWidth maxBlocks outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn
      (nonemptyBlockWordValid blockWidth (fun n => maxBlocks n + 1)) outLen F)
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hblocks : ComputableInPolyTime maxBlocks encUnary encUnary) :
    PseudorandomFunctionOn (boundedBitWordValid blockWidth maxBlocks) outLen
      (fun key word => F key (BitString.pad10star (blockWidth key.length) word)) := by
  refine hF.precompose_injective ?_ ?_
    (fun _ _ hword => nonemptyBlockWordValid_pad10star hword)
    (fun n => (BitString.pad10star_injective (blockWidth n)).injOn)
  · realize_ppt [boundedBitWordValid]
  · realize_ppt [BitString.pad10star]

end Cslib.Crypto.PRF
