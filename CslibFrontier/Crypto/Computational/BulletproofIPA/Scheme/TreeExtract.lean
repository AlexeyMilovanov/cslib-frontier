/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Extract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Pure-Scalar `4 ^ k`-Leaf Tree Extractor

Word-level realization of the recursive `4 ^ k`-leaf tree extractor `IPATree.extract` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPATreeNodeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPATreeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPATreeNodeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPATreeWord`: flat level-by-level word representation of
  a `4 ^ k`-leaf IPA transcript tree and its `enc_structure` encodings, together with
  `IPATree.toWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord`: uniform bottom-up pure-scalar extractor
  combining `ipaExtractStepWord` and `foldDecompVecWord` across all `k` levels.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaExtractTreeWord`: uniform
  `ComputableInPolyTime` certificate for `ipaExtractTreeWord` on arbitrary `IPATreeWord` inputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord_witness_spec`: when `ipaExtractTreeWord`
  returns `.witness wWord` on an accepting `IPATree`, `wWord` encodes a valid opening of `P` under
  `gens`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord_relation_spec`: when `ipaExtractTreeWord`
  returns `.relation relWord` on an accepting `IPATree`, `relWord` encodes a non-trivial
  `DLRelation gens`.

## Implementation notes

* `ipaExtractTreeWord` folds bottom-up over `tree.levels.reverse`, checking
  `4 * nodes.length = acc.length` at every level. Because each pass shrinks `acc.length` by a
  factor of `4` while doubling the per-entry vector-length bound `B`, the product `acc.length * B`
  remains bounded by `tree.leaves.length` at every step, giving a direct polynomial accumulator
  size bound for `ComputableInPolyTime.foldlWith_inv` on all inputs (including malformed trees).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA

/-! ### Word-level tree representation and encodings -/

/-- Word-level internal node of a `4 ^ k`-leaf IPA transcript tree: one halving round's cross
terms `(L, R)` and four natural-number challenges. -/
@[ext] structure IPATreeNodeWord where
  /-- Encoded cross-term commitments `(L, R)`. -/
  round : IPARoundWord
  /-- Four natural-number challenges for the four child subtrees. -/
  challenges : List ℕ
  deriving DecidableEq

/-- Flat level-by-level word representation of a `4 ^ k`-leaf IPA transcript tree: `levels` lists
internal nodes from root (`level 0`, `1` node) to depth `k - 1` (`4 ^ (k - 1)` nodes), and
`leaves` holds the `4 ^ k` leaf witness pairs `(finalA, finalB)` in left-to-right order. -/
@[ext] structure IPATreeWord where
  /-- Internal levels from root (`level 0`) to depth `k - 1`. -/
  levels : List (List IPATreeNodeWord)
  /-- Leaf witnesses `(finalA, finalB)` at depth `k`. -/
  leaves : List IPAWitnessWord
  deriving DecidableEq

/-- Bit-string encoding of `IPATreeNodeWord`. -/
enc_structure encIPATreeNodeWord : IPATreeNodeWord where
  round : encIPARoundWord,
  challenges : (encList encNat)

/-- Bit-string encoding of `IPATreeWord`. -/
enc_structure encIPATreeWord : IPATreeWord where
  levels : (encList (encList encIPATreeNodeWord)),
  leaves : (encList encIPAWitnessWord)

/-- Convert a typed `k`-round `IPATree` into its flat level-by-level `IPATreeWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPATree.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) :
    {k : ℕ} → IPATree (ZMod (F.order d)) (F.Carrier d) k → IPATreeWord
  | _, .leaf a b => ⟨[], [⟨[a.val], [b.val]⟩]⟩
  | _, .node round x _ children =>
    let s0 := (children 0).toWord F d
    let s1 := (children 1).toWord F d
    let s2 := (children 2).toWord F d
    let s3 := (children 3).toWord F d
    ⟨[⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩] ::
      List.zipWith (· ++ ·)
        (List.zipWith (· ++ ·) s0.levels s1.levels)
        (List.zipWith (· ++ ·) s2.levels s3.levels),
     (s0.leaves ++ s1.leaves) ++ (s2.leaves ++ s3.leaves)⟩

/-! ### Bottom-up word-level tree extractor -/

variable (F : PrimeOrderGroupFamily)

/-- If `r` is a relation, lift it at challenge `x` via `foldDecompVecWord`; otherwise return
`fallback`. -/
private def ipaUnfoldOrElse (d : F.Desc) (x : ℕ) (r fallback : IPAExtractResultWord) :
    IPAExtractResultWord :=
  if r.relation?.isSome then
    let rel := r.relation?.getD ⟨[], [], 0⟩
    .relation (F.foldDecompVecWord d x rel.a rel.b rel.z)
  else fallback

/-- Combine four child extraction results at an internal node `node`: lift the first child
relation via `foldDecompVecWord`, or combine four child witnesses via `ipaExtractStepWord`. -/
private def ipaExtractNodeWord (d : F.Desc) (node : IPATreeNodeWord)
    (r0 r1 r2 r3 : IPAExtractResultWord) : IPAExtractResultWord :=
  let step := F.ipaExtractStepWord d
    (node.challenges.getD 0 0) (node.challenges.getD 1 0)
    (node.challenges.getD 2 0) (node.challenges.getD 3 0)
    (r0.witness?.getD ⟨[], []⟩) (r1.witness?.getD ⟨[], []⟩)
    (r2.witness?.getD ⟨[], []⟩) (r3.witness?.getD ⟨[], []⟩)
  F.ipaUnfoldOrElse d (node.challenges.getD 0 0) r0
    (F.ipaUnfoldOrElse d (node.challenges.getD 1 0) r1
      (F.ipaUnfoldOrElse d (node.challenges.getD 2 0) r2
        (F.ipaUnfoldOrElse d (node.challenges.getD 3 0) r3 step)))

/-- One bottom-up extraction pass across a level of `nodes`, reducing `4 * nodes.length` child
results into `nodes.length` parent results (returning `[]` on length mismatch). -/
private def ipaExtractLevelWord (d : F.Desc) (acc : List IPAExtractResultWord)
    (nodes : List IPATreeNodeWord) : List IPAExtractResultWord :=
  let defRes : IPAExtractResultWord := .witness ⟨[], []⟩
  if 4 * nodes.length = acc.length then
    nodes.zipIdx.map fun p =>
      F.ipaExtractNodeWord d p.1
        (acc.getD (4 * p.2) defRes) (acc.getD (4 * p.2 + 1) defRes)
        (acc.getD (4 * p.2 + 2) defRes) (acc.getD (4 * p.2 + 3) defRes)
  else []

/-- Bottom-up pure-scalar extractor for a `4 ^ k`-leaf `IPATreeWord`. -/
def ipaExtractTreeWord (d : F.Desc) (tree : IPATreeWord) : IPAExtractResultWord :=
  let q := F.order d
  let init : List IPAExtractResultWord :=
    tree.leaves.map fun w => .witness ⟨[w.a.getD 0 0 % q], [w.b.getD 0 0 % q]⟩
  (tree.levels.reverse.foldl (F.ipaExtractLevelWord d) init).getD 0 (.witness ⟨[], []⟩)

/-- Extracting a `0`-round singleton leaf IPA transcript returns its modular witness directly. -/
theorem ipaExtractTreeWord_singleton (d : F.Desc) (a b : ℕ) :
    F.ipaExtractTreeWord d ⟨[], [⟨[a], [b]⟩]⟩ =
      .witness ⟨[a % F.order d], [b % F.order d]⟩ := by
  simp [ipaExtractTreeWord]

/-! ### Polynomial-time certification -/

private theorem ipaExtractNodeWord_isBounded (d : F.Desc) {n : ℕ} (node : IPATreeNodeWord)
    {r0 r1 r2 r3 : IPAExtractResultWord}
    (h0 : r0.IsBounded (F.order d) n) (h1 : r1.IsBounded (F.order d) n)
    (h2 : r2.IsBounded (F.order d) n) (h3 : r3.IsBounded (F.order d) n) :
    (F.ipaExtractNodeWord d node r0 r1 r2 r3).IsBounded (F.order d) (2 * n) := by
  cases r0 with
  | relation _ => exact F.foldDecompVecWord_isBounded d _ ⟨h0.a_length, h0.b_length⟩
  | witness _ =>
    cases r1 with
    | relation _ => exact F.foldDecompVecWord_isBounded d _ ⟨h1.a_length, h1.b_length⟩
    | witness _ =>
      cases r2 with
      | relation _ => exact F.foldDecompVecWord_isBounded d _ ⟨h2.a_length, h2.b_length⟩
      | witness _ =>
        cases r3 with
        | relation _ => exact F.foldDecompVecWord_isBounded d _ ⟨h3.a_length, h3.b_length⟩
        | witness _ => exact F.ipaExtractStepWord_isBounded d _ _ _ _ ⟨h0.a_length, h0.b_length⟩

@[local fun_prop]
private theorem computableInPolyTime_ipaUnfoldOrElse {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ} {r fallback : α → IPAExtractResultWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (hr : ComputableInPolyTime r enc encIPAExtractResultWord)
    (hfb : ComputableInPolyTime fallback enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => F.ipaUnfoldOrElse (d a) (x a) (r a) (fallback a))
      enc encIPAExtractResultWord := by
  have hrel? := computableInPolyTime_ipaExtractRelation? hr
  have hget : ComputableInPolyTime (fun a => (r a).relation?.getD ⟨[], [], 0⟩) enc
      encIPABasisDecompWord := by
    realize_ppt
  exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrel?)
    (computableInPolyTime_ipaExtractRelation.comp
      (F.computableInPolyTime_foldDecompVecWord hd hx (by realize_ppt) (by realize_ppt)
        (by realize_ppt))) hfb

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_ipaExtractStepWord

@[local fun_prop]
private theorem computableInPolyTime_ipaExtractNodeWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {node : α → IPATreeNodeWord}
    {r0 r1 r2 r3 : α → IPAExtractResultWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hnode : ComputableInPolyTime node enc encIPATreeNodeWord)
    (hr0 : ComputableInPolyTime r0 enc encIPAExtractResultWord)
    (hr1 : ComputableInPolyTime r1 enc encIPAExtractResultWord)
    (hr2 : ComputableInPolyTime r2 enc encIPAExtractResultWord)
    (hr3 : ComputableInPolyTime r3 enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => F.ipaExtractNodeWord (d a) (node a) (r0 a) (r1 a) (r2 a) (r3 a))
      enc encIPAExtractResultWord := by
  have hc (k : ℕ) : ComputableInPolyTime (fun a => (node a).challenges.getD k 0) enc encNat := by
    realize_ppt
  have hw {r : α → IPAExtractResultWord} (hr : ComputableInPolyTime r enc encIPAExtractResultWord) :
      ComputableInPolyTime (fun a => (r a).witness?.getD ⟨[], []⟩) enc encIPAWitnessWord := by
    realize_ppt
  have hstep := F.computableInPolyTime_ipaExtractStepWord hd (hc 0) (hc 1) (hc 2) (hc 3)
    (hw hr0) (hw hr1) (hw hr2) (hw hr3)
  exact F.computableInPolyTime_ipaUnfoldOrElse hd (hc 0) hr0
    (F.computableInPolyTime_ipaUnfoldOrElse hd (hc 1) hr1
      (F.computableInPolyTime_ipaUnfoldOrElse hd (hc 2) hr2
        (F.computableInPolyTime_ipaUnfoldOrElse hd (hc 3) hr3 hstep)))

private theorem computableInPolyTime_ipaExtractLevelWord :
    ComputableInPolyTime
      (fun p : (F.Desc × List IPAExtractResultWord) × List IPATreeNodeWord =>
        F.ipaExtractLevelWord p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc (encList encIPAExtractResultWord)) (encList encIPATreeNodeWord))
      (encList encIPAExtractResultWord) := by
  realize_ppt [ipaExtractLevelWord]

private theorem ipaExtractLevelWord_inv (d : F.Desc) (L : ℕ)
    (acc : List IPAExtractResultWord) (nodes : List IPATreeNodeWord)
    (hinv : ∃ B, 0 < B ∧ acc.length * B ≤ L ∧
      ∀ r ∈ acc, r.IsBounded (F.order d) B) :
    ∃ B', 0 < B' ∧ (F.ipaExtractLevelWord d acc nodes).length * B' ≤ L ∧
      ∀ r ∈ F.ipaExtractLevelWord d acc nodes, r.IsBounded (F.order d) B' := by
  obtain ⟨B, hB0, hBL, hbd⟩ := hinv
  dsimp only [ipaExtractLevelWord]
  split_ifs with hlen
  · refine ⟨2 * B, by omega, ?_, ?_⟩
    · simp only [List.length_map, List.length_zipIdx]
      nlinarith
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    have hidx : p.2 < nodes.length := by
      rw [List.length_zipIdx] at hi
      have hsnd := congrArg Prod.snd hpi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hsnd
      omega
    have hmem (t : ℕ) (ht : t < 4) : acc.getD (4 * p.2 + t) (.witness ⟨[], []⟩) ∈ acc := by
      have hlt : 4 * p.2 + t < acc.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact F.ipaExtractNodeWord_isBounded d p.1 (hbd _ (by simpa using hmem 0 (by decide)))
      (hbd _ (hmem 1 (by decide))) (hbd _ (hmem 2 (by decide))) (hbd _ (hmem 3 (by decide)))
  · exact ⟨1, by omega, by simp, fun _ h => by cases h⟩

/-- `ipaExtractTreeWord` is uniformly computable in polynomial time on all `IPATreeWord` inputs. -/
@[fun_prop]
theorem computableInPolyTime_ipaExtractTreeWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tree : α → IPATreeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htree : ComputableInPolyTime tree enc encIPATreeWord) :
    ComputableInPolyTime (fun a => F.ipaExtractTreeWord (d a) (tree a))
      enc encIPAExtractResultWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hL : ComputableInPolyTime (fun a => (tree a).leaves.length) enc encUnary := by realize_ppt
  have hql : PolyBounded (fun a => (enc a).length) (fun a => (F.order (d a)).bits.length) := by
    simpa only [encNat_apply] using hq.polyBounded_length
  let size : α → ℕ := fun a =>
    18 * (tree a).leaves.length * (2 * (encNat (F.order (d a))).length + 1) +
      (tree a).leaves.length * (6 * (encNat (F.order (d a))).length + 25)
  have hsize : PolyBounded (fun a => (enc a).length) size := by
    dsimp [size]
    growth_poly [hql]
  have hfold : ComputableInPolyTime (fun a =>
      (tree a).levels.reverse.foldl (F.ipaExtractLevelWord (d a))
        ((tree a).leaves.map fun w =>
          .witness ⟨[w.a.getD 0 0 % F.order (d a)], [w.b.getD 0 0 % F.order (d a)]⟩))
      enc (encList encIPAExtractResultWord) := by
    refine ComputableInPolyTime.foldlWith_inv (encP := F.encDesc)
      (encA := encList encIPATreeNodeWord) (encL := encList (encList encIPATreeNodeWord))
      (encB := encList encIPAExtractResultWord) (step := F.ipaExtractLevelWord)
      hd (by realize_ppt) (by realize_ppt) F.computableInPolyTime_ipaExtractLevelWord
      (fun a acc => ∃ B, 0 < B ∧ acc.length * B ≤ (tree a).leaves.length ∧
        ∀ r ∈ acc, r.IsBounded (F.order (d a)) B)
      (fun a => ⟨1, Nat.one_pos, by simp, fun r hr => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
        have hqp := (F.prime_order (d a)).pos
        exact ⟨by simp, by simp, fun _ h => by simp [List.mem_singleton.mp h, Nat.mod_lt _ hqp],
          fun _ h => by simp [List.mem_singleton.mp h, Nat.mod_lt _ hqp]⟩⟩)
      (fun a acc nodes _ hinv => F.ipaExtractLevelWord_inv (d a) _ acc nodes hinv)
      hsize (fun a acc ⟨B, hB0, hBL, hbd⟩ => ?_)
    have haccL : acc.length ≤ (tree a).leaves.length :=
      le_trans (Nat.le_mul_of_pos_right _ hB0) hBL
    have hlen := length_encList_le_mul encIPAExtractResultWord (le_refl acc.length) fun r hr =>
      length_encIPAExtractResultWord_le (hbd r hr)
    dsimp only [size]
    nlinarith
  exact (ComputableInPolyTime.listGetDWithInput hfold (.const 0) (.witness ⟨[], []⟩)).of_enc_eq
    fun _ => rfl

/-! ### Algebraic faithfulness and soundness specifications -/

private theorem ipaExtractLevelWord_append (d : F.Desc)
    (acc₁ acc₂ : List IPAExtractResultWord) (n₁ n₂ : List IPATreeNodeWord)
    (h₁ : 4 * n₁.length = acc₁.length) (h₂ : 4 * n₂.length = acc₂.length) :
    F.ipaExtractLevelWord d (acc₁ ++ acc₂) (n₁ ++ n₂) =
      F.ipaExtractLevelWord d acc₁ n₁ ++ F.ipaExtractLevelWord d acc₂ n₂ := by
  have hall : 4 * (n₁ ++ n₂).length = (acc₁ ++ acc₂).length := by
    simp only [List.length_append]
    omega
  simp only [ipaExtractLevelWord, hall, h₁, h₂, ↓reduceIte]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zipIdx, List.length_append] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hlt : i < n₁.length
  · have hget (t : ℕ) (ht : t < 4) :
        (acc₁ ++ acc₂).getD (4 * i + t) (.witness ⟨[], []⟩) =
          acc₁.getD (4 * i + t) (.witness ⟨[], []⟩) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 4 * i + t < acc₁.length)]
    have h0 : (acc₁ ++ acc₂).getD (4 * i) (.witness ⟨[], []⟩) =
        acc₁.getD (4 * i) (.witness ⟨[], []⟩) := by
      simpa using hget 0 (by decide)
    rw [List.getElem_append_left hlt, List.getElem_append_left (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  · have hge : n₁.length ≤ i := Nat.not_lt.mp hlt
    have hget (t : ℕ) (ht : t < 4) :
        (acc₁ ++ acc₂).getD (4 * i + t) (.witness ⟨[], []⟩) =
          acc₂.getD (4 * (i - n₁.length) + t) (.witness ⟨[], []⟩) := by
      have hidx : 4 * i + t - acc₁.length = 4 * (i - n₁.length) + t := by omega
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : acc₁.length ≤ 4 * i + t), hidx]
    have h0 : (acc₁ ++ acc₂).getD (4 * i) (.witness ⟨[], []⟩) =
        acc₂.getD (4 * (i - n₁.length)) (.witness ⟨[], []⟩) := by
      simpa using hget 0 (by decide)
    rw [List.getElem_append_right hge, List.getElem_append_right (by simpa using hge)]
    simp only [List.length_map, List.length_zipIdx, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem foldl_ipaExtractLevelWord_zip2 (d : F.Desc) :
    ∀ {k c : ℕ} (l₁ l₂ : List (List IPATreeNodeWord))
      (a₁ a₂ : List IPAExtractResultWord),
      (hl₁ : l₁.length = k) → (hl₂ : l₂.length = k) →
      a₁.length = c * 4 ^ k → a₂.length = c * 4 ^ k →
      (∀ i (hi : i < k),
        (l₁[i]'(by omega)).length = c * 4 ^ (k - 1 - i) ∧
        (l₂[i]'(by omega)).length = c * 4 ^ (k - 1 - i)) →
      (List.zipWith (· ++ ·) l₁ l₂).foldl (F.ipaExtractLevelWord d) (a₁ ++ a₂) =
        l₁.foldl (F.ipaExtractLevelWord d) a₁ ++ l₂.foldl (F.ipaExtractLevelWord d) a₂
  | 0, _, [], [], a₁, a₂, _, _, _, _, _ => rfl
  | k + 1, c, n₁ :: t₁, n₂ :: t₂, a₁, a₂, hl₁, hl₂, ha₁, ha₂, hlv => by
    have htop := hlv 0 (Nat.zero_lt_succ k)
    simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero] at htop
    have hm₁ : 4 * n₁.length = a₁.length := by
      rw [htop.1, ha₁, Nat.pow_succ]
      ring
    have hm₂ : 4 * n₂.length = a₂.length := by
      rw [htop.2, ha₂, Nat.pow_succ]
      ring
    have hlen (a : List IPAExtractResultWord) (ns : List IPATreeNodeWord)
        (hm : 4 * ns.length = a.length) (hn : ns.length = c * 4 ^ k) :
        (F.ipaExtractLevelWord d a ns).length = c * 4 ^ k := by
      simp only [ipaExtractLevelWord, hm, ↓reduceIte, List.length_map, List.length_zipIdx]
      exact hn
    simp only [List.zipWith_cons_cons, List.foldl_cons,
      F.ipaExtractLevelWord_append d a₁ a₂ n₁ n₂ hm₁ hm₂]
    exact foldl_ipaExtractLevelWord_zip2 d (c := c) t₁ t₂ _ _
      (by simpa using hl₁) (by simpa using hl₂)
      (hlen _ _ hm₁ htop.1) (hlen _ _ hm₂ htop.2) fun i hi => by
        simpa [Nat.sub_sub, Nat.add_comm] using hlv (i + 1) (Nat.succ_lt_succ hi)

private structure IPATreeWordShape (k : ℕ) (w : IPATreeWord) : Prop where
  levels_length : w.levels.length = k
  leaves_length : w.leaves.length = 4 ^ k
  level_length : ∀ i (hi : i < w.levels.length), w.levels[i].length = 4 ^ i

private theorem toWord_shape (d : F.Desc) :
    ∀ {k : ℕ} (t : IPATree (ZMod (F.order d)) (F.Carrier d) k),
      IPATreeWordShape k (t.toWord F d)
  | 0, .leaf _ _ => ⟨rfl, rfl, fun _ hi => by simp [IPATree.toWord] at hi⟩
  | k + 1, .node _ _ _ children => by
    have hs (j : Fin 4) := toWord_shape d (children j)
    refine ⟨by simp [IPATree.toWord, (hs 0).levels_length, (hs 1).levels_length,
      (hs 2).levels_length, (hs 3).levels_length], ?_, ?_⟩
    · simp only [IPATree.toWord, List.length_append, (hs 0).leaves_length, (hs 1).leaves_length,
        (hs 2).leaves_length, (hs 3).leaves_length, Nat.pow_succ]
      ring
    · intro i hi
      cases i with
      | zero => simp [IPATree.toWord]
      | succ j =>
        have hj : j < k := by
          simp only [IPATree.toWord, List.length_cons, List.length_zipWith, (hs 0).levels_length,
            (hs 1).levels_length, (hs 2).levels_length, (hs 3).levels_length, min_self] at hi
          omega
        simp only [IPATree.toWord, List.getElem_cons_succ, List.getElem_zipWith,
          List.length_append, (hs 0).level_length j ((hs 0).levels_length.symm ▸ hj),
          (hs 1).level_length j ((hs 1).levels_length.symm ▸ hj),
          (hs 2).level_length j ((hs 2).levels_length.symm ▸ hj),
          (hs 3).level_length j ((hs 3).levels_length.symm ▸ hj), Nat.pow_succ]
        ring

private theorem ipaExtractTreeFold_node (d : F.Desc) {k : ℕ}
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (children : Fin 4 → IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (hih : ∀ j : Fin 4,
      ((children j).toWord F d).levels.reverse.foldl (F.ipaExtractLevelWord d)
          (((children j).toWord F d).leaves.map fun w =>
            .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
        [F.ipaExtractTreeWord d ((children j).toWord F d)]) :
    ((IPATree.node round x hx children).toWord F d).levels.reverse.foldl
        (F.ipaExtractLevelWord d)
        (((IPATree.node round x hx children).toWord F d).leaves.map fun w =>
          .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
      [F.ipaExtractNodeWord d ⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩
        (F.ipaExtractTreeWord d ((children 0).toWord F d))
        (F.ipaExtractTreeWord d ((children 1).toWord F d))
        (F.ipaExtractTreeWord d ((children 2).toWord F d))
        (F.ipaExtractTreeWord d ((children 3).toWord F d))] := by
  have hs (j : Fin 4) := F.toWord_shape d (children j)
  let lv (j : Fin 4) := ((children j).toWord F d).levels.reverse
  let lf (j : Fin 4) := ((children j).toWord F d).leaves.map fun w =>
    IPAExtractResultWord.witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩
  have hlv (j : Fin 4) (i : ℕ) (hi : i < k) :
      ((lv j)[i]'(by simp [lv, (hs j).levels_length, hi])).length = 1 * 4 ^ (k - 1 - i) := by
    simp only [lv, List.getElem_reverse, one_mul]
    simpa [(hs j).levels_length] using
      (hs j).level_length (k - 1 - i) ((hs j).levels_length.symm ▸ (by omega : k - 1 - i < k))
  have hpair (a b : Fin 4) := F.foldl_ipaExtractLevelWord_zip2 d (c := 1)
    (lv a) (lv b) (lf a) (lf b)
    (by simp [lv, (hs a).levels_length]) (by simp [lv, (hs b).levels_length])
    (by simp [lf, (hs a).leaves_length]) (by simp [lf, (hs b).leaves_length])
    fun i hi => ⟨hlv a i hi, hlv b i hi⟩
  have hlf2 (a b : Fin 4) : (lf a ++ lf b).length = 2 * 4 ^ k := by
    simp only [List.length_append, lf, List.length_map, (hs a).leaves_length, (hs b).leaves_length]
    ring
  have h0123 := F.foldl_ipaExtractLevelWord_zip2 d (k := k) (c := 2)
    (List.zipWith (· ++ ·) (lv 0) (lv 1)) (List.zipWith (· ++ ·) (lv 2) (lv 3))
    (lf 0 ++ lf 1) (lf 2 ++ lf 3)
    (by simp [lv, (hs 0).levels_length, (hs 1).levels_length])
    (by simp [lv, (hs 2).levels_length, (hs 3).levels_length])
    (hlf2 0 1) (hlf2 2 3) fun i hi => by
      simp only [List.getElem_zipWith, List.length_append, hlv 0 i hi, hlv 1 i hi,
        hlv 2 i hi, hlv 3 i hi]
      omega
  have hrev (a b : Fin 4) : (List.zipWith (· ++ ·) ((children a).toWord F d).levels
      ((children b).toWord F d).levels).reverse = List.zipWith (· ++ ·) (lv a) (lv b) :=
    List.reverse_zipWith (by rw [(hs a).levels_length, (hs b).levels_length])
  have hrevAll : (List.zipWith (· ++ ·)
      (List.zipWith (· ++ ·) ((children 0).toWord F d).levels ((children 1).toWord F d).levels)
      (List.zipWith (· ++ ·) ((children 2).toWord F d).levels ((children 3).toWord F d).levels)
      ).reverse =
      List.zipWith (· ++ ·) (List.zipWith (· ++ ·) (lv 0) (lv 1))
        (List.zipWith (· ++ ·) (lv 2) (lv 3)) := by
    rw [List.reverse_zipWith (by simp only [List.length_zipWith, (hs 0).levels_length,
      (hs 1).levels_length, (hs 2).levels_length, (hs 3).levels_length]), hrev 0 1, hrev 2 3]
  simp only [IPATree.toWord, List.reverse_cons, List.map_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hrevAll]
  change F.ipaExtractLevelWord d
    ((List.zipWith (· ++ ·) (List.zipWith (· ++ ·) (lv 0) (lv 1))
      (List.zipWith (· ++ ·) (lv 2) (lv 3))).foldl (F.ipaExtractLevelWord d)
      ((lf 0 ++ lf 1) ++ (lf 2 ++ lf 3))) _ = _
  rw [h0123, hpair 0 1, hpair 2 3, hih 0, hih 1, hih 2, hih 3]
  simp [ipaExtractLevelWord]

private theorem ipaExtractTreeFold_toWord (d : F.Desc) :
    ∀ {k : ℕ} (t : IPATree (ZMod (F.order d)) (F.Carrier d) k),
      (t.toWord F d).levels.reverse.foldl (F.ipaExtractLevelWord d)
        ((t.toWord F d).leaves.map fun w =>
          .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
        [F.ipaExtractTreeWord d (t.toWord F d)]
  | 0, .leaf _ _ => by simp [ipaExtractTreeWord, IPATree.toWord]
  | _ + 1, .node round x hx children => by
    have hstep := F.ipaExtractTreeFold_node d round x hx children fun j =>
      ipaExtractTreeFold_toWord d (children j)
    dsimp only [ipaExtractTreeWord]
    rw [hstep]
    rfl

private theorem ipaExtractTreeWord_node (d : F.Desc) {k : ℕ}
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (children : Fin 4 → IPATree (ZMod (F.order d)) (F.Carrier d) k) :
    F.ipaExtractTreeWord d ((IPATree.node round x hx children).toWord F d) =
      F.ipaExtractNodeWord d ⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩
        (F.ipaExtractTreeWord d ((children 0).toWord F d))
        (F.ipaExtractTreeWord d ((children 1).toWord F d))
        (F.ipaExtractTreeWord d ((children 2).toWord F d))
        (F.ipaExtractTreeWord d ((children 3).toWord F d)) := by
  dsimp only [ipaExtractTreeWord]
  rw [F.ipaExtractTreeFold_node d round x hx children fun j =>
    F.ipaExtractTreeFold_toWord d (children j)]
  rfl

private theorem ipaUnfoldOrElse_spec (d : F.Desc) {k : ℕ}
    {gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))} {P : F.Carrier d}
    {x : (ZMod (F.order d))ˣ} {r fallback : IPAExtractResultWord}
    (hr : ∀ relWord, r = .relation relWord →
      ∃ rel : DLRelation (ipaFoldGenerators gens x), rel.coeffs.toWord = relWord)
    (hfb : ∀ wWord, r = .witness wWord →
      match fallback with
      | .witness wOut =>
        ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)), w.toWord = wOut ∧ ipaCommit gens w = P
      | .relation relWord => ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord) :
    match F.ipaUnfoldOrElse d x.val.val r fallback with
    | .witness wOut =>
      ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)), w.toWord = wOut ∧ ipaCommit gens w = P
    | .relation relWord => ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  cases r with
  | witness wWord => simpa [ipaUnfoldOrElse, IPAExtractResultWord.relation?] using hfb wWord rfl
  | relation relWord =>
    obtain ⟨rel, rfl⟩ := hr relWord rfl
    simpa [ipaUnfoldOrElse, IPAExtractResultWord.relation?, IPABasisDecomp.toWord,
      DLRelation.ofFold] using
      ⟨DLRelation.ofFold rel,
        (F.foldDecompVecWord_toWord d x rel.coeffs.a rel.coeffs.b rel.coeffs.z).symm⟩

private theorem ipaExtractTreeWord_spec (d : F.Desc) :
    ∀ {k : ℕ} (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
      (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d),
      t.Accepts gens P →
      match F.ipaExtractTreeWord d (t.toWord F d) with
      | .witness wWord =>
        ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧ ipaCommit gens w = P
      | .relation relWord =>
        ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord
  | 0, .leaf a b, gens, P, h => by
    have heq : F.ipaExtractTreeWord d ((IPATree.leaf a b).toWord F d) =
        .witness (⟨fun _ => a, fun _ => b⟩ : IPAWitness (ZMod (F.order d)) 1).toWord := by
      simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
    rw [heq]
    exact ⟨⟨fun _ => a, fun _ => b⟩, rfl, h⟩
  | k + 1, .node round x hx children, gens, P, h => by
    rw [F.ipaExtractTreeWord_node d round x hx children]
    have ih (j : Fin 4) := ipaExtractTreeWord_spec d (children j)
      (ipaFoldGenerators gens (x j)) (ipaFoldTarget P round (x j)) (h j)
    have hrel (j : Fin 4) (r : IPABasisDecompWord)
        (hj : F.ipaExtractTreeWord d ((children j).toWord F d) = .relation r) :
        ∃ rel : DLRelation (ipaFoldGenerators gens (x j)), rel.coeffs.toWord = r := by
      have ihj := ih j
      rwa [hj] at ihj
    have hwit (j : Fin 4) (w : IPAWitnessWord)
        (hj : F.ipaExtractTreeWord d ((children j).toWord F d) = .witness w) :
        ∃ tw : IPAWitness (ZMod (F.order d)) (2 ^ k), tw.toWord = w ∧
          ipaCommit (ipaFoldGenerators gens (x j)) tw = ipaFoldTarget P round (x j) := by
      have ihj := ih j
      rwa [hj] at ihj
    have hch (j : Fin 4) (n : ℕ) (hn : n = j.val) :
        (List.ofFn fun i : Fin 4 => (x i).val.val).getD n 0 = (x j).val.val := by
      subst hn
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
        Option.getD_some, Fin.eta]
    simp only [ipaExtractNodeWord, hch 0 0 rfl, hch 1 1 rfl, hch 2 2 rfl, hch 3 3 rfl]
    refine F.ipaUnfoldOrElse_spec d (hrel 0) fun w0 h0 =>
      F.ipaUnfoldOrElse_spec d (hrel 1) fun w1 h1 =>
        F.ipaUnfoldOrElse_spec d (hrel 2) fun w2 h2 =>
          F.ipaUnfoldOrElse_spec d (hrel 3) fun w3 h3 => ?_
    obtain ⟨tw0, rfl, hc0⟩ := hwit 0 w0 h0
    obtain ⟨tw1, rfl, hc1⟩ := hwit 1 w1 h1
    obtain ⟨tw2, rfl, hc2⟩ := hwit 2 w2 h2
    obtain ⟨tw3, rfl, hc3⟩ := hwit 3 w3 h3
    let tw : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k) := ![tw0, tw1, tw2, tw3]
    have htw (j : Fin 4) :
        ipaCommit (ipaFoldGenerators gens (x j)) (tw j) = ipaFoldTarget P round (x j) := by
      fin_cases j <;> assumption
    simp only [h0, h1, h2, h3, IPAExtractResultWord.witness?, Option.getD_some]
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val tw0.toWord tw1.toWord tw2.toWord tw3.toWord with
    | witness wWord =>
      obtain ⟨w, hw, hP, _⟩ := F.ipaExtractStepWord_witness_spec d gens P round x hx tw htw hext
      exact ⟨w, hw, hP⟩
    | relation relWord =>
      exact F.ipaExtractStepWord_relation_spec d gens P round x hx tw htw hext

/-- When `ipaExtractTreeWord` returns `.witness wWord` on an accepting `k`-round `IPATree`,
`wWord` encodes a valid opening of `P` under `gens`. -/
theorem ipaExtractTreeWord_witness_spec (d : F.Desc) {k : ℕ}
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (h : t.Accepts gens P) {wWord : IPAWitnessWord}
    (hext : F.ipaExtractTreeWord d (t.toWord F d) = .witness wWord) :
    ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧ ipaCommit gens w = P := by
  have hs := F.ipaExtractTreeWord_spec d t gens P h
  rwa [hext] at hs

/-- When `ipaExtractTreeWord` returns `.relation relWord` on an accepting `k`-round `IPATree`,
`relWord` encodes a non-trivial `DLRelation gens`. -/
theorem ipaExtractTreeWord_relation_spec (d : F.Desc) {k : ℕ}
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (h : t.Accepts gens P) {relWord : IPABasisDecompWord}
    (hext : F.ipaExtractTreeWord d (t.toWord F d) = .relation relWord) :
    ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  have hs := F.ipaExtractTreeWord_spec d t gens P h
  rwa [hext] at hs

/-! ### Inline non-vacuity witnesses -/

/-- Depth-`0` leaf extraction recovers the canonical single-entry witness, and `ipaExtractTreeWord`
is polynomial-time on `(d, tree)`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) (a b : ZMod (F.order d)) :
    F.ipaExtractTreeWord d ((IPATree.leaf (G := F.Carrier d) a b).toWord F d) =
      .witness ⟨[a.val], [b.val]⟩ ∧
    ComputableInPolyTime (fun p : F.Desc × IPATreeWord => F.ipaExtractTreeWord p.1 p.2)
      (encProd F.encDesc encIPATreeWord) encIPAExtractResultWord :=
  ⟨by simp [ipaExtractTreeWord, IPATree.toWord, Nat.mod_eq_of_lt (ZMod.val_lt _)],
    F.computableInPolyTime_ipaExtractTreeWord (by realize_ppt) (by realize_ppt)⟩

/-- Depth-`1` honest 4-leaf tree satisfies `IPATree.Accepts` and extracts `w.toWord`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ 1))
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (w : IPAWitness (ZMod (F.order d)) (2 ^ 1)) :
    let t : IPATree (ZMod (F.order d)) (F.Carrier d) 1 :=
      .node (ipaCrossTerms gens w) x hx fun j =>
        .leaf ((ipaFoldWitness (k := 0) w (x j)).a 0)
          ((ipaFoldWitness (k := 0) w (x j)).b 0)
    t.Accepts gens (ipaCommit gens w) ∧
      F.ipaExtractTreeWord d (t.toWord F d) = .witness w.toWord := by
  refine ⟨fun j => ?_, ?_⟩
  · have hweq : (⟨fun _ => (ipaFoldWitness (k := 0) w (x j)).a 0,
        fun _ => (ipaFoldWitness (k := 0) w (x j)).b 0⟩ :
        IPAWitness (ZMod (F.order d)) (2 ^ 0)) = ipaFoldWitness (k := 0) w (x j) := by
      ext i <;>
        · have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          rw [hi]
    simpa only [IPATree.Accepts, hweq] using ipaCommit_fold gens w (x j)
  · have hleaf (j : Fin 4) :
        F.ipaExtractTreeWord d ((IPATree.leaf (G := F.Carrier d)
          ((ipaFoldWitness (k := 0) w (x j)).a 0)
          ((ipaFoldWitness (k := 0) w (x j)).b 0)).toWord F d) =
          .witness (ipaFoldWitness (k := 0) w (x j)).toWord := by
      simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
    rw [F.ipaExtractTreeWord_node d (ipaCrossTerms gens w) x hx,
      hleaf 0, hleaf 1, hleaf 2, hleaf 3]
    simpa [ipaExtractNodeWord, ipaUnfoldOrElse, IPAExtractResultWord.relation?,
      IPAExtractResultWord.witness?] using
      F.ipaExtractStepWord_of_foldWitness d x hx w (fun j => ipaFoldWitness (k := 0) w (x j))
        (fun _ => rfl)

/-- Concrete `q = 11` distinct-square challenges (`1, 4, 9, 5`) together with a depth-`1`
accepting tree on degenerate zero generators whose inconsistent leaves force a `.relation` output.
-/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) :
    let x11 : Fin 4 → (ZMod 11)ˣ :=
      ![⟨1, 1, rfl, rfl⟩, ⟨2, 6, rfl, rfl⟩, ⟨3, 4, rfl, rfl⟩, ⟨4, 3, rfl, rfl⟩]
    let gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ 1) := ⟨0, 0, 0⟩
    let t : IPATree (ZMod (F.order d)) (F.Carrier d) 1 :=
      .node ⟨0, 0⟩ x hx fun j => if j = 0 then .leaf 1 0 else .leaf 0 0
    (Pairwise fun i j => (x11 i).val ^ 2 ≠ (x11 j).val ^ 2) ∧
      t.Accepts gens 0 ∧
      (F.ipaExtractTreeWord d (t.toWord F d)).relation?.isSome = true := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine ⟨fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs <;>
      simp only [IPATree.Accepts, ipaCommit, ipaFoldGenerators, ipaFoldTarget, leftHalf, rightHalf,
        Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
  · cases hext : F.ipaExtractTreeWord d
        ((IPATree.node ⟨0, 0⟩ x hx fun j =>
          if j = 0 then .leaf 1 0 else .leaf 0 0).toWord F d) with
    | relation _ => rfl
    | witness wOut =>
      exfalso
      have hleaf (j : Fin 4) :
          F.ipaExtractTreeWord d ((if j = 0 then IPATree.leaf (G := F.Carrier d) 1 0
            else .leaf 0 0).toWord F d) =
          .witness (⟨fun _ => if j = 0 then 1 else 0, fun _ => 0⟩ :
            IPAWitness (ZMod (F.order d)) (2 ^ 0)).toWord := by
        fin_cases j <;> simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
          Nat.mod_eq_of_lt (ZMod.val_lt _)]
      rw [F.ipaExtractTreeWord_node d ⟨0, 0⟩ x hx, hleaf 0, hleaf 1, hleaf 2, hleaf 3] at hext
      have hch (j : Fin 4) (n : ℕ) (hn : n = j.val) :
          (List.ofFn fun i : Fin 4 => (x i).val.val).getD n 0 = (x j).val.val := by
        subst hn
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
          Option.getD_some, Fin.eta]
      simp only [ipaExtractNodeWord, ipaUnfoldOrElse, IPAExtractResultWord.relation?,
        IPAExtractResultWord.witness?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some, hch 0 0 rfl, hch 1 1 rfl, hch 2 2 rfl, hch 3 3 rfl] at hext
      obtain ⟨w, _, _, hfold⟩ := F.ipaExtractStepWord_witness_spec d ⟨0, 0, 0⟩ 0 ⟨0, 0⟩ x hx
        (fun j => ⟨fun _ => if j = 0 then 1 else 0, fun _ => 0⟩)
        (fun _ => by
          simp only [ipaCommit, ipaFoldGenerators, ipaFoldTarget, leftHalf, rightHalf,
            Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]) hext
      have h0 := congrFun (congrArg IPAWitness.a (hfold 0)) 0
      have h1 := congrFun (congrArg IPAWitness.a (hfold 1)) 0
      have h2 := congrFun (congrArg IPAWitness.a (hfold 2)) 0
      simp only [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, Fin.val_zero, Nat.pow_zero,
        add_zero, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide]
        at h0 h1 h2
      have hxi (j : Fin 4) : (x j).val * (x j)⁻¹.val = 1 := Units.mul_inv (x j)
      have ha0 : w.a ⟨0, by omega⟩ = 0 := by
        have hmul : ((x 1).val ^ 2 - (x 2).val ^ 2) * w.a ⟨0, by omega⟩ = 0 := by
          linear_combination (x 2).val * h2 - (x 1).val * h1 -
            w.a ⟨1, by omega⟩ * (hxi 1 - hxi 2)
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hx (by decide)))
      have ha1 : w.a ⟨1, by omega⟩ = 0 := by
        rw [ha0, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (x 1)⁻¹.ne_zero
      rw [ha0, ha1, mul_zero, mul_zero, add_zero] at h0
      exact one_ne_zero h0

end Cslib.Crypto.PrimeOrderGroupFamily
