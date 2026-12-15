/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.List.AllSome
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import Mathlib.Data.List.GetD

/-!
# Programming correctness of Figure 7

Programming correctness of the construction of Figure 7 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (`Cslib.Crypto.ProgrammablePRF.parallel`): if the one-bit scheme is
correct, so is the construction, for every polynomially bounded number of output bits. This is
the correctness claim of Theorem 5.3. Its privacy claim,
`parallel_functionalProgPrivate_of_nonuniformRandomToRandom`, is in
`CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy`, whose module docstring lists
the theorem's deviations. The results entry `parallel-pprf` registers the privacy claim and
lists correctness among its corollaries.

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect`: programming correctness of
  Figure 7, with failure probability at most `outLen n · 2 ν n` for the correctness error `ν` of
  the one-bit scheme.

## The copies

The proof and the privacy proof of `…ParallelHybrids` draw the copies one at a time. Copy `k`
samples a master key and programs it at `x` to a bit `target k msk` that may depend on the key
(`progCopy`). `toOuterMeasure_mapM_progCopy_le` bounds the probability that some copy is
incorrect by `2 ε` per copy, for a bound `ε` on the correctness error at `x`: a key-dependent
target bit is covered by the correctness games at both bits. When every copy is correct
(`CopiesCorrect`), the programmed keys' first bits at `x` are the targets and the keys agree with
the master keys at every other valid point.
`eval_replicate_bind_zip_targets` rewrites `parallel`'s key generation and programming as this
traversal.

## Deviations from Theorem 5.3

* **Error.** The paper calls correctness easy to see and states no error. Here it is
  `outLen n · 2 ν n`, from the bound per copy that the privacy proof also uses; for the targets of
  `parallel`, which do not depend on the copy's key, `ν n` per copy would do.
* **Failed programming.** A copy whose programming outputs `⊥` makes programming output `⊥`, which
  counts as a failure of correctness.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type} (P : ProgrammablePRF MasterKey ProgKey)

/-! ### Words and traversals -/

section Auxiliary

open BitString

/-- Pairing a list with a word of the same length is pairing it with its indices and reading the
word there. -/
private theorem zip_eq_map_zip_range {α : Type} (keys : List α) (T : List Bool)
    (f : α → ℕ → Bool) (hlen : T.length = keys.length)
    (hT : ∀ k (hk : k < keys.length), T.getD k false = f keys[k] k) :
    keys.zip T = (keys.zip (List.range keys.length)).map (fun p => (p.1, f p.1 p.2)) := by
  refine List.ext_getElem (by simp [hlen]) fun k hk hk' => ?_
  have hkT : k < keys.length := by simp at hk; omega
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
  rw [← hT k hkT, List.getD_eq_getElem]

/-- Drawing keys and then a traversal over the keys paired with indices is a traversal that draws
each key with its call. -/
private theorem eval_replicate_bind_zip_mapM {α β γ ι : Type} (c : ProbComp α)
    (g : α → ι → ProbComp β) (l : List ι) (K : List α → List β → PMF γ) :
    (ProbComp.eval (OracleComp.replicate l.length c)).bind (fun keys =>
      (ProbComp.eval ((keys.zip l).mapM fun p => g p.1 p.2)).bind (K keys)) =
    (ProbComp.eval (l.mapM fun k => do
      let a ← c
      (a, ·) <$> g a k)).bind (fun pairs => K (pairs.map Prod.fst) (pairs.map Prod.snd)) := by
  induction l generalizing K with
  | nil => simp
  | cons k l ih =>
    simp only [List.length_cons, OracleComp.replicate_succ, List.mapM_cons, List.zip_cons_cons,
      List.map_cons, pmf_norm]
    peel_binds a b
    exact ih fun keys outs => K (a :: keys) (b :: outs)

/-- **Union bound over a traversal of `List.range L`.** -/
private theorem toOuterMeasure_mapM_range_exists_le {β : Type} (L : ℕ) (c : ℕ → ProbComp β)
    (bad : ℕ → Set β) {ε : ENNReal}
    (h : ∀ k < L, (ProbComp.eval (c k)).toOuterMeasure (bad k) ≤ ε) :
    (ProbComp.eval ((List.range L).mapM c)).toOuterMeasure
        {ys | ∃ k, ∃ hk : k < ys.length, ys[k] ∈ bad k} ≤ L * ε := by
  rw [ProbComp.eval_mapM_range, PMF.toOuterMeasure_map_apply]
  have hset : List.ofFn ⁻¹' {ys : List β | ∃ k, ∃ hk : k < ys.length, ys[k] ∈ bad k} =
      {w : Fin L → β | ∃ i : Fin L, w i ∈ bad i.val} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun ⟨k, hk, hw⟩ => ⟨⟨k, hk⟩, hw⟩, fun ⟨i, hw⟩ => ⟨i, i.isLt, hw⟩⟩
  rw [hset]
  refine (Probability.PMF.toOuterMeasure_piFin_exists_le _ (fun i => bad i.val)).trans ?_
  calc ∑ i : Fin L, (ProbComp.eval (c i)).toOuterMeasure (bad i)
      ≤ ∑ _i : Fin L, ε := Finset.sum_le_sum fun i _ => h i i.isLt
    _ = L * ε := by simp

end Auxiliary

/-! ### The copies -/

/-- One copy of the one-bit scheme: sample a master key and program it at `x` to a bit chosen
from the key. -/
noncomputable def progCopy (n : ℕ) (x : List Bool) (target : MasterKey → Bool) :
    ProbComp (MasterKey × Option ProgKey) := do
  let msk ← P.gen n
  (msk, ·) <$> P.prog n msk x [target msk]

/-- Every copy of a traversal of `progCopy` is correct: `List.allSome` collects the programmed
keys, whose first bits at `x` are the target bits of the copies' master keys, and which agree with
the master keys at every other valid point. -/
def CopiesCorrect (n : ℕ) (x : List Bool) (target : ℕ → MasterKey → Bool)
    (pairs : List (MasterKey × Option ProgKey)) : Prop :=
  ∃ keys, (pairs.map Prod.snd).allSome = some keys ∧
    pevalBits P n x keys = pairs.mapIdx (fun k pair => target k pair.1) ∧
    ∀ x', P.valid n x' = true → x' ≠ x →
      pevalBits P n x' keys = evalBits P n x' (pairs.map Prod.fst)

/-- A copy programmed at `x` to the bit `b` is correct: programming returned a key that is
correct in the sense of `correctnessGame` for this copy. -/
private def CopyCorrect (n : ℕ) (x : List Bool) (b : Bool) (msk : MasterKey) :
    Option ProgKey → Prop
  | none => False
  | some sk => P.peval n sk x = [b] ∧
      ∀ x', P.valid n x' = true → x' ≠ x → P.peval n sk x' = P.eval n msk x'

/-- A copy fails with probability at most `2 ε` when the correctness games at `x` for both bits
fail with probability at most `ε`, also when its target bit depends on its key: the failure event
at a key-dependent bit is covered by the failure events at both bits. -/
private theorem toOuterMeasure_progCopy_le {n : ℕ} {x : List Bool} {ε : ℝ≥0}
    (hε : ∀ b : Bool, Game.failProbability (ProbComp.eval (P.correctnessGame n x [b])) ≤ ε)
    (target : MasterKey → Bool) :
    (ProbComp.eval (progCopy P n x target)).toOuterMeasure
        {c | ¬ CopyCorrect P n x (target c.1) c.1 c.2} ≤ 2 * ε := by
  classical
  let h (b : Bool) (msk : MasterKey) : ENNReal :=
    (ProbComp.eval (P.prog n msk x [b])).toOuterMeasure {sk | ¬ CopyCorrect P n x b msk sk}
  have hgame (b : Bool) : ProbComp.eval (P.correctnessGame n x [b]) false =
      ∑' msk, ProbComp.eval (P.gen n) msk * h b msk := by
    simp only [correctnessGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_congr fun msk => congrArg _ ?_
    simp only [h, PMF.toOuterMeasure_apply]
    refine tsum_congr fun sk? => ?_
    cases sk? with
    | none => simp [CopyCorrect, Set.indicator]
    | some sk =>
      simp only [PMF.pure_apply, Set.indicator, Set.mem_ofPred_eq, CopyCorrect, mul_ite, mul_one,
        mul_zero, Bool.false_eq, decide_eq_false_iff_not]
      congr 1
  have hfail (b : Bool) : ProbComp.eval (P.correctnessGame n x [b]) false ≤ ε :=
    Game.failProbability_le_iff_apply_false_le.1 (hε b)
  calc (ProbComp.eval (progCopy P n x target)).toOuterMeasure
        {c | ¬ CopyCorrect P n x (target c.1) c.1 c.2}
      = ∑' msk, ProbComp.eval (P.gen n) msk * h (target msk) msk := by
        simp only [progCopy, ProbComp.eval_bind, ProbComp.eval_map, PMF.toOuterMeasure_bind_apply,
          PMF.toOuterMeasure_map_apply]
        rfl
    _ ≤ ∑' msk, ProbComp.eval (P.gen n) msk * (h false msk + h true msk) := by
        gcongr with msk
        cases target msk
        · exact le_self_add
        · exact le_add_self
    _ = ProbComp.eval (P.correctnessGame n x [false]) false +
          ProbComp.eval (P.correctnessGame n x [true]) false := by
        rw [hgame, hgame, ← tsum_add]
        simp only [mul_add]
    _ ≤ 2 * ε := by rw [two_mul]; exact add_le_add (hfail false) (hfail true)

/-- Copies that are all correct give `CopiesCorrect`. -/
private theorem copiesCorrect_of_forall {n : ℕ} {x : List Bool} {target : ℕ → MasterKey → Bool}
    {pairs : List (MasterKey × Option ProgKey)}
    (h : ∀ k (hk : k < pairs.length),
      CopyCorrect P n x (target k pairs[k].1) pairs[k].1 pairs[k].2) :
    CopiesCorrect P n x target pairs := by
  have hsome (k : ℕ) (hk : k < pairs.length) : ∃ sk, pairs[k].2 = some sk := by
    have hc := h k hk
    cases hp : pairs[k].2 with
    | none => rw [hp] at hc; exact hc.elim
    | some sk => exact ⟨sk, rfl⟩
  obtain ⟨keys, hkeys⟩ : ∃ keys, (pairs.map Prod.snd).allSome = some keys :=
    List.exists_allSome_eq_some_iff.2 fun o ho => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ho
      simpa using hsome k (by simpa using hk)
  have hmap := List.allSome_eq_some_iff_eq_map.1 hkeys
  have hlen : keys.length = pairs.length := by simpa using (congrArg List.length hmap).symm
  have hget (k : ℕ) (hk : k < pairs.length) :
      CopyCorrect P n x (target k pairs[k].1) pairs[k].1 (some (keys[k]'(hlen ▸ hk))) := by
    have hk' : k < keys.length := hlen ▸ hk
    have hpk : pairs[k].2 = some keys[k] := by simpa [hk, hk'] using congrArg (·[k]?) hmap
    exact hpk ▸ h k hk
  refine ⟨keys, hkeys, List.ext_getElem (by simp [pevalBits, hlen]) fun k hk _ => ?_,
    fun x' hx' hne => List.ext_getElem (by simp [pevalBits, evalBits, hlen]) fun k hk _ => ?_⟩
  · have hk' : k < pairs.length := by simpa [pevalBits, hlen] using hk
    simp [pevalBits, (hget k hk').1]
  · have hk' : k < pairs.length := by simpa [pevalBits, hlen] using hk
    simp [pevalBits, evalBits, (hget k hk').2 x' hx' hne]

/-- **The copies are all correct except with probability `L · 2 ε`.** In a traversal of `L`
copies, each sampling a master key and programming it at the point `x` to a bit chosen from the
key, the probability that some copy is incorrect is at most `L` times `2 ε`, when the one-bit
scheme's correctness games at `x` for both bits fail with probability at most `ε`. -/
theorem toOuterMeasure_mapM_progCopy_le {n : ℕ} {x : List Bool} {ε : ℝ≥0}
    (hε : ∀ b : Bool, Game.failProbability (ProbComp.eval (P.correctnessGame n x [b])) ≤ ε)
    (L : ℕ) (target : ℕ → MasterKey → Bool) :
    (ProbComp.eval ((List.range L).mapM fun k => progCopy P n x (target k))).toOuterMeasure
      {pairs | ¬ CopiesCorrect P n x target pairs} ≤ L * (2 * ε) := by
  refine (PMF.toOuterMeasure_mono _ ?_).trans (toOuterMeasure_mapM_range_exists_le L _
    (fun k => {c | ¬ CopyCorrect P n x (target k c.1) c.1 c.2})
    fun k _ => toOuterMeasure_progCopy_le P hε (target k))
  rintro pairs ⟨hbad, -⟩
  by_contra hnone
  exact hbad (copiesCorrect_of_forall P fun k hk => by_contra fun hk' => hnone ⟨k, hk, hk'⟩)

/-- `parallel`'s key generation followed by programming at a target word computed bitwise from
the keys is a traversal of `progCopy`: drawing `L` keys, then programming each with its target
bit, is drawing each key with its call. -/
theorem eval_replicate_bind_zip_targets {α β γ : Type} (c : ProbComp α) (L : ℕ)
    (T : List α → List Bool) (f : α → ℕ → Bool)
    (hT : ∀ keys : List α, keys.length = L →
      (T keys).length = L ∧ ∀ k (hk : k < keys.length), (T keys).getD k false = f keys[k] k)
    (g : α × Bool → ProbComp β) (K : List α → List β → PMF γ) :
    (ProbComp.eval (OracleComp.replicate L c)).bind (fun keys =>
      (ProbComp.eval ((keys.zip (T keys)).mapM g)).bind (K keys)) =
    (ProbComp.eval ((List.range L).mapM fun k => do
      let a ← c
      (a, ·) <$> g (a, f a k))).bind
        (fun pairs => K (pairs.map Prod.fst) (pairs.map Prod.snd)) := by
  have hfuse := eval_replicate_bind_zip_mapM c (fun a k => g (a, f a k)) (List.range L) K
  rw [List.length_range] at hfuse
  rw [← hfuse]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hlen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).1
  obtain ⟨hTlen, hTget⟩ := hT keys hlen
  rw [zip_eq_map_zip_range keys (T keys) f (hTlen.trans hlen.symm) hTget, hlen, List.mapM_map]
  rfl

/-- **Pointwise concrete programming-correctness bound for `parallel P outLen`:** if both
single-bit correctness games of `P` at `(n, x)` fail with probability at most `ν`, then
`(P.parallel outLen).correctnessGame n x v` fails with probability at most `outLen n * (2 * ν)`. -/
theorem failProbability_parallel_correctnessGame_le (outLen : ℕ → ℕ)
    {n : ℕ} {x v : List Bool} (hv : v.length = outLen n) {ν : ℝ≥0}
    (hcor : ∀ b : Bool, Game.failProbability (ProbComp.eval (P.correctnessGame n x [b])) ≤ ν) :
    Game.failProbability (ProbComp.eval ((P.parallel outLen).correctnessGame n x v)) ≤
      (outLen n : ℝ≥0) * (2 * ν) := by
  classical
  rw [Game.failProbability_le_iff_apply_false_le]
  simp only [correctnessGame, parallel, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun pad _ => ?_
  set T := BitString.listXor (outLen n) [v, pad] with hT
  rw [eval_replicate_bind_zip_targets (P.gen n) (outLen n) (fun _ => T) (fun _ k => T.getD k false)
    (fun _ _ => ⟨by simp [T], fun _ _ => rfl⟩)]
  refine (Probability.PMF.map_apply_le_toOuterMeasure _ _ _ fun pairs hsupp hbad => ?_).trans
    ((toOuterMeasure_mapM_progCopy_le P hcor (outLen n) fun k _ => T.getD k false).trans
      (by push_cast; exact le_rfl))
  rintro ⟨keys, hkeys, hpx, hpx'⟩
  have hlen : pairs.length = outLen n := by
    simpa using ((ProbComp.mem_support_mapM_iff _ _ _).mp hsupp).length_eq.symm
  have hTk : pairs.mapIdx (fun k _ => T.getD k false) = T :=
    List.ext_getElem (by simp [T, hlen]) fun k _ _ => by
      rw [List.getElem_mapIdx, List.getD_eq_getElem]
  simp only [hkeys, Option.map_some] at hbad
  refine of_decide_eq_false hbad ⟨?_, fun x' hx' hne => ?_⟩
  · change BitString.listXor (outLen n) [pevalBits P n x keys, pad] = v
    rw [hpx, hTk, hT, BitString.listXor_pair_comm, BitString.listXor_pair_comm _ v,
      BitString.listXor_pair_self_left_of_length _ hv]
  · change BitString.listXor (outLen n) [pevalBits P n x' keys, pad] =
      BitString.listXor (outLen n) [evalBits P n x' (pairs.map Prod.fst), pad]
    rw [hpx' x' hx' hne]

/-- **Programming correctness of Figure 7**, the correctness claim of Theorem 5.3 of
[GhoshalZhouShiPeng2025]; its privacy claim is
`parallel_functionalProgPrivate_of_nonuniformRandomToRandom`. If the one-bit scheme `P` satisfies
programming correctness, so does `parallel P outLen` for every polynomially bounded number of
output bits.

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits,
polynomially many by hypothesis. The construction fails at most with probability
`outLen n · 2 ν n` for the correctness error `ν` of `P`, counting a copy's `⊥`; this is negligible,
hence below one for all large `n`. -/
theorem parallel_programmingCorrect (outLen : ℕ → ℕ) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) (houtLen : PolynomiallyBounded outLen) :
    (P.parallel outLen).ProgrammingCorrect := by
  obtain ⟨ν, hν, hbound⟩ := hcorrect
  exact ⟨fun n => (outLen n : ℝ≥0) * (2 * ν n), by negligible, fun n x v hx hv =>
    failProbability_parallel_correctnessGame_le P outLen hv fun b =>
      hbound n x [b] hx (by simp [hbit])⟩

end ProgrammablePRF

end Cslib.Crypto
