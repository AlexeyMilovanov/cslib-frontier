/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.HamPathIPUpper
import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPLower
import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-`k` Exponential Lower Bound for `hamPathIP` and Semantic Read-Once vs. Read-`k` Separation

Proves the exponential lower bound for every syntactic read-`k` `NBP` computing `hamPathIP m` or
`!hamPathIP m` (`2 ^ (m / (2600 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)` for all `k ≥ 1`
and `m ≥ 2600 * 4 ^ k`), combining it with `hamPathIP_upper_bound` to establish the all-`k`
exponential separation between semantic read-once `NBP` (`NBP.IsSemanticReadK 1`) and syntactic
read-`k` `NBP ∪ coNBP`.

## Main results

* `Cslib.BranchingPrograms.hamPathIP_semanticReadOne_nbp_vs_readK_nbp`: pairs the polynomial-size
  semantic read-once `NBP` upper bound for `hamPathIP m` with the all-`k` exponential lower bound
  against syntactic read-`k` `NBP ∪ coNBP`.

## Implementation notes

* The lower-bound reduction mirrors `matchingIP_readK_nbp_coNbp_lower_bound`, with one extra
  boundary-pinning step: each foot pair in `Fin (2 * m)` is restricted to the inner `2 * (m - 2)`
  vertices `{2, …, 2m - 3}` (`shiftInner` / `restrictInner`), a high-crossing matching `μ'` is
  selected on those inner vertices via `exists_perfectMatching_crossEdges_ge`, and `μ'` is extended
  to `μ : PerfMatch m` fixing `0 ↔ 1` and `(2m - 2) ↔ (2m - 1)` (`extendInnerPermMatch`).
* Any such boundary-pinned matching embeds into a directed Hamiltonian path `0 → 1 → ⋯ → 2m - 1`
  (`hamPathIP_of_path_perm`), reducing the `y`-slice of `hamPathIP m` to `permIP μ` so
  `two_pow_sub_one_le_feet_of_permIP_cover` closes the lower bound.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Embedding boundary-pinned perfect matchings into Hamiltonian paths -/

section HamPathEmbedding

/-- Orders the `m` edges of a perfect matching `μ` on `Fin (2 * m)` that fixes `0 ↔ 1` and
`(2m - 2) ↔ (2m - 1)` so that `pairA 0 = 0`, `pairA (m - 1) = 2m - 2`, and `pairA` bijects
`Fin m` onto `{u | u < μ u}`. -/
private theorem exists_hamPairOrder {m : ℕ} (hm : 2 ≤ m) (μ : PerfMatch m)
    (h01 : μ.val ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (hlast : μ.val ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩) :
    ∃ pairA : Fin m → Fin (2 * m),
      (∀ t, pairA t < μ.val (pairA t)) ∧
      Function.Injective pairA ∧
      pairA ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      pairA ⟨m - 1, by omega⟩ = ⟨2 * m - 2, by omega⟩ ∧
      ∀ u : Fin (2 * m), u < μ.val u → ∃ t : Fin m, pairA t = u := by
  classical
  set n := 2 * m
  let Small : Finset (Fin n) := univ.filter fun u => u < μ.val u
  -- Partition `Fin (2 * m)` into `Small = {u | u < μ u}` and `Big = {u | μ u < u}`.
  have hSmall_card : Small.card = m := by
    let Big : Finset (Fin n) := univ.filter fun u => μ.val u < u
    have hbij : Big.card = Small.card := by
      refine Finset.card_bij (fun u _ => μ.val u) (fun u hu => ?_)
        (fun _ _ _ _ h => μ.val.injective h)
        (fun u hu => ⟨μ.val u, mem_filter.mpr ⟨mem_univ _, ?_⟩, (μ.property u).left⟩)
      · exact mem_filter.mpr ⟨mem_univ _, by
          rw [(μ.property u).left]
          exact (mem_filter.mp hu).right⟩
      · rw [(μ.property u).left]
        exact (mem_filter.mp hu).right
    have hdisj : Disjoint Small Big := Finset.disjoint_left.mpr fun u h1 h2 =>
      lt_asymm (mem_filter.mp h1).right (mem_filter.mp h2).right
    have huniv : Small ∪ Big = univ := by
      ext u
      simp only [Finset.mem_union, Small, Big, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (μ.property u).right.symm
    have hsum : Small.card + Big.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
    omega
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Small := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (⟨0, by omega⟩ : Fin (2 * m)) < μ.val ⟨0, by omega⟩
    rw [h01]
    simp [Fin.lt_def]
  have hlast_mem : (⟨n - 2, by omega⟩ : Fin n) ∈ Small := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) < μ.val ⟨2 * m - 2, by omega⟩
    rw [hlast]
    rw [Fin.lt_def]
    dsimp only
    omega
  have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  -- Enumerate the remaining `m - 2` edges between slot `0` and slot `m - 1`.
  let Mid : Finset (Fin n) := (Small.erase ⟨0, by omega⟩).erase ⟨n - 2, by omega⟩
  have hMid_card : Mid.card = m - 2 := by
    have hmem1 : (⟨n - 2, by omega⟩ : Fin n) ∈ Small.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, hlast_mem⟩
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem h0_mem, hSmall_card]
    omega
  let eMid : Fin (m - 2) ≃ Mid := (Fintype.equivFinOfCardEq (by simp [hMid_card])).symm
  let pairA (t : Fin m) : Fin n :=
    if h0 : t.val = 0 then ⟨0, by omega⟩
    else if hl : t.val = m - 1 then ⟨n - 2, by omega⟩
    else (eMid ⟨t.val - 1, by omega⟩).val
  have hpairA_mem : ∀ t : Fin m, pairA t ∈ Small := fun t => by
    dsimp only [pairA]
    split_ifs with h0 hl
    · exact h0_mem
    · exact hlast_mem
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eMid _).property)
  have hpairA_inj : Function.Injective pairA := by
    intro t₁ t₂ heq
    dsimp only [pairA] at heq
    split_ifs at heq
    · exact Fin.ext (by omega)
    · exact absurd heq h0_ne_last
    · exact absurd heq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eMid _).property)).left.symm
    · exact absurd heq.symm h0_ne_last
    · exact Fin.ext (by omega)
    · exact absurd heq (Finset.mem_erase.mp (eMid _).property).left.symm
    · exact absurd heq.symm
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eMid _).property)).left.symm
    · exact absurd heq.symm (Finset.mem_erase.mp (eMid _).property).left.symm
    · have hsub := eMid.injective (Subtype.ext heq)
      have hv := congrArg Fin.val hsub
      dsimp only at hv
      exact Fin.ext (by omega)
  have hpairA_surj : ∀ u : Fin n, u < μ.val u → ∃ t : Fin m, pairA t = u := fun u hu => by
    have heq : univ.image pairA = Small := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun t _ => hpairA_mem t)
      (by
        rw [Finset.card_image_of_injective univ hpairA_inj, Finset.card_univ, Fintype.card_fin,
          hSmall_card])
    have huS : u ∈ Small := mem_filter.mpr ⟨mem_univ _, hu⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (heq ▸ huS)
    exact ⟨t, rfl⟩
  refine ⟨pairA, fun t => (mem_filter.mp (hpairA_mem t)).right, hpairA_inj, ?_, ?_, hpairA_surj⟩
  · simp [pairA]
  · have hne : m - 1 ≠ 0 := by omega
    simp [pairA, hne, n]

/-- Any bijection `pairA : Fin m → {u | u < μ u}` evaluates `permIP μ y` as the `m`-term XOR fold
over the matched pairs `(pairA t, μ (pairA t))`. -/
private theorem pairA_fold_eq_permIP {m : ℕ} (μ : PerfMatch m) (pairA : Fin m → Fin (2 * m))
    (hlt : ∀ t, pairA t < μ.val (pairA t)) (hinj : Function.Injective pairA)
    (hsurj : ∀ u : Fin (2 * m), u < μ.val u → ∃ t : Fin m, pairA t = u)
    (y : Fin (2 * m) → Bool) :
    (List.finRange m).foldl (fun a t => if y (pairA t) && y (μ.val (pairA t)) then !a else a)
      false = permIP μ.val y := by
  classical
  let allPairs : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (2 * m)).flatMap fun v => (List.finRange (2 * m)).map fun u => (u, v)
  let pTerm (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.fst < p.snd then decide (μ.val p.fst = p.snd) && y p.fst && y p.snd else false
  have hperm_flat : permIP μ.val y =
      allPairs.foldl (fun a p => if pTerm p then !a else a) false := by
    dsimp only [permIP, allPairs]
    rw [List.foldl_flatMap]
    congr 1
    funext acc v
    rw [List.foldl_map]
    congr 1
    funext a u
    dsimp only [pTerm]
    by_cases h : u < v <;> simp [h]
  rw [hperm_flat, foldl_xor_eq_decide_countP, foldl_xor_eq_decide_countP]
  congr 3
  have hnd1 : allPairs.Nodup := nodup_finRange_pairs (2 * m)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
    ← List.toFinset_card_of_nodup (hnd1.filter _)]
  refine Finset.card_bij (fun t _ => (pairA t, μ.val (pairA t))) (fun t ht => ?_)
    (fun _ _ _ _ h => hinj (Prod.mk.inj h).left) (fun p hp => ?_)
  · have hyy := (List.mem_filter.mp (List.mem_toFinset.mp ht)).right
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨by simp [allPairs], ?_⟩
    simp [pTerm, hlt t, hyy]
  · have hc := (List.mem_filter.mp (List.mem_toFinset.mp hp)).right
    dsimp only [pTerm] at hc
    by_cases hlt_p : p.fst < p.snd
    · simp only [hlt_p, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨huv, hy1⟩, hy2⟩
      obtain ⟨t, ht⟩ := hsurj p.fst (huv ▸ hlt_p)
      refine ⟨t, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, by
        simp [ht, huv, hy1, hy2]⟩), Prod.ext ht (by rw [ht, huv])⟩
    · simp [hlt_p] at hc

/-- Any perfect matching `μ` on `Fin (2 * m)` fixing `0 ↔ 1` and `(2m - 2) ↔ (2m - 1)` embeds
into an adjacency matrix `xL` for which `hamPathIP m (Sum.elim xL y) = permIP μ y`. -/
private theorem hamPathIP_of_path_perm {m : ℕ} (hm : 2 ≤ m) (μ : PerfMatch m)
    (h01 : μ.val ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (hlast : μ.val ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩) :
    ∃ xL : Fin ((2 * m) * (2 * m)) → Bool,
      ∀ y : Fin (2 * m) → Bool, hamPathIP m (Sum.elim xL y) = permIP μ.val y := by
  classical
  set n := 2 * m
  obtain ⟨pairA, hpairA_lt, hpairA_inj, hpairA_0, hpairA_last, hpairA_surj⟩ :=
    exists_hamPairOrder hm μ h01 hlast
  -- Build the Hamiltonian ordering `seq : Fin n ≃ Fin n` pairing `(seq (2t), seq (2t+1))`.
  let seq (k : Fin n) : Fin n :=
    if k.val % 2 = 0 then pairA ⟨k.val / 2, by omega⟩
    else μ.val (pairA ⟨k.val / 2, by omega⟩)
  have hseq_inj : Function.Injective seq := by
    have hcross : ∀ a b : Fin m, pairA a ≠ μ.val (pairA b) := fun a b h => by
      have hA := hpairA_lt a
      have hB := hpairA_lt b
      rw [h, (μ.property _).left] at hA
      exact lt_irrefl _ (lt_trans hA hB)
    intro k₁ k₂ heq
    dsimp only [seq] at heq
    split_ifs at heq with h1 h2 h2
    · have ht := congrArg Fin.val (hpairA_inj heq)
      dsimp only at ht
      exact Fin.ext (by omega)
    · exact absurd heq (hcross _ _)
    · exact absurd heq.symm (hcross _ _)
    · have ht := congrArg Fin.val (hpairA_inj (μ.val.injective heq))
      dsimp only at ht
      exact Fin.ext (by omega)
  let seqEquiv : Fin n ≃ Fin n := Equiv.ofBijective seq (Finite.injective_iff_bijective.mp hseq_inj)
  have hseq0 : seq ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simpa only [seq, Nat.zero_mod, ↓reduceIte, Nat.zero_div] using hpairA_0
  have hseq_last : seq ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hmod : (n - 1) % 2 ≠ 0 := by omega
    have hdiv_fin : (⟨(n - 1) / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    dsimp only [seq]
    rw [ite_eq_right hmod, hdiv_fin, hpairA_last]
    exact hlast
  -- Adjacency matrix `xL` of the directed path `seq 0 → seq 1 → ⋯ → seq (n - 1)`.
  let xL : Fin (n * n) → Bool := fun c =>
    let u : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr c.isLt⟩
    let v : Fin n := ⟨c.val % n, Nat.mod_lt c.val (by omega)⟩
    let k := seqEquiv.symm u
    if hk : k.val + 1 < n then decide (v = seq ⟨k.val + 1, hk⟩) else false
  have hxL_cell : ∀ u v : Fin n, xL (pmCell n u v) =
      if hk : (seqEquiv.symm u).val + 1 < n then
        decide (v = seq ⟨(seqEquiv.symm u).val + 1, hk⟩) else false := fun u v => by
    dsimp only [xL, pmCell]
    have hdiv : (u.val * n + v.val) / n = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (u.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hu_eq : (⟨(u.val * n + v.val) / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (pmCell n u v).isLt⟩ : Fin n) = u := Fin.ext hdiv
    have hv_eq : (⟨(u.val * n + v.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := Fin.ext hmod
    rw [hu_eq, hv_eq]
  refine ⟨xL, fun y => ?_⟩
  have hru_seq : ∀ (k : Fin n) (hk : k.val + 1 < n),
      hamRowUnique (Sum.elim xL y) (seq k) = some (seq ⟨k.val + 1, hk⟩) := by
    intro k hk
    dsimp only [hamRowUnique]
    have hsym : seqEquiv.symm (seq k) = k := seqEquiv.symm_apply_apply k
    have hfn : (fun v => Sum.elim xL y (Sum.inl (pmCell n (seq k) v))) =
        fun v => decide (v = seq ⟨k.val + 1, hk⟩) := funext fun v => by
      simp only [Sum.elim_inl, hxL_cell, hsym, hk, ↓reduceDIte]
    rw [hfn, filter_finRange_eq_singleton]
  have hzeroLast : ((List.finRange n).all fun v =>
      !Sum.elim xL y (Sum.inl (pmCell n ⟨n - 1, by omega⟩ v))) = true := by
    rw [List.all_eq_true]
    intro v _
    rw [Sum.elim_inl, hxL_cell]
    have hsym : seqEquiv.symm ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      conv_lhs => rw [← hseq_last]
      exact seqEquiv.symm_apply_apply ⟨n - 1, by omega⟩
    have hnot : ¬ (seqEquiv.symm ⟨n - 1, by omega⟩).val + 1 < n := by
      rw [hsym]
      dsimp only
      omega
    simp [hnot]
  -- Track the path-tracing fold across steps `0, 1, …, n - 2`.
  have hfold_step : ∀ (t : ℕ) (ht : t ≤ n - 1),
      ((List.range t).foldl (hamStepState (Sum.elim xL y))
        (some (⟨0, by omega⟩, false, false))) =
      some (seq ⟨t, by omega⟩,
        (List.finRange (t / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by omega⟩) &&
              y (μ.val (pairA ⟨j.val, by omega⟩)) then !a else a) false,
        if t = 0 then false else y (pairA ⟨(t - 1) / 2, by omega⟩)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [hseq0]
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [hamStepState]
      rw [hru_seq ⟨t, by omega⟩ (by
        dsimp only
        omega)]
      have hne_last : ∀ (k : Fin n), k.val < n - 1 → (seq k).val ≠ n - 1 := fun k hk heq => by
        have h1 : seq k = seq ⟨n - 1, by omega⟩ := (Fin.ext heq).trans hseq_last.symm
        have h2 := congrArg Fin.val (hseq_inj h1)
        dsimp only at h2
        omega
      have hstep_branch : ∀ (acc1 prev1 : Bool),
          (if t + 1 < n - 1 then
            if ((seq ⟨t + 1, by omega⟩).val == n - 1) = true then none
            else some (seq ⟨t + 1, by omega⟩, acc1, prev1)
          else if ((seq ⟨t + 1, by omega⟩).val == n - 1) = true then
            some (seq ⟨t + 1, by omega⟩, acc1, prev1) else none) =
          some (seq ⟨t + 1, by omega⟩, acc1, prev1) := fun acc1 prev1 => by
        by_cases hlt : t + 1 < n - 1
        · have hne := beq_false_of_ne (hne_last ⟨t + 1, by omega⟩ hlt)
          simp [hlt, hne]
        · have heq : t + 1 = n - 1 := by omega
          have hseqe : (seq ⟨t + 1, by omega⟩).val = n - 1 := by
            have : (⟨t + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext heq
            rw [this, hseq_last]
          simp [hlt, hseqe]
      dsimp only [Sum.elim_inr]
      rw [hstep_branch]
      congr 1
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · by_cases hmod : t % 2 = 0
        · have hne1 : (t % 2 == 1) = false := beq_false_of_ne (by omega)
          have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hfr_cast : List.finRange ((t + 1) / 2) =
              (List.finRange (t / 2)).map (Fin.cast hdiv.symm) :=
            List.ext_getElem (by simp [hdiv]) fun _ _ _ => by simp
          simp only [hne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hfr_cast, List.foldl_map]
          rfl
        · have heq1 : (t % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          have htne : t ≠ 0 := by omega
          have hdiv2 : (t - 1) / 2 = t / 2 := by omega
          have hseqt : seq ⟨t, by omega⟩ = μ.val (pairA ⟨t / 2, by omega⟩) := by
            simp [seq, hmod]
          have hdiv_succ : (t + 1) / 2 = t / 2 + 1 := by omega
          have hfr : List.finRange ((t + 1) / 2) =
              (List.finRange (t / 2 + 1)).map (Fin.cast hdiv_succ.symm) :=
            List.ext_getElem (by simp [hdiv_succ]) fun _ _ _ => by simp
          simp only [heq1, htne, ↓reduceIte, Bool.true_and, hseqt, hdiv2]
          rw [hfr, List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map, List.foldl_map]
          rfl
      · by_cases hmod : t % 2 = 0
        · have hmod_b : (t % 2 == 0) = true := beq_iff_eq.mpr hmod
          have hseqt : seq ⟨t, by omega⟩ = pairA ⟨t / 2, by omega⟩ := by simp [seq, hmod]
          simp [hmod_b, hseqt]
        · have hmod_b : (t % 2 == 0) = false := beq_false_of_ne hmod
          have htne : t ≠ 0 := by omega
          have hdiv : t / 2 = (t - 1) / 2 := by omega
          simp [hmod_b, htne, hdiv]
  -- Evaluate `hamPathIP` at step `n - 1` and match the resulting XOR fold with `permIP`.
  have hm0 : m ≠ 0 := by omega
  rw [hamPathIP_eq_stepState hm0]
  have hfin := hfold_step (n - 1) le_rfl
  change (match (List.range (n - 1)).foldl (hamStepState (Sum.elim xL y))
      (some (⟨0, by omega⟩, false, false)) with
    | none => false
    | some (last, acc, prev) =>
      ((List.finRange n).all fun v => !Sum.elim xL y (Sum.inl (pmCell n ⟨n - 1, by omega⟩ v))) &&
        (if prev && y last then !acc else acc)) = permIP μ.val y
  rw [hfin]
  dsimp only
  rw [hzeroLast, Bool.true_and, hseq_last]
  have hdiv2 : (n - 1 - 1) / 2 = m - 1 := by omega
  have hne0 : n - 1 ≠ 0 := by omega
  have hlast_eq : (⟨n - 1, by omega⟩ : Fin n) = μ.val (pairA ⟨m - 1, by omega⟩) := by
    rw [hpairA_last]
    exact hlast.symm
  have hstep_m :
      (if (if n - 1 = 0 then false else y (pairA ⟨(n - 1 - 1) / 2, by omega⟩)) &&
          y ⟨n - 1, by omega⟩ then
        !((List.finRange ((n - 1) / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by omega⟩) &&
              y (μ.val (pairA ⟨j.val, by omega⟩)) then !a else a) false)
       else (List.finRange ((n - 1) / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by omega⟩) &&
              y (μ.val (pairA ⟨j.val, by omega⟩)) then !a else a) false) =
      (List.finRange m).foldl (fun a t => if y (pairA t) && y (μ.val (pairA t)) then !a else a)
        false := by
    have hm_eq : m = (n - 1) / 2 + 1 := by omega
    have hfr : List.finRange m =
        (List.finRange ((n - 1) / 2 + 1)).map (Fin.cast hm_eq.symm) :=
      List.ext_getElem (by simp [hm_eq]) fun _ _ _ => by simp
    have hidx_eq : (⟨m - 1, by omega⟩ : Fin m) = Fin.cast hm_eq.symm (Fin.last ((n - 1) / 2)) :=
      Fin.ext (by change m - 1 = (n - 1) / 2; omega)
    simp only [hne0, ↓reduceIte, hdiv2, hlast_eq]
    rw [hfr, List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map, List.foldl_map, hidx_eq]
    rfl
  rw [hstep_m]
  exact pairA_fold_eq_permIP μ pairA hpairA_lt hpairA_inj hpairA_surj y

end HamPathEmbedding

/-! ### Inner-vertex restriction and boundary-pinned matching extension -/

section InnerRestriction

private def shiftInner {m : ℕ} (hm : 2 ≤ m) (u : Fin (2 * (m - 2))) : Fin (2 * m) :=
  ⟨u.val + 2, by omega⟩

private theorem shiftInner_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (shiftInner hm) := by
  intro u₁ u₂ h
  have hv := congrArg Fin.val h
  dsimp only [shiftInner] at hv
  exact Fin.ext (by omega)

private def restrictInner {m : ℕ} (hm : 2 ≤ m) (A : Finset (Fin (2 * m))) :
    Finset (Fin (2 * (m - 2))) :=
  univ.filter fun u => shiftInner hm u ∈ A

private theorem card_sub_four_le_restrictInner {m : ℕ} (hm : 2 ≤ m)
    (A : Finset (Fin (2 * m))) : A.card - 4 ≤ (restrictInner hm A).card := by
  let e0 : Fin (2 * m) := ⟨0, by omega⟩
  let e1 : Fin (2 * m) := ⟨1, by omega⟩
  let e2 : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
  let e3 : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let ends : Finset (Fin (2 * m)) := {e0, e1, e2, e3}
  have hends_card : ends.card ≤ 4 := by
    change ({e0, e1, e2, e3} : Finset (Fin (2 * m))).card ≤ 4
    have h1 := Finset.card_insert_le e0 ({e1, e2, e3} : Finset (Fin (2 * m)))
    have h2 := Finset.card_insert_le e1 ({e2, e3} : Finset (Fin (2 * m)))
    have h3 := Finset.card_insert_le e2 ({e3} : Finset (Fin (2 * m)))
    simp only [Finset.card_singleton] at h3
    omega
  have hsub : A \ ends ⊆ (restrictInner hm A).image (shiftInner hm) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hne0 : x.val ≠ 0 := fun h => hx.right (by simp [ends, e0, Fin.ext_iff, h])
    have hne1 : x.val ≠ 1 := fun h => hx.right (by simp [ends, e1, Fin.ext_iff, h])
    have hne2 : x.val ≠ 2 * m - 2 := fun h => hx.right (by simp [ends, e2, Fin.ext_iff, h])
    have hne3 : x.val ≠ 2 * m - 1 := fun h => hx.right (by simp [ends, e3, Fin.ext_iff, h])
    have hlt := x.isLt
    have hshift_back : shiftInner hm ⟨x.val - 2, by omega⟩ = x := by
      apply Fin.ext
      dsimp only [shiftInner]
      omega
    refine Finset.mem_image.mpr
      ⟨⟨x.val - 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hshift_back⟩
    rw [hshift_back]
    exact hx.left
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (shiftInner_injective hm)] at hle
  have hsdiff := Finset.le_card_sdiff ends A
  omega

/-- Extends a perfect matching `μ'` on the inner `2 * (m - 2)` vertices to a perfect matching on
`Fin (2 * m)` fixing `0 ↔ 1` and `(2m - 2) ↔ (2m - 1)`. -/
private def extendInnerPermMatch {m : ℕ} (hm : 2 ≤ m) (μ' : PerfMatch (m - 2)) : PerfMatch m :=
  let extFn (u : Fin (2 * m)) : Fin (2 * m) :=
    if h0 : u.val = 0 then ⟨1, by omega⟩
    else if h1 : u.val = 1 then ⟨0, by omega⟩
    else if h2 : u.val = 2 * m - 2 then ⟨2 * m - 1, by omega⟩
    else if h3 : u.val = 2 * m - 1 then ⟨2 * m - 2, by omega⟩
    else shiftInner hm (μ'.val ⟨u.val - 2, by omega⟩)
  have hext_shift : ∀ u : Fin (2 * (m - 2)), extFn (shiftInner hm u) = shiftInner hm (μ'.val u) :=
    fun u => by
      have hlt := u.isLt
      have hval : (shiftInner hm u).val = u.val + 2 := rfl
      have hs0 : (shiftInner hm u).val ≠ 0 := by omega
      have hs1 : (shiftInner hm u).val ≠ 1 := by omega
      have hs2 : (shiftInner hm u).val ≠ 2 * m - 2 := by omega
      have hs3 : (shiftInner hm u).val ≠ 2 * m - 1 := by omega
      simp only [extFn, hs0, hs1, hs2, hs3, ↓reduceDIte]
      have hsub : (⟨(shiftInner hm u).val - 2, by omega⟩ : Fin (2 * (m - 2))) = u :=
        Fin.ext (Nat.add_sub_cancel u.val 2)
      rw [hsub]
  have hext_invol : Function.Involutive extFn := fun u => by
    have hu := u.isLt
    obtain ⟨hne20, hne21, hne10, hne11, hne12⟩ :
        2 * m - 2 ≠ 0 ∧ 2 * m - 2 ≠ 1 ∧ 2 * m - 1 ≠ 0 ∧ 2 * m - 1 ≠ 1 ∧
        2 * m - 1 ≠ 2 * m - 2 := by omega
    by_cases h0 : u.val = 0
    · apply Fin.ext
      simp [extFn, h0]
    · by_cases h1 : u.val = 1
      · apply Fin.ext
        simp [extFn, h1]
      · by_cases h2 : u.val = 2 * m - 2
        · apply Fin.ext
          simp [extFn, h2, hne20, hne21, hne10, hne11, hne12]
        · by_cases h3 : u.val = 2 * m - 1
          · apply Fin.ext
            simp [extFn, h3, hne20, hne21, hne10, hne11, hne12]
          · have h4 : extFn u = shiftInner hm (μ'.val ⟨u.val - 2, by omega⟩) := by
              simp [extFn, h0, h1, h2, h3]
            rw [h4, hext_shift, (μ'.property _).left]
            exact Fin.ext (by
              change u.val - 2 + 2 = u.val
              omega)
  have hext_ne : ∀ u, extFn u ≠ u := fun u h => by
    have hu := u.isLt
    have hv := congrArg Fin.val h
    simp only [extFn, apply_dite Fin.val] at hv
    split_ifs at hv with h0 h1 h2 h3
    · omega
    · omega
    · omega
    · omega
    · dsimp only [shiftInner] at hv
      exact (μ'.property ⟨u.val - 2, by omega⟩).right (Fin.ext (by
        change (μ'.val ⟨u.val - 2, by omega⟩).val = u.val - 2
        omega))
  ⟨hext_invol.toPerm extFn, fun u => ⟨hext_invol u, hext_ne u⟩⟩

private theorem extendInnerPermMatch_zero {m : ℕ} (hm : 2 ≤ m) (μ' : PerfMatch (m - 2)) :
    (extendInnerPermMatch hm μ').val ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  simp [extendInnerPermMatch]

private theorem extendInnerPermMatch_last {m : ℕ} (hm : 2 ≤ m) (μ' : PerfMatch (m - 2)) :
    (extendInnerPermMatch hm μ').val ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
  have hne0 : 2 * m - 2 ≠ 0 := by omega
  have hne1 : 2 * m - 2 ≠ 1 := by omega
  simp [extendInnerPermMatch, hne0, hne1]

private theorem extendInnerPermMatch_shiftInner {m : ℕ} (hm : 2 ≤ m) (μ' : PerfMatch (m - 2))
    (u : Fin (2 * (m - 2))) :
    (extendInnerPermMatch hm μ').val (shiftInner hm u) = shiftInner hm (μ'.val u) := by
  have hlt := u.isLt
  have hval : (shiftInner hm u).val = u.val + 2 := rfl
  have hs0 : (shiftInner hm u).val ≠ 0 := by omega
  have hs1 : (shiftInner hm u).val ≠ 1 := by omega
  have hs2 : (shiftInner hm u).val ≠ 2 * m - 2 := by omega
  have hs3 : (shiftInner hm u).val ≠ 2 * m - 1 := by omega
  change (if h0 : (shiftInner hm u).val = 0 then ⟨1, by omega⟩
    else if h1 : (shiftInner hm u).val = 1 then ⟨0, by omega⟩
    else if h2 : (shiftInner hm u).val = 2 * m - 2 then ⟨2 * m - 1, by omega⟩
    else if h3 : (shiftInner hm u).val = 2 * m - 1 then ⟨2 * m - 2, by omega⟩
    else shiftInner hm (μ'.val ⟨(shiftInner hm u).val - 2, by omega⟩)) =
    shiftInner hm (μ'.val u)
  simp only [hs0, hs1, hs2, hs3, ↓reduceDIte]
  have hsub : (⟨(shiftInner hm u).val - 2, by omega⟩ : Fin (2 * (m - 2))) = u :=
    Fin.ext (Nat.add_sub_cancel u.val 2)
  rw [hsub]

end InnerRestriction

/-! ### Main all-`k` semantic read-once vs. syntactic read-`k` separation theorem -/

/-- **All-`k` exponential separation between semantic read-once `NBP` (`NBP.IsSemanticReadK 1`) and
syntactic read-`k` `NBP ∪ coNBP`** (after Jukna 1995): `hamPathIP m` admits a polynomial-size
`NBP` with `IsSemanticReadK 1` (`wireCount ≤ 96 * m ^ 4 + 7`) while forcing
`2 ^ (m / (2600 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)` on every syntactic read-`k`
`NBP` computing either `hamPathIP m` or `!hamPathIP m` for all `k ≥ 1` and `m ≥ 2600 * 4 ^ k`. -/
theorem hamPathIP_semanticReadOne_nbp_vs_readK_nbp (m : ℕ) :
    (∃ (W : ℕ) (Q : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount ≤ 96 * m ^ 4 + 7 ∧
      ∀ w, Q.Accepts w ↔ hamPathIP m w = true) ∧
    (∀ {k V : ℕ} (b : Bool), 1 ≤ k → 2600 * 4 ^ k ≤ m →
      ∀ P : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool V,
        P.IsReadK k → (∀ w, P.Accepts w ↔ hamPathIP m w = b) →
        2 ^ (m / (2600 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)) := by
  refine ⟨hamPathIP_upper_bound m, fun {k V} b hk hm P hread hcomp => ?_⟩
  classical
  -- Step 1: extract balanced-rectangle feet on the `2 * m` payload bits and restrict to inner ones.
  obtain ⟨h2k_pos, h4k_eq, h2m_ge, hs_ge⟩ :=
    readK_two_pow_setup (c := 325) hk (by decide) hm
  have hm2 : 2 ≤ m := by
    have : 4 ≤ 4 ^ k := by
      rw [h4k_eq]
      nlinarith
    omega
  obtain ⟨feet, hfeet_len, hfeet_spec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P hk
      (fun l hl i => by convert hread l hl (Sum.inr i)) h2m_ge
  set s := (2 * m) / (16 * 2 ^ k)
  have hs_eq : s = m / (8 * 2 ^ k) := div_sixteen_mul_two_pow m k
  set m' := m - 2
  set s' := s - 4
  have hs'm' : s' ≤ m' := by
    have : s ≤ m / 16 := by
      rw [hs_eq]
      exact Nat.div_le_div_left (by omega : 16 ≤ 8 * 2 ^ k) (by omega)
    omega
  let feet' : List (Finset (Fin (2 * m')) × Finset (Fin (2 * m'))) :=
    feet.map fun p => (restrictInner hm2 p.fst, restrictInner hm2 p.snd)
  have hfeet'_disj : ∀ p' ∈ feet', Disjoint p'.fst p'.snd := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    exact Finset.disjoint_left.mpr fun u h1 h2 =>
      Finset.disjoint_left.mp (hfeet_spec p hp).left (mem_filter.mp h1).right
        (mem_filter.mp h2).right
  have hfeet'_left : ∀ p' ∈ feet', s' ≤ p'.fst.card := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    have hcard := card_sub_four_le_restrictInner hm2 p.fst
    have hspec := (hfeet_spec p hp).right.left
    dsimp only [s']
    omega
  have hfeet'_right : ∀ p' ∈ feet', s' ≤ p'.snd.card := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    have hcard := card_sub_four_le_restrictInner hm2 p.snd
    have hspec := (hfeet_spec p hp).right.right
    dsimp only [s']
    omega
  -- Step 2: calibrate the probabilistic crossing parameters on the `2 * m'` inner vertices.
  set T' := (s' + 1) / 2
  set K' := 76 * 2 ^ k
  set g' := T' / K'
  have hK'2 : 2 ≤ K' := by omega
  have hK's' : 8 * m' ≤ K' * s' := by
    have hlt : m < 8 * 2 ^ k * (s + 1) := by
      rw [hs_eq]
      exact Nat.lt_mul_div_succ m (by positivity)
    have h1 : 8 * m' < 64 * 2 ^ k * (s + 1) := by
      have : 8 * (8 * 2 ^ k * (s + 1)) = 64 * 2 ^ k * (s + 1) := by ring
      omega
    have h2 : 64 * 2 ^ k * (s + 1) ≤ 76 * 2 ^ k * s' := by
      have hsub : 76 * 2 ^ k * s' + 76 * 2 ^ k * 4 = 76 * 2 ^ k * s := by
        dsimp only [s']
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : 64 * 2 ^ k + 76 * 2 ^ k * 4 ≤ 12 * 2 ^ k * s := by
        calc 64 * 2 ^ k + 76 * 2 ^ k * 4 = 12 * 2 ^ k * 30 + 8 * 2 ^ k := by ring
          _ ≤ 12 * 2 ^ k * 31 := by omega
          _ ≤ 12 * 2 ^ k * s := Nat.mul_le_mul_left _ (by omega)
      have h4 : 64 * 2 ^ k * (s + 1) + 12 * 2 ^ k * s = 76 * 2 ^ k * s + 64 * 2 ^ k := by ring
      linarith
    dsimp only [K']
    omega
  have h2g' : 2 ^ g' * (8 * m' - s') ^ T' ≤ (8 * m') ^ T' :=
    two_pow_mul_sub_pow_le (by omega) hK's' (Nat.div_mul_le_self T' K')
  set q := m / (2600 * 4 ^ k)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hm)
  have hT'q : 2 * K' * q ≤ T' := by
    have hmq : 2600 * 4 ^ k * q ≤ m := Nat.mul_div_le m _
    have hsq : 325 * 2 ^ k * q ≤ s := by
      rw [hs_eq]
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      calc 325 * 2 ^ k * q * (8 * 2 ^ k) = 2600 * 4 ^ k * q := by
            rw [h4k_eq]
            ring
        _ ≤ m := hmq
    have hs'q : 304 * 2 ^ k * q ≤ s' := by
      have : 4 ≤ 21 * 2 ^ k * q := by nlinarith
      have h325 : 304 * 2 ^ k * q + 21 * 2 ^ k * q = 325 * 2 ^ k * q := by ring
      dsimp only [s']
      omega
    have h2K : 2 * (2 * K' * q) = 304 * 2 ^ k * q := by
      dsimp only [K']
      ring
    dsimp only [T']
    omega
  obtain ⟨hq_le_g'2, hrs'⟩ := readK_matching_params (by omega) hq_ge1 hT'q
  -- Step 3: either `feet` is already large, or a boundary-pinned matching defeats every foot.
  by_cases hbig : 2 ^ (g' / 2) ≤ feet.length
  · calc 2 ^ (q - 1) ≤ 2 ^ (g' / 2) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ feet.length := hbig
      _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hfeet_len
  · push Not at hbig
    set r := g' / 2 + 1
    have hlen' : feet'.length * 2 ^ (r - 1) * (8 * m' - s') ^ T' < (8 * m') ^ T' := by
      have hfl : feet'.length = feet.length := List.length_map _
      rw [hfl]
      exact feet_mul_sub_pow_lt (by omega) hbig h2g'
    obtain ⟨μ', hμ'_prop, hμ'_cross⟩ :=
      exists_perfectMatching_crossEdges_ge hs'm' (Nat.succ_pos _) hrs' feet'
        hfeet'_disj hfeet'_left hfeet'_right hlen'
    let μP : PerfMatch m := extendInnerPermMatch hm2 ⟨μ', hμ'_prop⟩
    obtain ⟨xL, hxL_eq⟩ := hamPathIP_of_path_perm hm2 μP
      (extendInnerPermMatch_zero hm2 _) (extendInnerPermMatch_last hm2 _)
    obtain ⟨cover, hcov_len, hcov_feet, hcov_sub, hcov_all⟩ := hcover xL
    have hcross_full : ∀ idx (hidx' : idx < feet.length),
        r ≤ #((feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd) := fun idx hidx' => by
      have hcr' := hμ'_cross
        (restrictInner hm2 (feet[idx]).fst, restrictInner hm2 (feet[idx]).snd)
        (List.mem_map.mpr ⟨feet[idx], List.getElem_mem hidx', rfl⟩)
      refine hcr'.trans ?_
      have hsub : ((restrictInner hm2 (feet[idx]).fst).filter fun u =>
          μ' u ∈ restrictInner hm2 (feet[idx]).snd).image (shiftInner hm2) ⊆
          (feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases mem_filter.mp hu with ⟨huL, huR⟩
        rw [mem_filter]
        refine ⟨(mem_filter.mp huL).right, ?_⟩
        rw [extendInnerPermMatch_shiftInner hm2 ⟨μ', hμ'_prop⟩ u]
        exact (mem_filter.mp huR).right
      rw [← Finset.card_image_of_injective _ (shiftInner_injective hm2)]
      exact Finset.card_le_card hsub
    exact (two_pow_sub_one_le_feet_of_permIP_cover (by omega) (by omega) b (hamPathIP m) P
      hcomp feet μP xL hxL_eq hcross_full cover hcov_len
      (fun idx h h' => (hcov_feet idx h h').left)
      (fun idx h h' => (hcov_feet idx h h').right)
      hcov_sub hcov_all).trans hfeet_len

end Cslib.BranchingPrograms
