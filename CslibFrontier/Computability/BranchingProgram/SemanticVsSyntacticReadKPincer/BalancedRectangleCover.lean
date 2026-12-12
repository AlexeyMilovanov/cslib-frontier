/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
import CslibFrontier.Computability.BranchingProgram.PaddedEpochColoring
import Mathlib.Tactic.Linarith

/-!
# Right-Projected Base-`2^k` Balanced-Rectangle Cover for Read-`k` NBPs

Proves `NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow`: when a nondeterministic
branching program over a split input `κ ⊕ Fin m` queries every right coordinate `Sum.inr i` at
most `k` times along every route (`1 ≤ k`, `64 * k ^ 2 * 2 ^ k ≤ m`), there is an
`xL`-independent list `feet` of at most `(P.wireCount + 1) ^ (4 * k ^ 2)` disjoint pairs
`(A, B)` of size `≥ m / (16 * 2 ^ k)` such that for every left assignment `xL : κ → α`, the
accepted right-hand slice `{xR | P.Accepts (Sum.elim xL xR)}` is covered by balanced rectangles
on the exact pairs `(A, B) ∈ feet`.

## Main results

* `Cslib.BranchingPrograms.NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow`:
  `xL`-independent balanced-rectangle cover for right-read-`k` `NBP`s with foot size
  `m / (16 * 2 ^ k)` and cover size `≤ (P.wireCount + 1) ^ (4 * k ^ 2)`.

## Implementation notes

* Greedy right-variable cutting (`exists_greedyRightCut`) decomposes any accepting walk into
  `edges.length < 4 * k ^ 2` cut edges whose inter-cut segments each query at most `m / (4 * k)`
  right variables while each right variable appears in at most `k` segments
  (`greedyRightCut_length_and_freq`).
* Crucially, `exists_balanced_disjoint_sets_of_bounded_freq_two_pow` depends only on the
  cut-edge tuple `edges` (not on `xL`), so the foot list `feet` is shared across all `xL : κ → α`.
  This `xL`-independence enables the simultaneous matching cross-edge choice in `MatchingIPLower`
  and `HamPathIPLower`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Right-coordinate reachability and greedy segment cuts -/

section RightReach

variable {κ α : Type*} {m V : ℕ}

private noncomputable def reachRight (P : NBP (κ ⊕ Fin m) α V) (u v : Fin V) : Finset (Fin m) := by
  classical
  exact univ.filter fun i : Fin m => ∃ π : NBP.Walk P u v, Sum.inr i ∈ π.tests.map Prod.fst

private theorem mem_reachRight (P : NBP (κ ⊕ Fin m) α V) {u v : Fin V} {i : Fin m} :
    i ∈ reachRight P u v ↔ ∃ π : NBP.Walk P u v, Sum.inr i ∈ π.tests.map Prod.fst := by
  classical
  simp [reachRight]

private theorem reachRight_self (P : NBP (κ ⊕ Fin m) α V) (u : Fin V) :
    reachRight P u u = ∅ := by
  ext i
  simp only [mem_reachRight, notMem_empty, iff_false, not_exists]
  intro π
  rw [π.tests_eq_nil_of_eq]
  simp

private theorem reachRight_subset_of_hasWalk_right (P : NBP (κ ⊕ Fin m) α V)
    {u w v : Fin V} (hwv : P.HasWalk w v) :
    reachRight P u w ⊆ reachRight P u v := by
  obtain ⟨π₂⟩ := hwv
  intro i hi
  obtain ⟨π₁, hπ₁⟩ := (mem_reachRight P).mp hi
  refine (mem_reachRight P).mpr ⟨π₁.append π₂, ?_⟩
  rw [NBP.Walk.tests_append, List.map_append]
  exact List.mem_append_left _ hπ₁

end RightReach

section SegmentIndexing

variable {ι α : Type*} {n : ℕ} {P : NBP ι α n}

private def segStartR (u : Fin n) (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) :
    Fin n :=
  if h : a.val = 0 then u else (edges[a.val - 1]'(by omega)).head

private def segEndR (v : Fin n) (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) :
    Fin n :=
  if h : a.val < edges.length then (edges[a.val]'h).tail else v

private def cutNodeR (u v : Fin n) (edges : List (NBP.Edge P)) (a : Fin (edges.length + 2)) :
    Fin n :=
  if h0 : a.val = 0 then u
  else if h1 : a.val ≤ edges.length then (edges[a.val - 1]'(by omega)).head
  else v

private theorem segStartR_cons_zero (u : Fin n) (e : NBP.Edge P) (edges : List (NBP.Edge P)) :
    segStartR u (e :: edges) 0 = u := by
  simp [segStartR]

private theorem segStartR_cons_succ (u : Fin n) (e : NBP.Edge P) (edges : List (NBP.Edge P))
    (a : Fin (edges.length + 1)) :
    segStartR u (e :: edges) a.succ = segStartR e.head edges a := by
  cases a using Fin.cases with
  | zero => simp [segStartR]
  | succ b => simp [segStartR]

private theorem segEndR_cons_zero (v : Fin n) (e : NBP.Edge P) (edges : List (NBP.Edge P)) :
    segEndR v (e :: edges) 0 = e.tail := by
  simp [segEndR]

private theorem segEndR_cons_succ (v : Fin n) (e : NBP.Edge P) (edges : List (NBP.Edge P))
    (a : Fin (edges.length + 1)) :
    segEndR v (e :: edges) a.succ = segEndR v edges a := by
  simp only [segEndR, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right]
  split_ifs <;> rfl

private theorem exists_active_walk_of_segmentsR [DecidableEq α] (P : NBP ι α n) (x : ι → α) :
    ∀ (edges : List (NBP.Edge P)) (u v : Fin n),
      (∀ e ∈ edges, e.on x = true) →
      (∀ a : Fin (edges.length + 1),
        ∃ σ : NBP.Walk P (segStartR u edges a) (segEndR v edges a), σ.Active x) →
      ∃ π : NBP.Walk P u v, π.Active x
  | [], u, v, _, hseg => by simpa [segStartR, segEndR] using hseg 0
  | e :: edges, u, v, hedges, hseg => by
    have h0 := hseg 0
    rw [segStartR_cons_zero, segEndR_cons_zero] at h0
    obtain ⟨σ₀, hσ₀⟩ := h0
    obtain ⟨πrest, hrest⟩ := exists_active_walk_of_segmentsR P x edges e.head v
      (fun e' he' => hedges e' (List.mem_cons_of_mem e he')) fun b => by
        have hb := hseg b.succ
        rwa [segStartR_cons_succ, segEndR_cons_succ] at hb
    refine ⟨σ₀.append (.cons e rfl rfl πrest), ?_⟩
    exact (NBP.Walk.active_append x σ₀ (.cons e rfl rfl πrest)).mpr
      ⟨hσ₀, hedges e (List.mem_cons_self ..), hrest⟩

end SegmentIndexing

section GreedyRightCut

variable {κ α : Type*} {m V : ℕ}

private theorem exists_first_right_cut_edge [DecidableEq α]
    (P : NBP (κ ⊕ Fin m) α V) (d : ℕ) {u₀ : Fin V} :
    ∀ {u v : Fin V} (π : NBP.Walk P u v),
      P.HasWalk u₀ u → #(reachRight P u₀ u) ≤ d → d < #(reachRight P u₀ v) →
      ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P u e.tail) (π₂ : NBP.Walk P e.head v),
        π₂.length < π.length ∧
        #(reachRight P u₀ e.tail) ≤ d ∧
        d < #(reachRight P u₀ e.head) ∧
        ∀ x : κ ⊕ Fin m → α, π.Active x → π₁.Active x ∧ e.on x = true ∧ π₂.Active x
  | u, _, .nil _, _, h1, h2 => by omega
  | u, v, .cons e ht hh rest, hu₀, h1, h2 => by
    by_cases hw : d < #(reachRight P u₀ e.head)
    · subst ht hh
      refine ⟨e, .nil e.tail, rest, Nat.lt_succ_self _, h1, hw, fun x hx => ?_⟩
      rcases hx with ⟨he, hrest⟩
      exact ⟨trivial, he, hrest⟩
    · have hw_le : #(reachRight P u₀ e.head) ≤ d := not_lt.mp hw
      have hu₀w : P.HasWalk u₀ e.head := by
        obtain ⟨π₀⟩ := hu₀
        exact ⟨π₀.append (.cons e ht rfl (.nil e.head))⟩
      obtain ⟨e', π₁', π₂', hlen, hle', hgt', hact'⟩ :=
        exists_first_right_cut_edge P d (hh ▸ rest) hu₀w hw_le h2
      subst ht hh
      refine ⟨e', .cons e rfl rfl π₁', π₂', Nat.lt_trans hlen (Nat.lt_succ_self _), hle', hgt',
        fun x hx => ?_⟩
      rcases hx with ⟨he, hrest⟩
      obtain ⟨h1', he', h2'⟩ := hact' x hrest
      exact ⟨⟨he, h1'⟩, he', h2'⟩

private theorem exists_greedyRightCut [DecidableEq α]
    (P : NBP (κ ⊕ Fin m) α V) (d : ℕ) :
    ∀ (L : ℕ) {u v : Fin V} (π : NBP.Walk P u v), π.length ≤ L →
      ∃ edges : List (NBP.Edge P),
        (∀ a : Fin (edges.length + 1),
          #(reachRight P (segStartR u edges a) (segEndR v edges a)) ≤ d) ∧
        (∀ a : Fin edges.length,
          d < #(reachRight P (segStartR u edges a.castSucc) (edges[a.val]).head)) ∧
        (∀ a : Fin (edges.length + 1),
          P.HasWalk (segStartR u edges a) (segEndR v edges a)) ∧
        (∀ x : κ ⊕ Fin m → α, π.Active x →
          (∀ e ∈ edges, e.on x = true) ∧
          (∀ a : Fin (edges.length + 1),
            ∃ σ : NBP.Walk P (segStartR u edges a) (segEndR v edges a), σ.Active x)) := by
  intro L
  induction L with
  | zero =>
    intro u v π hL
    cases π with
    | nil u =>
      have hzero : ∀ a : Fin (([] : List (NBP.Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by
          have h := a.isLt
          simp only [List.length_nil] at h
          change a.val = 0
          omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a
        rw [hzero a]
        simp [segStartR, segEndR, reachRight_self]
      · intro a
        rw [hzero a]
        exact ⟨.nil u⟩
      · intro x _
        refine ⟨by simp, fun a => ?_⟩
        rw [hzero a]
        exact ⟨.nil u, trivial⟩
    | cons _ _ _ _ => simp [NBP.Walk.length] at hL
  | succ L ih =>
    intro u v π hL
    by_cases huv : #(reachRight P u v) ≤ d
    · have hzero : ∀ a : Fin (([] : List (NBP.Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by
          have h := a.isLt
          simp only [List.length_nil] at h
          change a.val = 0
          omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a
        rw [hzero a]
        simpa [segStartR, segEndR] using huv
      · intro a
        rw [hzero a]
        exact ⟨π⟩
      · intro x hx
        refine ⟨by simp, fun a => ?_⟩
        rw [hzero a]
        exact ⟨π, hx⟩
    · have hself : (reachRight P u u).card ≤ d := by
        rw [reachRight_self]
        simp
      obtain ⟨e, π₁, π₂, hlen, hle, hgt, hact⟩ :=
        exists_first_right_cut_edge P d π ⟨.nil u⟩ hself (not_le.mp huv)
      obtain ⟨edges, hseg, hcross, hwalk, hactive⟩ := ih π₂ (by omega)
      refine ⟨e :: edges, ?_, ?_, ?_, ?_⟩
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero, segEndR_cons_zero] using hle
        | succ b => simpa [segStartR_cons_succ, segEndR_cons_succ] using hseg b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero] using hgt
        | succ b => simpa [segStartR_cons_succ] using hcross b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero, segEndR_cons_zero] using ⟨π₁⟩
        | succ b => simpa [segStartR_cons_succ, segEndR_cons_succ] using hwalk b
      · intro x hx
        obtain ⟨h1, he, h2⟩ := hact x hx
        obtain ⟨hedges, hsegs⟩ := hactive x h2
        refine ⟨fun e' he' => ?_, fun a => ?_⟩
        · rcases List.mem_cons.mp he' with rfl | he'
          · exact he
          · exact hedges e' he'
        · cases a using Fin.cases with
          | zero =>
            rw [segStartR_cons_zero, segEndR_cons_zero]
            exact ⟨π₁, h1⟩
          | succ b =>
            rw [segStartR_cons_succ, segEndR_cons_succ]
            exact hsegs b

private theorem card_filter_mem_reachRight_le [DecidableEq κ] {k q : ℕ}
    (P : NBP (κ ⊕ Fin m) α V)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (v : Fin (q + 1) → Fin V)
    (hsrc : P.HasWalk P.sourceNode (v 0))
    (htgt : P.HasWalk (v (Fin.last q)) P.targetNode)
    (hstep : ∀ a : Fin q, P.HasWalk (v a.castSucc) (v a.succ)) (i : Fin m) :
    #{a : Fin q | i ∈ reachRight P (v a.castSucc) (v a.succ)} ≤ k := by
  classical
  -- Stitch a walk witnessing `Sum.inr i` in every segment where `i ∈ reachRight`.
  have hchain : ∀ r : ℕ, (hr : r ≤ q) →
      ∃ π : NBP.Walk P (v 0) (v ⟨r, Nat.lt_succ_of_le hr⟩),
        #{a : Fin q | a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} ≤
          (π.tests.map Prod.fst).count (Sum.inr i) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨.nil _, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨π₁, hπ₁⟩ := ih (Nat.le_of_succ_le hr)
      let a₀ : Fin q := ⟨r, hr⟩
      have hseg : ∃ π₂ : NBP.Walk P (v a₀.castSucc) (v a₀.succ),
          (if i ∈ reachRight P (v a₀.castSucc) (v a₀.succ) then 1 else 0) ≤
            (π₂.tests.map Prod.fst).count (Sum.inr i) := by
        by_cases hi : i ∈ reachRight P (v a₀.castSucc) (v a₀.succ)
        · obtain ⟨π₂, hπ₂⟩ := (mem_reachRight P).mp hi
          refine ⟨π₂, ?_⟩
          rw [ite_eq_left hi]
          exact List.count_pos_iff.mpr hπ₂
        · obtain ⟨π₂⟩ := hstep a₀
          refine ⟨π₂, ?_⟩
          rw [ite_eq_right hi]
          exact Nat.zero_le _
      obtain ⟨π₂, hπ₂⟩ := hseg
      refine ⟨π₁.append π₂, ?_⟩
      rw [NBP.Walk.tests_append, List.map_append, List.count_append]
      have hcard_step :
          #{a : Fin q | a.val < r + 1 ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} =
            #{a : Fin q | a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} +
              if i ∈ reachRight P (v a₀.castSucc) (v a₀.succ) then 1 else 0 := by
        by_cases hi : i ∈ reachRight P (v a₀.castSucc) (v a₀.succ)
        · rw [ite_eq_left hi]
          have hins :
              (univ.filter fun a : Fin q =>
                a.val < r + 1 ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)) =
              insert a₀ (univ.filter fun a : Fin q =>
                a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)) := by
            ext a
            simp only [mem_filter, mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hmem⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact Or.inr ⟨h1, hmem⟩
              · exact Or.inl (Fin.ext h2)
            · rintro (rfl | ⟨hlt, hmem⟩)
              · exact ⟨Nat.lt_succ_self r, hi⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hmem⟩
          rw [hins, Finset.card_insert_of_notMem (by simp [a₀])]
        · rw [ite_eq_right hi, add_zero]
          congr 1
          ext a
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hmem⟩
            refine ⟨?_, hmem⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exact absurd ((Fin.ext h2 : a = a₀) ▸ hmem) hi
          · rintro ⟨hlt, hmem⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hmem⟩
      rw [hcard_step]
      exact Nat.add_le_add hπ₁ hπ₂
  -- Extend `πmid` to a full source-to-target route and apply `hreadR`.
  obtain ⟨πmid, hmid⟩ := hchain q le_rfl
  obtain ⟨πsrc⟩ := hsrc
  obtain ⟨πtgt⟩ := htgt
  let πfull : NBP.Walk P P.sourceNode P.targetNode := πsrc.append (πmid.append πtgt)
  have hcnt : (πfull.tests.map Prod.fst).count (Sum.inr i) ≤ k := by
    have hmem := (NBP.mem_routes_iff_exists_walk P πfull.tests).mpr ⟨πfull, rfl⟩
    convert hreadR πfull.tests hmem i
  have hmid_le : (πmid.tests.map Prod.fst).count (Sum.inr i) ≤
      (πfull.tests.map Prod.fst).count (Sum.inr i) := by
    dsimp only [πfull]
    simp only [NBP.Walk.tests_append, List.map_append, List.count_append]
    omega
  have hfilter_eq : (univ.filter fun a : Fin q => i ∈ reachRight P (v a.castSucc) (v a.succ)) =
      univ.filter fun a : Fin q => a.val < q ∧ i ∈ reachRight P (v a.castSucc) (v a.succ) := by
    ext a
    simp
  rw [hfilter_eq]
  exact hmid.trans (hmid_le.trans hcnt)

private theorem greedyRightCut_length_and_freq [DecidableEq κ] {k : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (hk : 1 ≤ k)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (edges : List (NBP.Edge P))
    (hcross : ∀ a : Fin edges.length,
      m / (4 * k) < #(reachRight P (segStartR P.sourceNode edges a.castSucc) (edges[a.val]).head))
    (hwalk : ∀ a : Fin (edges.length + 1),
      P.HasWalk (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)) :
    edges.length < 4 * k ^ 2 ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k) := by
  classical
  let cn := cutNodeR P.sourceNode P.targetNode edges
  have hstart : ∀ a : Fin (edges.length + 1),
      cn a.castSucc = segStartR P.sourceNode edges a := fun a => by
    dsimp only [cn, cutNodeR, segStartR]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hle : a.val ≤ edges.length := by
        have := a.isLt
        omega
      simp [h0, hle]
  have hc0 : cn 0 = P.sourceNode := by simp [cn, cutNodeR]
  have hclast : cn (Fin.last (edges.length + 1)) = P.targetNode := by
    simp [cn, cutNodeR]
  have hcstep : ∀ a : Fin (edges.length + 1), P.HasWalk (cn a.castSucc) (cn a.succ) := fun a => by
    rw [hstart a]
    obtain ⟨σ⟩ := hwalk a
    by_cases ha : a.val < edges.length
    · have hsucc : cn a.succ = (edges[a.val]'ha).head := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_left (by omega)]
        simp
      have hend : segEndR P.targetNode edges a = (edges[a.val]'ha).tail := by simp [segEndR, ha]
      rw [hsucc]
      exact ⟨(hend ▸ σ).append (.cons (edges[a.val]'ha) rfl rfl (.nil _))⟩
    · have hsucc : cn a.succ = P.targetNode := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_right (by omega)]
      have hend : segEndR P.targetNode edges a = P.targetNode := by simp [segEndR, ha]
      rw [hsucc]
      exact ⟨hend ▸ σ⟩
  have hsub : ∀ a : Fin (edges.length + 1),
      reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a) ⊆
        reachRight P (cn a.castSucc) (cn a.succ) := fun a => by
    rw [hstart a]
    by_cases ha : a.val < edges.length
    · have hsucc : cn a.succ = (edges[a.val]'ha).head := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_left (by omega)]
        simp
      have hend : segEndR P.targetNode edges a = (edges[a.val]'ha).tail := by simp [segEndR, ha]
      rw [hsucc, hend]
      exact reachRight_subset_of_hasWalk_right P ⟨.cons (edges[a.val]'ha) rfl rfl (.nil _)⟩
    · have hsucc : cn a.succ = P.targetNode := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_right (by omega)]
      have hend : segEndR P.targetNode edges a = P.targetNode := by simp [segEndR, ha]
      rw [hsucc, hend]
  -- Each right variable appears in at most `k` inter-cut segments.
  have hfreq_all : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} ≤ k :=
    card_filter_mem_reachRight_le P hreadR cn (hc0 ▸ ⟨.nil _⟩) (hclast ▸ ⟨.nil _⟩) hcstep
  have hfreq_seg : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k :=
    fun i => (Finset.card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact hsub a ha).trans (hfreq_all i)
  refine ⟨?_, hfreq_seg⟩
  -- Double-count variable incidences across segments to bound `edges.length < 4 * k ^ 2`.
  set d := m / (4 * k)
  have hsum_lo : edges.length * (d + 1) ≤
      ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ)) := by
    calc edges.length * (d + 1) = ∑ _a : Fin edges.length, (d + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          have h1 : cn a.castSucc.castSucc = segStartR P.sourceNode edges a.castSucc :=
            hstart a.castSucc
          have h2 : cn a.castSucc.succ = (edges[a.val]'a.isLt).head := by
            simp only [cn, cutNodeR, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte]
            rw [dite_eq_left (by omega)]
            simp
          rw [h1, h2]
          exact hcross a
  have hsum_hi :
      ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ)) ≤
        m * k := by
    have hdouble :
        ∑ a : Fin (edges.length + 1), #(reachRight P (cn a.castSucc) (cn a.succ)) =
          ∑ i : Fin m,
            #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp
    calc ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ))
        ≤ ∑ a : Fin (edges.length + 1), #(reachRight P (cn a.castSucc) (cn a.succ)) := by
          rw [Fin.sum_univ_castSucc]
          exact Nat.le_add_right _ _
      _ = ∑ i : Fin m,
            #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} :=
          hdouble
      _ ≤ ∑ _i : Fin m, k := Finset.sum_le_sum fun i _ => hfreq_all i
      _ = m * k := by simp
  have hlt_mk : m * k < 4 * k ^ 2 * (d + 1) := by
    have hlt : m * k < 4 * k * (d + 1) * k :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ m (by omega : 0 < 4 * k))
        (by omega : 0 < k)
    nlinarith [sq k]
  exact Nat.lt_of_mul_lt_mul_right ((hsum_lo.trans hsum_hi).trans_lt hlt_mk)

/-- A walk whose right-reachable variables avoid `D` has `Active (Sum.elim xL xR)` independent of
the coordinates in `D`. -/
private theorem walk_active_elim_iff_of_disjoint [DecidableEq α]
    (P : NBP (κ ⊕ Fin m) α V) {u v : Fin V} (D : Finset (Fin m))
    (hdisj : Disjoint (reachRight P u v) D) (σ : NBP.Walk P u v)
    (xL : κ → α) (xR yR : Fin m → α) (hxy : ∀ i ∉ D, xR i = yR i) :
    σ.Active (Sum.elim xL xR) ↔ σ.Active (Sum.elim xL yR) := by
  constructor
  · refine NBP.Walk.active_of_eq_on σ fun coord hcoord => ?_
    cases coord with
    | inl _ => rfl
    | inr i =>
      have hi : i ∈ reachRight P u v := (mem_reachRight P).mpr ⟨σ, hcoord⟩
      exact hxy i (Finset.disjoint_left.mp hdisj hi)
  · refine NBP.Walk.active_of_eq_on σ fun coord hcoord => ?_
    cases coord with
    | inl _ => rfl
    | inr i =>
      have hi : i ∈ reachRight P u v := (mem_reachRight P).mpr ⟨σ, hcoord⟩
      exact (hxy i (Finset.disjoint_left.mp hdisj hi)).symm

end GreedyRightCut

/-! ### Main right-projected base-`2^k` balanced-rectangle cover theorem -/

/-- **Right-coordinate projected base-`2^k` BRS balanced-rectangle cover**: if an `NBP` over
`κ ⊕ Fin m` tests every right coordinate `Sum.inr i` at most `k` times along every route (`1 ≤ k`,
`64 * k ^ 2 * 2 ^ k ≤ m`), there exists an `xL`-independent list `feet` of at most
`(P.wireCount + 1) ^ (4 * k ^ 2)` disjoint pairs `(A, B)` of cardinality `≥ m / (16 * 2 ^ k)`
such that for every left fixing `xL : κ → α`, `{xR | P.Accepts (Sum.elim xL xR)}` is covered by
balanced rectangles on the exact pairs `(A, B) ∈ feet`. -/
theorem NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow
    {κ α : Type*} [DecidableEq κ] [DecidableEq α] {m V k : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (hk : 1 ≤ k)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (hm : 64 * k ^ 2 * 2 ^ k ≤ m) :
    ∃ feet : List (Finset (Fin m) × Finset (Fin m)),
      feet.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ p ∈ feet, Disjoint p.fst p.snd ∧
        m / (16 * 2 ^ k) ≤ p.fst.card ∧ m / (16 * 2 ^ k) ≤ p.snd.card) ∧
      ∀ xL : κ → α, ∃ cover : List (BalancedRectangle m α (m / (16 * 2 ^ k))),
        cover.length = feet.length ∧
        (∀ idx (h : idx < cover.length) (h' : idx < feet.length),
          (cover[idx]).left = (feet[idx]).fst ∧
          (cover[idx]).right = (feet[idx]).snd) ∧
        (∀ R ∈ cover, R.toSet ⊆ {xR | P.Accepts (Sum.elim xL xR)}) ∧
        (∀ xR, P.Accepts (Sum.elim xL xR) → ∃ R ∈ cover, xR ∈ R.toSet) := by
  classical
  set s := m / (16 * 2 ^ k)
  let enc (edges : List (NBP.Edge P)) : Fin (4 * k ^ 2) → Option (NBP.Edge P) :=
    fun i => edges[i.val]?
  let Code := Fin (4 * k ^ 2) → Option (NBP.Edge P)
  let GoodCut (edges : List (NBP.Edge P)) : Prop :=
    edges.length < 4 * k ^ 2 ∧
    (∀ a : Fin (edges.length + 1),
      (reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)).card ≤
        m / (4 * k)) ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k)
  let HasCut (c : Code) : Prop := ∃ edges : List (NBP.Edge P), GoodCut edges ∧ enc edges = c
  let cutRightVars (edges : List (NBP.Edge P)) : Finset (Fin m) :=
    (edges.filterMap fun e =>
      match e.label with | some (Sum.inr i, _) => some i | _ => none).toFinset
  have hcutRight_card : ∀ edges : List (NBP.Edge P), edges.length < 4 * k ^ 2 →
      (cutRightVars edges).card ≤ 4 * k ^ 2 := fun edges hlen =>
    calc (cutRightVars edges).card
        ≤ (edges.filterMap fun e => match e.label with
            | some (Sum.inr i, _) => some i | _ => none).length := List.toFinset_card_le _
      _ ≤ edges.length := List.length_filterMap_le _ _
      _ ≤ 4 * k ^ 2 := hlen.le
  -- Choose `xL`-independent `(S, A, B)` for every good cut `edges`.
  have hcut_split : ∀ (c : Code) (hc : HasCut c),
      let edges := hc.choose
      ∃ (S : Finset (Fin (edges.length + 1))) (A B : Finset (Fin m)),
        Disjoint A B ∧ Disjoint A (cutRightVars edges) ∧ Disjoint B (cutRightVars edges) ∧
        (∀ a ∈ S, Disjoint (reachRight P (segStartR P.sourceNode edges a)
          (segEndR P.targetNode edges a)) B) ∧
        (∀ a ∉ S, Disjoint (reachRight P (segStartR P.sourceNode edges a)
          (segEndR P.targetNode edges a)) A) ∧
        s ≤ A.card ∧ s ≤ B.card := fun c hc =>
    exists_balanced_disjoint_sets_of_bounded_freq_two_pow hk hm
      (fun a => reachRight P (segStartR P.sourceNode hc.choose a)
        (segEndR P.targetNode hc.choose a))
      hc.choose_spec.left.right.left hc.choose_spec.left.right.right
      (cutRightVars hc.choose) (hcutRight_card hc.choose hc.choose_spec.left.left)
  let goodCodes : Finset Code := univ.filter HasCut
  let codeList := goodCodes.attach.toList
  let footOf (c : {c : Code // c ∈ goodCodes}) : Finset (Fin m) × Finset (Fin m) :=
    let hc : HasCut c.val := (mem_filter.mp c.property).right
    let hsp := hcut_split c.val hc
    (hsp.choose_spec.choose, hsp.choose_spec.choose_spec.choose)
  let feet : List (Finset (Fin m) × Finset (Fin m)) := codeList.map footOf
  refine ⟨feet, ?_, ?_, ?_⟩
  · -- Cardinality bound `feet.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`.
    calc feet.length = codeList.length := List.length_map _
      _ = goodCodes.card := by simp [codeList]
      _ ≤ Fintype.card Code := Finset.card_le_univ goodCodes
      _ = (P.wireCount + 1) ^ (4 * k ^ 2) := by
          simp only [Code, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, NBP.card_edge]
  · -- Foot disjointness and size `≥ s`.
    intro p hp
    rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
    let hc : HasCut c.val := (mem_filter.mp c.property).right
    have hspec := (hcut_split c.val hc).choose_spec.choose_spec.choose_spec
    exact ⟨hspec.left, hspec.right.right.right.right.right.left,
      hspec.right.right.right.right.right.right⟩
  · -- Build the `xL`-dependent cover on the exact same foot list `feet`.
    intro xL
    let rectOf (c : {c : Code // c ∈ goodCodes}) : BalancedRectangle m α s :=
      let hc : HasCut c.val := (mem_filter.mp c.property).right
      let edges := hc.choose
      let hsp := hcut_split c.val hc
      let S := hsp.choose
      let A := hsp.choose_spec.choose
      let B := hsp.choose_spec.choose_spec.choose
      have hspec := hsp.choose_spec.choose_spec.choose_spec
      { left := A
        right := B
        disjoint := hspec.left
        card_left := hspec.right.right.right.right.right.left
        card_right := hspec.right.right.right.right.right.right
        predLeft := fun xR => (∀ e ∈ edges, e.on (Sum.elim xL xR) = true) ∧
          ∀ a ∈ S, ∃ σ : NBP.Walk P (segStartR P.sourceNode edges a)
            (segEndR P.targetNode edges a), σ.Active (Sum.elim xL xR)
        predRight := fun xR =>
          ∀ a ∉ S, ∃ σ : NBP.Walk P (segStartR P.sourceNode edges a)
            (segEndR P.targetNode edges a), σ.Active (Sum.elim xL xR)
        indepLeft := fun xR yR hxy => by
          refine and_congr (forall₂_congr fun e he => ?_)
            (forall₂_congr fun a ha => exists_congr fun σ =>
              walk_active_elim_iff_of_disjoint P B (hspec.right.right.right.left a ha) σ xL xR
                yR hxy)
          change e.wire.on (Sum.elim xL xR) = true ↔ e.wire.on (Sum.elim xL yR) = true
          cases hl : e.wire.label with
          | none => simp [NBP.Wire.on, hl]
          | some p =>
            rcases p with ⟨coord, val⟩
            cases coord with
            | inl u =>
              dsimp only [NBP.Wire.on]
              rw [hl]
              rfl
            | inr i =>
              have hiW : i ∈ cutRightVars edges := by
                rw [List.mem_toFinset, List.mem_filterMap]
                exact ⟨e, he, by simp [NBP.Edge.label, hl]⟩
              dsimp only [NBP.Wire.on]
              rw [hl, Option.all_some, Option.all_some, Sum.elim_inr, Sum.elim_inr,
                hxy i (Finset.disjoint_right.mp hspec.right.right.left hiW)]
        indepRight := fun xR yR hxy =>
          forall₂_congr fun a ha => exists_congr fun σ =>
            walk_active_elim_iff_of_disjoint P A (hspec.right.right.right.right.left a ha) σ xL xR
              yR hxy }
    let cover : List (BalancedRectangle m α s) := codeList.map rectOf
    refine ⟨cover, by simp [cover, feet], fun idx h h' => ?_, fun R hR => ?_, fun xR hxR => ?_⟩
    · simp only [cover, feet, List.getElem_map]
      exact ⟨rfl, rfl⟩
    · -- Soundness: every rectangle in `cover` lies inside the accepted slice.
      rcases List.mem_map.mp hR with ⟨c, _, rfl⟩
      rintro xR ⟨⟨hedges, hS⟩, hSc⟩
      refine (NBP.accepts_iff_exists_active_walk P (Sum.elim xL xR)).mpr
        (exists_active_walk_of_segmentsR P (Sum.elim xL xR) _ P.sourceNode P.targetNode hedges
          fun a => ?_)
      by_cases ha : a ∈ (hcut_split c.val (mem_filter.mp c.property).right).choose
      · exact hS a ha
      · exact hSc a ha
    · -- Completeness: cut any accepting walk greedily and look up its code in `goodCodes`.
      obtain ⟨π, hπ⟩ := (NBP.accepts_iff_exists_active_walk P (Sum.elim xL xR)).mp hxR
      obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
        exists_greedyRightCut P (m / (4 * k)) π.length π le_rfl
      obtain ⟨hlen, hfreq⟩ := greedyRightCut_length_and_freq P hk hreadR edges hcross hwalk
      let c : Code := enc edges
      have hc : HasCut c := ⟨edges, ⟨hlen, hcard, hfreq⟩, rfl⟩
      have hchoose_eq : hc.choose = edges := by
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < 4 * k ^ 2
        · have heq := congrFun hc.choose_spec.right ⟨i, hi⟩
          simpa only [enc, c] using heq
        · have h1 : hc.choose.length ≤ i := by
            have := hc.choose_spec.left.left
            omega
          have h2 : edges.length ≤ i := by omega
          rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      have hcmem : c ∈ goodCodes := mem_filter.mpr ⟨mem_univ c, hc⟩
      have hcmem_list : ⟨c, hcmem⟩ ∈ codeList := Finset.mem_toList.mpr (Finset.mem_attach _ _)
      refine ⟨rectOf ⟨c, hcmem⟩, List.mem_map_of_mem hcmem_list, ?_⟩
      obtain ⟨hedges, hsegs⟩ := hact (Sum.elim xL xR) hπ
      have hmem_of_eq : ∀ {e₁ e₂ : List (NBP.Edge P)} (heq : e₁ = e₂)
          (S₁ : Finset (Fin (e₁.length + 1))),
          (∀ e ∈ e₂, e.on (Sum.elim xL xR) = true) →
          (∀ a : Fin (e₂.length + 1),
            ∃ σ : NBP.Walk P (segStartR P.sourceNode e₂ a) (segEndR P.targetNode e₂ a),
              σ.Active (Sum.elim xL xR)) →
          ((∀ e ∈ e₁, e.on (Sum.elim xL xR) = true) ∧
            ∀ a ∈ S₁, ∃ σ : NBP.Walk P (segStartR P.sourceNode e₁ a) (segEndR P.targetNode e₁ a),
              σ.Active (Sum.elim xL xR)) ∧
          ∀ a ∉ S₁, ∃ σ : NBP.Walk P (segStartR P.sourceNode e₁ a) (segEndR P.targetNode e₁ a),
            σ.Active (Sum.elim xL xR) := by
        rintro e₁ _ rfl S₁ he hs
        exact ⟨⟨he, fun a _ => hs a⟩, fun a _ => hs a⟩
      exact hmem_of_eq hchoose_eq _ hedges hsegs

end Cslib.BranchingPrograms
