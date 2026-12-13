/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.SeparatedWitnesses
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Short hitting lists of rows for a fixed assignment

Given an assignment `X` with no separated list of `m⁴` witnesses, and a test `φ_g` whose
earlier layers already have depth-`m` decision trees on `S ⊆ R`, every small base `T ⊆ S`
has a list `P_T ⊆ S \ T` of at most `3 m⁸` rows meeting every extension `D ⊆ S` that
changes the answer of `φ_g`.

## Main results

* `Cslib.Complexity.HiddenValues.Model.exists_short_list`: Lemma 4.6.
-/

public section

namespace Cslib.Complexity.HiddenValues.Model

open Finset

open Classical in
/-- In any finite directed graph with outdegree at most `k`, there is an independent set
of size at least `|V| / (2k + 1)`. -/
private theorem exists_independent_of_outdegree_le {α : Type*} (V : Finset α)
    (edge : α → α → Prop) (k : ℕ)
    (hout : ∀ u ∈ V, #{v ∈ V | v ≠ u ∧ edge u v} ≤ k) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ edge u v) ∧ #V ≤ (2 * k + 1) * #I := by
  induction hcard : #V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, by simp, by simp [← hcard]⟩
    -- Sum of outdegrees + indegrees is at most `2 * k * #V`.
    have hsum_out : ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ edge u v} ≤ #V * k := by
      refine (sum_le_card_nsmul _ _ k hout).trans ?_
      rw [smul_eq_mul]
    have hsum_in : ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ edge v u} =
        ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ edge u v} := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h : u = v
      · simp [h]
      · simp [h, Ne.symm h]
    have hsum_deg :
        ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} ≤ #V * (2 * k) := by
      have hpt : ∀ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} ≤
          #{v ∈ V | v ≠ u ∧ edge u v} + #{v ∈ V | v ≠ u ∧ edge v u} := by
        intro u _
        have hsub : {v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} ⊆
            {v ∈ V | v ≠ u ∧ edge u v} ∪ {v ∈ V | v ≠ u ∧ edge v u} := by
          intro v hv
          obtain ⟨hvV, hne, hor⟩ := mem_filter.mp hv
          rcases hor with h1 | h2
          · exact mem_union_left _ (mem_filter.mpr ⟨hvV, hne, h1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hvV, hne, h2⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      calc
        ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)}
          ≤ ∑ u ∈ V, (#{v ∈ V | v ≠ u ∧ edge u v} + #{v ∈ V | v ≠ u ∧ edge v u}) :=
            sum_le_sum hpt
        _ = (∑ u ∈ V, #{v ∈ V | v ≠ u ∧ edge u v}) +
              (∑ u ∈ V, #{v ∈ V | v ≠ u ∧ edge v u}) := sum_add_distrib
        _ ≤ #V * (2 * k) := by nlinarith
    -- There exists a vertex `u ∈ V` of undirected degree at most `2 * k`.
    have hex : ∃ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} ≤ 2 * k := by
      by_contra hall
      push Not at hall
      have hgt : #V * (2 * k + 1) ≤ ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} := by
        calc
          #V * (2 * k + 1) = ∑ _u ∈ V, (2 * k + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ V, #{v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)} :=
              sum_le_sum fun u hu => hall u hu
      have hpos : 0 < #V := card_pos.mpr hne
      nlinarith
    obtain ⟨u, huV, hudeg⟩ := hex
    let N := insert u {v ∈ V | v ≠ u ∧ (edge u v ∨ edge v u)}
    have hNcard : #N ≤ 2 * k + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right hudeg 1)
    have hlt : #(V \ N) < n := by
      rw [← hcard]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun heq => (mem_sdiff.mp (heq ▸ huV)).2 (mem_insert_self u _)⟩)
    have hout' : ∀ x ∈ V \ N, #{v ∈ V \ N | v ≠ x ∧ edge x v} ≤ k := by
      intro x hx
      refine (card_le_card fun v hv => ?_).trans (hout x (mem_sdiff.mp hx).1)
      obtain ⟨hvVN, hne, he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_sdiff.mp hvVN).1, hne, he⟩
    obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih #(V \ N) hlt (V \ N) hout' rfl
    have hu_not : u ∉ I' := fun hu => (mem_sdiff.mp (hI'sub hu)).2 (mem_insert_self u _)
    refine ⟨insert u I', insert_subset huV (hI'sub.trans sdiff_subset), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · intro hedge
        have hyN : y ∈ N :=
          mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hI'sub hy')).1, hxy.symm, .inl hedge⟩)
        exact (mem_sdiff.mp (hI'sub hy')).2 hyN
      · intro hedge
        have hxN : x ∈ N :=
          mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hI'sub hx')).1, hxy, .inr hedge⟩)
        exact (mem_sdiff.mp (hI'sub hx')).2 hxN
      · exact hI'ind x hx' y hy' hxy
    · rw [card_insert_of_notMem hu_not, Nat.mul_succ, ← hcard]
      exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add hI'card hNcard)

variable {R P Top : Type*} {V : R ⊕ P → Type*} {d w : ℕ}
  [Fintype R] [Fintype P] [∀ a, Fintype (V a)]

/-- Given depth-`m` decision trees on `S` for all internal tests strictly below `g`, the paths
along the addresses of an expanded term `τ ∈ expanded m g T` at any `Y ⊆ S` yield a
certificate `C ⊆ S` of size at most `m^2`. -/
private theorem exists_term_certificate (M : Model R P Top V d w) {m : ℕ} (hm : 1 ≤ m)
    (X : ∀ a, V a) (S : Finset R) (g : P ⊕ Top)
    (hEarlier : ∀ p : P, (M.layer p).val < M.testLayer g →
      ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p)))
    {T : Finset R} {τ : Term V} (hτ : τ ∈ M.expanded m g T)
    {Y : Finset R} (hYS : Y ⊆ S) :
    ∃ C ⊆ S, #C ≤ m ^ 2 ∧
      ∀ Z ⊆ S, (∀ r ∈ C, r ∈ Z ↔ r ∈ Y) →
        ∀ a ∈ τ.addresses, M.enabled X Z a = M.enabled X Y a := by
  classical
  have htree : ∀ a ∈ τ.addresses, ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
      q.Computes (fun x => M.enabled X (S.filter fun r => x r) a) := by
    intro a ha
    have hbelow := M.addrBelow_of_mem_expanded hτ ha
    cases a with
    | inl r =>
      refine ⟨.node r (.leaf true) (.leaf (decide (r ∉ S))), hm, fun x => ?_⟩
      cases hx : x r <;> simp [DecisionTree.eval, hx, M.enabled_inl]
    | inr p => exact hEarlier p hbelow
  choose q hdepth heval using fun a : τ.addresses => htree a.val a.property
  let bits (D : Finset R) (r : R) : Bool := decide (r ∈ D)
  have hread (a : τ.addresses) (D : Finset R) (hDS : D ⊆ S) :
      (q a).eval (bits D) = M.enabled X D a.val := by
    have hfilt : (S.filter fun r => bits D r) = D := by
      ext r
      simp only [mem_filter, bits, decide_eq_true_eq]
      exact and_iff_right_of_imp fun hr => hDS hr
    simpa only [hfilt] using heval a (bits D)
  let rawC := τ.addresses.attach.biUnion fun a => (q a).queries (bits Y)
  refine ⟨rawC ∩ S, inter_subset_right, ?_, ?_⟩
  · refine (card_le_card inter_subset_left).trans ?_
    refine (card_biUnion_le_card_mul _ _ m fun a _ =>
      ((q a).card_queries_le_depth _).trans (hdepth a)).trans ?_
    rw [card_attach, sq]
    exact Nat.mul_le_mul_right m (τ.card_addresses_le.trans (M.width_le_of_mem_expanded hτ))
  · intro Z hZS hagree a ha
    let j : τ.addresses := ⟨a, ha⟩
    rw [← hread j Z hZS, ← hread j Y hYS]
    refine (q j).eval_eq_of_forall_mem_queries fun r hr => ?_
    by_cases hrS : r ∈ S
    · have hrC : r ∈ rawC ∩ S :=
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, mem_attach _ j, hr⟩, hrS⟩
      simp [bits, hagree r hrC]
    · have hrZ : r ∉ Z := fun h => hrS (hZS h)
      have hrY : r ∉ Y := fun h => hrS (hYS h)
      simp [bits, hrZ, hrY]

/-- Lemma 4.6 (A short list of rows): For an assignment `X` with no separated list of `m^4`
witnesses, and a test `g` whose earlier layers have depth-`m` decision trees on `S`, every
base `T ⊆ S` of size at most `m` has a hitting list `P_T ⊆ S \ T` of size at most `3 * m^8`. -/
theorem exists_short_list [DecidableEq R] (M : Model R P Top V d w) {m : ℕ} (hm : 1 ≤ m)
    (hw : widthSum w d ≤ m) (X : ∀ a, V a)
    (hno : ∀ g : P ⊕ Top, ∀ T : Finset R, #T ≤ m → M.evalTest X T g = false →
      ¬ ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list)
    (S : Finset R) (g : P ⊕ Top)
    (hEarlier : ∀ p : P, (M.layer p).val < M.testLayer g →
      ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p)))
    {T : Finset R} (hTS : T ⊆ S) (hTm : #T ≤ m) :
    ∃ PT ⊆ S \ T, #PT ≤ 3 * m ^ 8 ∧
      ∀ D, T ⊆ D → D ⊆ S → M.evalTest X D g ≠ M.evalTest X T g →
        ¬ Disjoint (D \ T) PT := by
  classical
  -- Case 1: `T` accepts.
  by_cases hTacc : M.evalTest X T g = true
  · obtain ⟨τ, hτ, hholds⟩ := (M.evalTest_iff_exists_expanded hw subset_rfl X).mp hTacc
    obtain ⟨C, hCS, hCcard, hCagree⟩ := exists_term_certificate M hm X S g hEarlier hτ hTS
    refine ⟨C \ T, sdiff_subset_sdiff hCS subset_rfl, ?_, ?_⟩
    · refine (card_le_card sdiff_subset).trans (hCcard.trans ?_)
      have hpow : m ^ 2 ≤ m ^ 8 := Nat.pow_le_pow_right hm (by decide)
      omega
    · intro D hTD hDS hne hdisj
      apply hne
      rw [hTacc]
      refine M.evalTest_of_mem_expanded hτ hTD (hholds.of_agree (hCagree D hDS fun r hr => ?_))
      constructor
      · intro hrD
        by_contra hrT
        exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨hrD, hrT⟩) (mem_sdiff.mpr ⟨hr, hrT⟩)
      · exact fun hrT => hTD hrT
  -- Case 2: `T` rejects.
  have hTrej : M.evalTest X T g = false := Bool.eq_false_iff.mpr hTacc
  -- Every accepting extension `D` contains an accepting addition `U ⊆ D \ T` of size `≤ m^2`.
  have hsmall_add : ∀ D, T ⊆ D → D ⊆ S → M.evalTest X D g = true →
      ∃ U ⊆ D \ T, #U ≤ m ^ 2 ∧ M.evalTest X (T ∪ U) g = true := by
    intro D hTD hDS hDacc
    obtain ⟨τ, hτ, hholds⟩ := (M.evalTest_iff_exists_expanded hw hTD X).mp hDacc
    obtain ⟨C, hCS, hCcard, hCagree⟩ := exists_term_certificate M hm X S g hEarlier hτ hDS
    let U := (D ∩ C) \ T
    have hUsub : U ⊆ D \ T := sdiff_subset_sdiff inter_subset_left subset_rfl
    have hUcard : #U ≤ m ^ 2 := (card_le_card (sdiff_subset.trans inter_subset_right)).trans hCcard
    have hTUS : T ∪ U ⊆ S := union_subset hTS (hUsub.trans (sdiff_subset.trans hDS))
    refine ⟨U, hUsub, hUcard, M.evalTest_of_mem_expanded hτ subset_union_left
      (hholds.of_agree (hCagree (T ∪ U) hTUS fun r hr => ?_))⟩
    simp only [U, mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (hrT | ⟨⟨hrD, _⟩, _⟩)
      · exact hTD hrT
      · exact hrD
    · intro hrD
      by_cases hrT : r ∈ T
      · exact Or.inl hrT
      · exact Or.inr ⟨⟨hrD, hr⟩, hrT⟩
  -- Take a maximal pairwise disjoint family of small accepting additions `U ⊆ S \ T`.
  let validAdd : Finset (Finset R) :=
    (S \ T).powerset.filter fun U => #U ≤ m ^ 2 ∧ M.evalTest X (T ∪ U) g = true
  let disjFamilies : Finset (Finset (Finset R)) :=
    validAdd.powerset.filter fun fam => (fam : Set (Finset R)).PairwiseDisjoint id
  have hne_fam : disjFamilies.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨fam, hfam_mem, hfam_max⟩ := disjFamilies.exists_max_image Finset.card hne_fam
  have hfam_sub : fam ⊆ validAdd := mem_powerset.mp (mem_filter.mp hfam_mem).1
  have hfam_disj : (fam : Set (Finset R)).PairwiseDisjoint id := (mem_filter.mp hfam_mem).2
  let PT := fam.biUnion id
  have hPT_sub : PT ⊆ S \ T := by
    intro r hr
    obtain ⟨U, hUfam, hrU⟩ := mem_biUnion.mp hr
    exact mem_powerset.mp (mem_filter.mp (hfam_sub hUfam)).1 hrU
  -- Maximality implies `PT` meets every accepting extension.
  have hPT_meets : ∀ D, T ⊆ D → D ⊆ S → M.evalTest X D g ≠ M.evalTest X T g →
      ¬ Disjoint (D \ T) PT := by
    intro D hTD hDS hne hdisj
    have hDacc : M.evalTest X D g = true := by
      cases h : M.evalTest X D g
      · exact (hne (h.trans hTrej.symm)).elim
      · rfl
    obtain ⟨U, hUD, hUcard, hUacc⟩ := hsmall_add D hTD hDS hDacc
    have hUvalid : U ∈ validAdd :=
      mem_filter.mpr ⟨mem_powerset.mpr (hUD.trans (sdiff_subset_sdiff hDS subset_rfl)),
        hUcard, hUacc⟩
    have hUdisj_all : ∀ V ∈ fam, Disjoint U V := fun V hV =>
      Disjoint.mono hUD (subset_biUnion_of_mem id hV) hdisj
    have hUnot : U ∉ fam := by
      intro hUfam
      have hUempty : U = ∅ := disjoint_self.mp (hUdisj_all U hUfam)
      rw [hUempty, union_empty, hTrej] at hUacc
      exact Bool.false_ne_true hUacc
    have hins_mem : insert U fam ∈ disjFamilies := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hUvalid hfam_sub), ?_⟩
      intro A hA B hB hAB
      rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB with rfl | hB'
      · exact (hAB rfl).elim
      · exact hUdisj_all B hB'
      · exact (hUdisj_all A hA').symm
      · exact hfam_disj hA' hB' hAB
    have hle := hfam_max (insert U fam) hins_mem
    rw [card_insert_of_notMem hUnot] at hle
    omega
  -- Bound `#fam < (2 * m^2 + 1) * m^4` via Lemma 4.5 and the directed-graph independent-set lemma.
  have hwit : ∀ U : fam, ∃ τ ∈ M.expanded m g T, τ.Holds X (M.enabled X (T ∪ U.val)) := by
    intro U
    have hUacc := (mem_filter.mp (hfam_sub U.property)).2.2
    exact (M.evalTest_iff_exists_expanded hw subset_union_left X).mp hUacc
  choose τ hτmem hτholds using hwit
  have hcert : ∀ U : fam, ∃ C ⊆ S, #C ≤ m ^ 2 ∧
      ∀ Z ⊆ S, (∀ r ∈ C, r ∈ Z ↔ r ∈ T) →
        ∀ a ∈ (τ U).addresses, M.enabled X Z a = M.enabled X T a :=
    fun U => exists_term_certificate M hm X S g hEarlier (hτmem U) hTS
  choose cert hcertS hcertCard hcertAgree using hcert
  let edge (U V : fam) : Prop := ¬ Disjoint (cert U) V.val
  have hout : ∀ U ∈ (univ : Finset fam),
      #{V ∈ (univ : Finset fam) | V ≠ U ∧ edge U V} ≤ m ^ 2 := by
    intro U _
    let N := (univ : Finset fam).filter fun V => V ≠ U ∧ edge U V
    have hpick : ∀ V : N, ∃ r ∈ cert U, r ∈ V.val.val := by
      intro V
      obtain ⟨r, hrC, hrV⟩ := not_disjoint_iff.mp (mem_filter.mp V.property).2.2
      exact ⟨r, hrC, hrV⟩
    choose f hfC hfV using hpick
    have hinj : Function.Injective (fun V : N => (⟨f V, hfC V⟩ : cert U)) := by
      intro V W heq
      have hfeq : f V = f W := congrArg Subtype.val heq
      by_contra hne
      have hdis := hfam_disj V.val.property W.val.property
        (fun h => hne (Subtype.ext (Subtype.ext h)))
      exact disjoint_left.mp hdis (hfV V) (hfeq ▸ hfV W)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact hle.trans (hcertCard U)
  obtain ⟨I, _, hIind, hIcard⟩ :=
    exists_independent_of_outdegree_le (univ : Finset fam) edge (m ^ 2) (by convert hout)
  have hIlt : #I < m ^ 4 := by
    by_contra hge
    push Not at hge
    let e := I.equivFin
    let pick (i : Fin (m ^ 4)) : fam := (e.symm ⟨i.val, i.isLt.trans_le hge⟩).val
    have hpick_inj : Function.Injective pick := by
      intro i j heq
      have := e.symm.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun x : Fin #I => x.val) this)
    have hsep : M.Separated m X g T fun i => (T ∪ (pick i).val, τ (pick i)) := by
      refine ⟨fun i => ⟨subset_union_left, hτmem (pick i), hτholds (pick i)⟩, ?_⟩
      intro i j hij a ha
      have hne : pick i ≠ pick j := fun h => hij (hpick_inj h)
      have hnotedge : ¬ edge (pick i) (pick j) :=
        hIind (pick i) (e.symm ⟨i.val, i.isLt.trans_le hge⟩).property
          (pick j) (e.symm ⟨j.val, j.isLt.trans_le hge⟩).property hne
      have hdisj : Disjoint (cert (pick i)) (pick j).val := not_not.mp hnotedge
      have hsubS : T ∪ (pick j).val ⊆ S :=
        union_subset hTS ((mem_powerset.mp (mem_filter.mp (hfam_sub (pick j).property)).1).trans
          sdiff_subset)
      refine hcertAgree (pick i) (T ∪ (pick j).val) hsubS (fun r hrC => ?_) a ha
      simp only [mem_union]
      exact or_iff_left fun hrV => disjoint_left.mp hdisj hrC hrV
    exact hno g T hTm hTrej ⟨_, hsep⟩
  -- Deduce `#PT ≤ 3 * m^8`.
  have hfam_card : #fam ≤ (2 * m ^ 2 + 1) * m ^ 4 := by
    rw [← Fintype.card_coe, ← card_univ]
    exact hIcard.trans (Nat.mul_le_mul_left _ hIlt.le)
  have hPT_card : #PT ≤ 3 * m ^ 8 := by
    have h1 : #PT ≤ (2 * m ^ 2 + 1) * m ^ 4 * m ^ 2 :=
      (card_biUnion_le_card_mul _ _ (m ^ 2) fun U hU => (mem_filter.mp (hfam_sub hU)).2.1).trans
        (Nat.mul_le_mul_right _ hfam_card)
    have hle : 2 * m ^ 2 + 1 ≤ 3 * m ^ 2 := by
      have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
      omega
    exact h1.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)).trans_eq
      (by rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]))
  exact ⟨PT, hPT_sub, hPT_card, hPT_meets⟩

end Cslib.Complexity.HiddenValues.Model
