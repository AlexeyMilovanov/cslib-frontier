/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XorChoice.TriangleUnion
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# NP-completeness of XOR choice with three candidates and zero target

Start with a regular exact cover instance. Give each element a list of the three triples
containing it. In the block for a triple, the word for an element sets the two positions
of the other elements. The three masks are `011`, `101` and `110`. A zero XOR means
that a triple is chosen by all its elements or by none, precisely the exact cover condition.
Ordered triples have separate blocks even when they are permutations of the same set.

The source is positive exact-one SAT with three distinct variables per clause and at
most three occurrences per variable. The existing `ThreeExactCoverRegular.reduce3Reg`
compiler produces regular instances on all inputs. This includes malformed formulas, so
the composed map always respects the output restrictions. This is an original combination
of the library results with the incidence-mask construction, with no priority claim.

## Main results

* `Cslib.Complexity.XorChoice.ThreeZero.npComplete` gives NP-completeness with three words
  per list, uniform widths and a zero target.
* `Cslib.Complexity.XorChoice.ThreeZeroPairs.npComplete` additionally requires distinct
  weight-two words within each list.
* `Cslib.Complexity.XorChoice.ThreeZeroTriangles.npComplete` restricts the incidence graph
  to a disjoint union of triangles with no repeated edges.
* `Cslib.Complexity.XorChoice.npComplete` gives the unrestricted result.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Finset

namespace XorChoice

/-- XOR choice restricted to exactly three entries per list, all of the target width,
and the all-zero target. As in `XorChoice`, the target width is part of the input. -/
@[expose] def ThreeZero : Set XorChoiceInstance :=
  {a | (∀ r ∈ a.lists, r.length = 3 ∧ ∀ w ∈ r, w.length = a.target.length) ∧
    (∀ b ∈ a.target, b = false) ∧ a ∈ XorChoice}

private def valid (a : XorChoiceInstance) : Bool :=
  (a.lists.all fun r => (r.length == 3) && r.all fun w => w.length == a.target.length) &&
    a.target.all (!·)

private theorem valid_polyTime : ComputableInPolyTime valid encXorChoice encBool := by
  polytime [valid]

/-- The extra restrictions on XOR choice are deterministic polynomial-time tests. -/
theorem ThreeZero.mem_NP : ThreeZero ∈ NP encXorChoice := by
  refine mem_NP_of_guard valid_polyTime XorChoice.mem_NP fun a => ?_
  simp [ThreeZero, valid, and_assoc]

/-- The subproblem where the three words in each list are distinct and each word
contains exactly two set bits. -/
@[expose] def ThreeZeroPairs : Set XorChoiceInstance :=
  {a | (∀ r ∈ a.lists, r.Nodup ∧ ∀ w ∈ r, w.count true = 2) ∧ a ∈ ThreeZero}

private def pairs (a : XorChoiceInstance) : Bool :=
  a.lists.all fun r => decide r.Nodup && r.all fun w => w.count true == 2

private theorem pairs_polyTime : ComputableInPolyTime pairs encXorChoice encBool := by
  polytime [pairs]

private def positions (C : List (List ℕ)) : List (List ℕ × ℕ) :=
  C.flatMap fun S => S.map fun v => (S, v)

private def word (C : List (List ℕ)) (u : ℕ) (S : List ℕ) : List Bool :=
  (positions C).map fun p => decide (p.1 = S ∧ p.2 ≠ u)

private def options (C : List (List ℕ)) (u : ℕ) : List (List Bool) :=
  (C.filter fun S => decide (u ∈ S)).map (word C u)

/-- One row per element, with one option for each incident triple. Each triple has its
own three-bit block. Selecting it at `u` sets the two bits other than the one for `u`. -/
private def fromCover (C : List (List ℕ)) : XorChoiceInstance where
  lists := C.flatten.dedup.map (options C)
  target := List.replicate (positions C).length false

private theorem fromCover_polyTime :
    ComputableInPolyTime fromCover encNatSetList encXorChoice := by
  unfold fromCover
  apply encXorChoice_mk_polyTime
  · polytime [options, word, positions, encNatSetList, encXorLists]
  · polytime [positions, encNatSetList]

private theorem mem_options {C : List (List ℕ)} {u : ℕ} {w : List Bool} :
    w ∈ options C u ↔ ∃ S ∈ C, u ∈ S ∧ word C u S = w := by
  simp [options, and_assoc]

private theorem choices {C : List (List ℕ)} {U : List ℕ} {ws : List (List Bool)}
    (hu : U.Nodup) (h : List.Forall₂ (fun xs w => w ∈ xs) (U.map (options C)) ws) :
    ∃ f : ℕ → List ℕ, (∀ u ∈ U, f u ∈ C ∧ u ∈ f u) ∧ ws = U.map fun u => word C u (f u) := by
  induction U generalizing ws with
  | nil =>
    cases h
    exact ⟨fun _ => [], by simp⟩
  | cons u U ih =>
    cases h with
    | cons h hs =>
      obtain ⟨S, hS, hmem, rfl⟩ := mem_options.mp h
      obtain ⟨hn, hu⟩ := List.nodup_cons.mp hu
      obtain ⟨f, hf, rfl⟩ := ih hu hs
      let g := Function.update f u S
      have eq (v) (hv : v ∈ U) : g v = f v :=
        Function.update_of_ne (fun e : v = u => hn (e ▸ hv)) _ _
      refine ⟨g, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [g] using And.intro hS hmem
        · rw [eq v hv]
          exact hf v hv
      · rw [List.map_cons, show g u = S from Function.update_self ..]
        exact congrArg (_ :: ·) (List.map_congr_left fun v hv => by rw [eq v hv])

private theorem xor_map_zero_iff {α β : Type*} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (ps : List β) (F : α → β → Bool) :
    BitString.listXor ps.length (U.map fun u => ps.map (F u)) = List.replicate ps.length false ↔
      ∀ p ∈ ps, ∑ u ∈ U.toFinset, F u p = 0 := by
  have he : BitString.listXor ps.length (U.map fun u => ps.map (F u)) =
      ps.map fun p => ∑ u ∈ U.toFinset, F u p := by
    rw [← List.ofFn_getElem_eq_map U, BitString.listXor_eq_ofFn_sum]
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    have h : i < ps.length := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_map, Finset.sum_apply, List.sum_toFinset _ hu,
      ← List.ofFn_getElem_eq_map U, List.sum_ofFn]
    simp [BitString.ofList, List.getD, List.getElem?_eq_getElem h]
  rw [he, List.map_eq_replicate_iff]
  rfl

private theorem mem_positions {C : List (List ℕ)} {p : List ℕ × ℕ} :
    p ∈ positions C ↔ p.1 ∈ C ∧ p.2 ∈ p.1 := by
  rcases p with ⟨S, v⟩
  simp [positions]

private theorem xor_zero_iff (C : List (List ℕ)) (f : ℕ → List ℕ) :
    BitString.listXor (positions C).length (C.flatten.dedup.map fun u => word C u (f u)) =
      List.replicate (positions C).length false ↔
      ∀ S v, S ∈ C → v ∈ S →
        (∑ u ∈ C.flatten.toFinset, decide (S = f u)) = decide (S = f v) := by
  unfold word
  rw [xor_map_zero_iff _ (List.nodup_dedup _) (positions C)
    (fun u p => decide (p.1 = f u ∧ p.2 ≠ u))]
  simp only [List.toFinset_dedup, Prod.forall, mem_positions, and_imp]
  refine forall_congr' fun S => forall_congr' fun v => forall_congr' fun hS =>
    forall_congr' fun hv => ?_
  have hmem : v ∈ C.flatten.toFinset := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨S, hS, hv⟩)
  have he : (∑ u ∈ C.flatten.toFinset, decide (S = f u ∧ v ≠ u)) =
      ∑ u ∈ C.flatten.toFinset.erase v, decide (S = f u) := by
    rw [← Finset.filter_ne', sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : v = u <;> simp [h, Bool.zero_eq_false, eq_comm (a := u) (b := v)]
  rw [he, sum_erase_eq_sub hmem, sub_eq_zero]

private theorem cover_of_choice {C : List (List ℕ)} (h : fromCover C ∈ XorChoice) :
    ∃ D, IsExactCover C D := by
  obtain ⟨ws, hw, _, hz⟩ := h
  obtain ⟨f, hf, rfl⟩ := choices (C := C) (List.nodup_dedup C.flatten) hw
  simp only [List.mem_dedup] at hf
  simp only [fromCover, List.length_replicate] at hz
  have ha := (xor_zero_iff C f).mp hz
  refine ⟨C.flatten.toFinset.image f, ?_, ?_⟩
  · intro S hS
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
    exact (hf u (List.mem_toFinset.mp hu)).1
  · intro v hv
    refine card_eq_one.mpr ⟨f v, ?_⟩
    ext S
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hS, hvs⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
      obtain ⟨hc, hm⟩ := hf u (List.mem_toFinset.mp hu)
      exact of_decide_eq_true (((ha _ _ hc hvs).symm.trans (ha _ _ hc hm)).trans (by simp))
    · rintro rfl
      exact ⟨mem_image_of_mem f (List.mem_toFinset.mpr hv), (hf v hv).2⟩

private theorem choice_of_cover {C : List (List ℕ)} (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    {D : Finset (List ℕ)} (hd : IsExactCover C D) : fromCover C ∈ XorChoice := by
  choose! f hf using fun u hu => card_eq_one.mp (hd.2 u hu)
  have he (u) (hu : u ∈ C.flatten) (S) : S ∈ D ∧ u ∈ S ↔ S = f u := by
    rw [← mem_filter (p := fun S => u ∈ S), hf u hu, mem_singleton]
  refine ⟨C.flatten.dedup.map fun u => word C u (f u), ?_, ?_, ?_⟩
  · simp only [fromCover, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_same]
    intro u hu
    obtain ⟨hD, hmem⟩ := (he u (List.mem_dedup.mp hu) _).mpr rfl
    exact mem_options.mpr ⟨_, hd.1 _ hD, hmem, rfl⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    simp [word, fromCover]
  · simp only [fromCover, List.length_replicate]
    apply (xor_zero_iff C f).mpr
    intro S v hS hv
    have hsub : S.toFinset ⊆ C.flatten.toFinset := fun _ h =>
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨S, hS, List.mem_toFinset.mp h⟩)
    have hc (u) (hu : u ∈ C.flatten.toFinset) :
        S = f u ↔ S ∈ D ∧ u ∈ S := (he u (List.mem_toFinset.mp hu) S).symm
    rw [← sum_subset hsub (fun u hu h => by
      simp [hc u hu, List.mem_toFinset.mpr.mt h, Bool.zero_eq_false])]
    calc
      _ = ∑ _u ∈ S.toFinset, decide (S = f v) := by
        refine sum_congr rfl fun u hu => ?_
        simp [hc u (hsub hu), hc v (hsub (List.mem_toFinset.mpr hv)),
          List.mem_toFinset.mp hu, hv]
      _ = _ := by
        rw [sum_const, List.toFinset_card_of_nodup (ht S hS).2, (ht S hS).1]
        cases decide (S = f v) <;> decide

private theorem word_weight {C : List (List ℕ)} (hC : C.Nodup)
    {S : List ℕ} (hS : S ∈ C) (ht : S.length = 3 ∧ S.Nodup) {u : ℕ} (hu : u ∈ S) :
    (word C u S).count true = 2 := by
  rw [word, positions, List.count_eq_countP, List.countP_map, List.countP_flatMap,
    ← List.sum_toFinset _ hC, sum_eq_single_of_mem S (List.mem_toFinset.mpr hS)]
  · have hcard : (S.filter fun v => decide (v ≠ u)).length = 2 := by
      rw [← List.toFinset_card_of_nodup (ht.2.filter _), List.toFinset_filter]
      simp only [decide_eq_true_eq, filter_ne', card_erase_of_mem (List.mem_toFinset.mpr hu),
        List.toFinset_card_of_nodup ht.2, ht.1]
    simpa [Function.comp_def, List.countP_eq_length_filter, List.filter_map] using hcard
  · intro T _ hT
    simp [Function.comp_def, List.countP_map, hT]

private theorem word_injective {C : List (List ℕ)} {S T : List ℕ} {u v : ℕ}
    (hS : S ∈ C) (ht : S.length = 3 ∧ S.Nodup) (hu : u ∈ S)
    (he : word C u S = word C v T) : S = T ∧ u = v := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne (s := S.toFinset)
    (by simp [List.toFinset_card_of_nodup ht.2, ht.1]) u
  have eq := List.map_inj_left.mp he
  have h := eq (S, x) (mem_positions.mpr ⟨hS, List.mem_toFinset.mp hx⟩)
  have heq : S = T := (show S = T ∧ x ≠ v by simpa [hne] using h).1
  subst T
  have h' := eq (S, u) (mem_positions.mpr ⟨hS, hu⟩)
  exact ⟨rfl, by simpa using h'⟩

private theorem options_nodup {C : List (List ℕ)} (hC : C.Nodup)
    (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) (u : ℕ) : (options C u).Nodup := by
  apply (hC.filter _).map_on
  intro S hs T _ he
  obtain ⟨hS, hu⟩ := List.mem_filter.mp hs
  exact (word_injective hS (ht S hS) (of_decide_eq_true hu) he).1

private theorem edges_nodup {C : List (List ℕ)} (hC : C.Nodup)
    (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) : (fromCover C).lists.flatten.Nodup := by
  rw [fromCover, ← List.flatMap_def, List.nodup_flatMap]
  refine ⟨fun u _ => options_nodup hC ht u, (List.nodup_dedup _).pairwise_of_forall_ne ?_⟩
  intro u _ v _ hne w hw hw'
  obtain ⟨S, hS, hu, rfl⟩ := mem_options.mp hw
  obtain ⟨T, _, _, he⟩ := mem_options.mp hw'
  exact hne (word_injective hS (ht S hS) hu he.symm).2

private theorem other_vertices {S : List ℕ} {u : ℕ} (ht : S.length = 3 ∧ S.Nodup)
    (hu : u ∈ S) : ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      ∀ x ∈ S, x = u ∨ x = v ∨ x = w := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp ht.1
  have hn := ht.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨b, by simp, c, by simp, by grind⟩
  · exact ⟨c, by simp, a, by simp, by grind⟩
  · exact ⟨a, by simp, b, by simp, by grind⟩

private theorem edge_at {C : List (List ℕ)} {S : List ℕ} {u v w i j : ℕ}
    (hS : S ∈ C) (hw : w ∈ S) (huw : u ≠ w) (hvw : v ≠ w)
    (hi : i < (positions C).length) (ei : (positions C)[i] = (S, u))
    (hj : j < (positions C).length) (ej : (positions C)[j] = (S, v)) :
    Adjacent (fromCover C).lists.flatten i j := by
  refine ⟨word C w S, List.mem_flatten.mpr ⟨options C w, ?_, mem_options.mpr ⟨S, hS, hw, rfl⟩⟩,
    ?_, ?_⟩
  · exact List.mem_map.mpr ⟨w, List.mem_dedup.mpr (List.mem_flatten.mpr ⟨S, hS, hw⟩), rfl⟩
  · simp [word, hi, ei, huw]
  · simp [word, hj, ej, hvw]

private theorem fromCover_triangles {C : List (List ℕ)} (hC : C.Nodup)
    (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) : TriangleUnion (fromCover C) := by
  refine ⟨edges_nodup hC ht, ?_⟩
  simp only [fromCover, List.length_replicate]
  intro i hi
  obtain ⟨S, u, ei⟩ : ∃ S u, (positions C)[i] = (S, u) := ⟨_, _, rfl⟩
  have h := List.getElem_mem hi
  rw [ei] at h
  obtain ⟨hS, hu⟩ := mem_positions.mp h
  obtain ⟨v, hv, w, hw, huv, hvw, hwu, all⟩ := other_vertices (ht S hS) hu
  obtain ⟨j, hj, ej⟩ :=
    List.getElem_of_mem ((mem_positions (C := C) (p := (S, v))).mpr ⟨hS, hv⟩)
  obtain ⟨k, hk, ek⟩ :=
    List.getElem_of_mem ((mem_positions (C := C) (p := (S, w))).mpr ⟨hS, hw⟩)
  refine ⟨j, hj, k, hk, ?_, ?_, ?_, edge_at hS hw hwu.symm hvw hi ei hj ej,
    edge_at hS hu huv.symm hwu hj ej hk ek, edge_at hS hv hvw.symm huv hk ek hi ei, ?_⟩
  · rintro rfl
    exact huv (congrArg Prod.snd (ei.symm.trans ej))
  · rintro rfl
    exact hvw (congrArg Prod.snd (ej.symm.trans ek))
  · rintro rfl
    exact hwu (congrArg Prod.snd (ek.symm.trans ei))
  intro e he
  obtain ⟨r, hr, he⟩ := List.mem_flatten.mp he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨T, _, hx, rfl⟩ := mem_options.mp he
  by_cases hst : S = T
  · subst T
    rcases all x hx with rfl | rfl | rfl <;>
      simp [word, hi, hj, hk, ei, ej, ek, huv, hvw, hwu, Ne.symm huv, Ne.symm hvw, Ne.symm hwu]
  · simp [word, hi, hj, hk, ei, ej, ek, hst]

private theorem fromCover_shape {C : List (List ℕ)} (hC : C.Nodup)
    (ht : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hr : ∀ u ∈ C.flatten, C.countP (fun S => decide (u ∈ S)) = 3) :
    ∀ r ∈ (fromCover C).lists, r.length = 3 ∧ r.Nodup ∧
      ∀ w ∈ r, w.length = (fromCover C).target.length ∧ w.count true = 2 := by
  intro r h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  refine ⟨?_, options_nodup hC ht u, ?_⟩
  · rw [options, List.length_map, ← List.countP_eq_length_filter]
    exact hr _ (List.mem_dedup.mp hu)
  · intro w hw
    obtain ⟨S, hS, hm, rfl⟩ := mem_options.mp hw
    exact ⟨by simp [word, fromCover], word_weight hC hS (ht S hS) hm⟩

/-- The full edge set is a disjoint union of triangles on the target positions. -/
@[expose] def ThreeZeroTriangles : Set XorChoiceInstance :=
  {a | TriangleUnion a ∧ a ∈ ThreeZeroPairs}

/-- Hardness transfers to any restriction containing all distinct weight-two
three-choice instances on disjoint triangles with zero target. The same map works in
every case, since its output always satisfies these syntactic conditions. -/
private theorem hard_of_between {L : Set XorChoiceInstance}
    (hlo : ThreeZeroTriangles ⊆ L) (hhi : L ⊆ XorChoice) : NPHard encXorChoice L := by
  refine PositiveOneInExactThreeSATThree_npHard.trans
    ⟨fromCover ∘ ThreeExactCoverRegular.reduce3Reg,
      fromCover_polyTime.comp ThreeExactCoverRegular.computableInPolyTime_reduce3Reg, ?_⟩
  intro φ
  rw [← ThreeExactCoverRegular.reduce3Reg_mem_iff]
  obtain ⟨hC, ht, hr, _⟩ := ThreeExactCoverRegular.reduce3Reg_always_regular φ
  have shape := fromCover_shape hC ht hr
  constructor
  · rintro ⟨_, _, _, D, hd⟩
    refine hlo ⟨fromCover_triangles hC ht, ?_⟩
    refine ⟨fun r h => ⟨(shape r h).2.1, fun w hw => ((shape r h).2.2 w hw).2⟩,
      fun r h => ⟨(shape r h).1, fun w hw => ((shape r h).2.2 w hw).1⟩,
      ?_, choice_of_cover ht hd⟩
    exact fun _ hb => (List.mem_replicate.mp hb).2
  · exact fun h => ⟨hC, ht, hr, cover_of_choice (hhi h)⟩

/-- XOR choice is NP-complete, even for three distinct weight-two candidates per
list and an all-zero target. -/
theorem ThreeZeroPairs.npComplete : NPComplete encXorChoice ThreeZeroPairs := by
  refine ⟨mem_NP_of_guard pairs_polyTime ThreeZero.mem_NP ?_,
    hard_of_between (fun _ h => h.2) (fun _ h => h.2.2.2)⟩
  intro a
  simp [ThreeZeroPairs, pairs]

/-- Hardness persists when every vertex lies in an isolated triangle and no edge repeats. -/
theorem ThreeZeroTriangles.npComplete : NPComplete encXorChoice ThreeZeroTriangles :=
  ⟨TriangleUnion.mem_NP ThreeZeroPairs.npComplete.1,
    hard_of_between (fun _ h => h) (fun _ h => h.2.2.2.2)⟩

/-- XOR choice with exactly three entries per list and an all-zero target is NP-complete. -/
theorem ThreeZero.npComplete : NPComplete encXorChoice ThreeZero :=
  ⟨ThreeZero.mem_NP, hard_of_between (fun _ h => h.2.2) (fun _ h => h.2.2)⟩

/-- Unrestricted XOR choice is NP-complete under the explicit list encoding. -/
theorem npComplete : NPComplete encXorChoice XorChoice :=
  ⟨mem_NP, hard_of_between (fun _ h => h.2.2.2.2) (fun _ h => h)⟩

end XorChoice

end Cslib.Complexity
