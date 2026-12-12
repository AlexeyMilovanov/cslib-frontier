/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Cycle-Cover Verification for Finite Rotation Systems

Provides computable list-based cyclic adjacency helpers (`listCyclicNext`, `listCyclicPrev`),
explicit rotation-system construction from local next/prev neighbor functions (`rotOfNext`), and
a certificate theorem (`faceSet_of_cycle_cover`) that identifies the exact `dartFaceSet R` and
face-length distribution of a finite rotation system from a `Bool`-checked list of vertex cycles.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.listNextElem`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.listCyclicNext`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.listCyclicPrev`: cyclic successor and predecessor
  in a list of neighbors.
* `Cslib.Combinatorics.PlanarAndRotationSystems.rotOfNext`: builds a `GraphRotationSystem` from
  mutually inverse next/prev neighbor maps with transitive single-orbit action.
* `Cslib.Combinatorics.PlanarAndRotationSystems.cyclePairs`: consecutive cyclic pairs `(a, b)`
  along a vertex list.
* `Cslib.Combinatorics.PlanarAndRotationSystems.validFaceCycleBool`: `Bool` verifier checking that
  a vertex cycle follows a given face-successor map `facePair`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.FaceCycleCoverSpec`: structured specification
  identifying `permOrbitCount (faceNext R)`, individual dart faces, and face-length multiplicities.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.faceSet_of_cycle_cover`: certifies
  `FaceCycleCoverSpec` whenever a list of valid face cycles covers all darts with exact total
  length `Fintype.card G.Dart`.

## Implementation notes

`validFaceCycleBool` avoids constructing heavy `Decidable` instances over `Finset` orbits inside
kernel `decide`, allowing explicit embeddings of `K_5`, `K_{3,3}`, `K_7`, the five Platonic
solids, and the `46`-vertex Grinberg graph to be certified quickly.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

universe u

section CycleCoverTools

/-- Cyclic successor of `w` in a nonempty list whose head is `hd` (returns `w` if absent). -/
@[expose] def listNextElem {α : Type*} [DecidableEq α] : List α → α → α → α
  | [], _, w => w
  | [a], hd, w => if a = w then hd else w
  | a :: b :: rest, hd, w => if a = w then b else listNextElem (b :: rest) hd w

/-- Cyclic successor of `w` in `l`, wrapping from the last element back to the head. -/
@[expose] def listCyclicNext {α : Type*} [DecidableEq α] (l : List α) (w : α) : α :=
  match l with
  | [] => w
  | hd :: _ => listNextElem l hd w

/-- Cyclic predecessor of `w` in `l`, implemented via `listCyclicNext l.reverse`. -/
@[expose] def listCyclicPrev {α : Type*} [DecidableEq α] (l : List α) (w : α) : α :=
  listCyclicNext l.reverse w

/-- Consecutive directed pairs `(a, b)` around a cyclic list, wrapping the last element back to
the head. -/
@[expose] def cyclePairs {α : Type*} : List α → List (α × α)
  | [] => []
  | hd :: tl => go hd (hd :: tl)
where
  /-- Accumulates consecutive pairs while remembering the cyclic wrap-around head `hd`. -/
  go (hd : α) : List α → List (α × α)
    | [] => []
    | [a] => [(a, hd)]
    | a :: b :: rest => (a, b) :: go hd (b :: rest)

private lemma cyclePairs_length {α : Type*} (l : List α) : (cyclePairs l).length = l.length := by
  cases l with
  | nil => rfl
  | cons hd tl =>
    change (cyclePairs.go hd (hd :: tl)).length = (hd :: tl).length
    suffices ∀ xs : List α, (cyclePairs.go hd xs).length = xs.length from this (hd :: tl)
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' => simp [cyclePairs.go, ih]

section FaceCover

variable {V : Type u} [DecidableEq V]

/-- `Bool` verifier checking that a vertex cycle `c` is nonempty and closed under `facePair`. -/
@[expose] def validFaceCycleBool (facePair : V × V → V × V) (c : List V) : Bool :=
  let ps := cyclePairs c
  match ps with
  | [] => false
  | hd :: _ => check facePair hd ps
where
  /-- Checks each consecutive directed pair against `facePair`, wrapping the last pair back to
  `hd`. -/
  check (facePair : V × V → V × V) (hd : V × V) : List (V × V) → Bool
    | [] => true
    | [p] => decide (facePair p = hd)
    | p :: q :: rest => decide (facePair p = q) && check facePair hd (q :: rest)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Constructs a `GraphRotationSystem G` from mutually inverse next/prev neighbor maps whose
iterates act transitively on the neighbors of each vertex. -/
@[expose] def rotOfNext (nxt prv : V → V → V)
    (hnxt_adj : ∀ u v, G.Adj u v → G.Adj u (nxt u v))
    (hprv_adj : ∀ u v, G.Adj u v → G.Adj u (prv u v))
    (hleft : ∀ u v, G.Adj u v → prv u (nxt u v) = v)
    (hright : ∀ u v, G.Adj u v → nxt u (prv u v) = v)
    (horb : ∀ u v w, G.Adj u v → G.Adj u w → ∃ k : ℕ, (nxt u)^[k] v = w) :
    GraphRotationSystem G :=
  { rot :=
      { toFun := fun d => ⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩
        invFun := fun d => ⟨(d.fst, prv d.fst d.snd), hprv_adj _ _ d.adj⟩
        left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hleft _ _ d.adj))
        right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hright _ _ d.adj)) }
    rot_fst := fun _ => rfl
    rot_single_orbit := fun d₁ d₂ hfst => by
      have hiter : ∀ k : ℕ,
          (fun d : G.Dart =>
            (⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩ : G.Dart))^[k] d₁ =
          ⟨(d₁.fst, (nxt d₁.fst)^[k] d₁.snd), by
              induction k with
              | zero => exact d₁.adj
              | succ m ihm =>
                rw [Function.iterate_succ_apply']
                exact hnxt_adj _ _ ihm⟩ := by
        intro k
        induction k with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm]
          apply SimpleGraph.Dart.ext
          apply Prod.ext <;> simp [Function.iterate_succ_apply']
      have hadj2 : G.Adj d₁.fst d₂.snd := hfst ▸ d₂.adj
      obtain ⟨k, hk⟩ := horb d₁.fst d₁.snd d₂.snd d₁.adj hadj2
      refine (mem_permOrbitFinset_iff _ d₁ d₂).mpr ⟨k, ?_⟩
      change (fun d : G.Dart =>
        (⟨(d.fst, nxt d.fst d.snd), hnxt_adj _ _ d.adj⟩ : G.Dart))^[k] d₁ = d₂
      rw [hiter k]
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hk) }

private lemma validFaceCycleBool_spec (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hfp : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    {c : List V} (hval : validFaceCycleBool facePair c = true)
    (hadj : ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd) :
    ∀ p ∈ cyclePairs c,
      ∃ d₀ : G.Dart, d₀.toProd = p ∧
        (permOrbitFinset (faceNext R) d₀).image SimpleGraph.Dart.toProd =
          (cyclePairs c).toFinset := by
  let ps := cyclePairs c
  have hps_ne : ps ≠ [] := by
    intro h
    have hc0 : cyclePairs c = [] := h
    simp only [validFaceCycleBool, hc0] at hval
    exact Bool.noConfusion hval
  cases hps_eq : ps with
  | nil => exact absurd hps_eq hps_ne
  | cons hd tl =>
    have hcheck : validFaceCycleBool.check facePair hd (hd :: tl) = true := by
      simpa only [validFaceCycleBool, ps, hps_eq] using hval
    -- Unpack the sequential `check` verifier into an indexed successor relation.
    have hstep_all : ∀ {xs : List (V × V)},
        validFaceCycleBool.check facePair hd xs = true →
        ∀ (i : ℕ) (hi : i < xs.length),
          facePair xs[i] = if h : i + 1 < xs.length then xs[i + 1] else hd := by
      intro xs
      induction xs with
      | nil =>
        intro _ i hi
        exact absurd hi (Nat.not_lt_zero i)
      | cons a rest ih =>
        cases rest with
        | nil =>
          intro hchk i hi
          have hi0 : i = 0 := by
            simp at hi
            omega
          subst hi0
          simp only [validFaceCycleBool.check, decide_eq_true_eq] at hchk
          simpa using hchk
        | cons b rest' =>
          intro hchk i hi
          simp only [validFaceCycleBool.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · simp [hchk.left]
          · have hi' : i - 1 < (b :: rest').length := by
              simp at hi ⊢
              omega
            have hrec := ih hchk.right (i - 1) hi'
            have hidx : (a :: b :: rest')[i] = (b :: rest')[i - 1] := by
              cases i with
              | zero => omega
              | succ m => rfl
            rw [hidx, hrec]
            by_cases h1 : i + 1 < (a :: b :: rest').length
            · have h2 : i - 1 + 1 < (b :: rest').length := by
                simp at h1 ⊢
                omega
              rw [dite_eq_left h2, dite_eq_left h1]
              cases i with
              | zero => omega
              | succ m => rfl
            · have h2 : ¬ i - 1 + 1 < (b :: rest').length := by
                simp at h1 ⊢
                omega
              rw [dite_eq_right h2, dite_eq_right h1]
    have hget : ∀ (i : ℕ) (hi : i < (hd :: tl).length),
        facePair (hd :: tl)[i] =
          if h : i + 1 < (hd :: tl).length then (hd :: tl)[i + 1] else hd :=
      hstep_all hcheck
    -- Show iterates of `faceNext R` from `dhd` trace `hd :: tl` periodically.
    have hhd_mem : hd ∈ cyclePairs c := by
      change hd ∈ ps
      rw [hps_eq]
      exact List.mem_cons_self
    have hhd_adj : G.Adj hd.fst hd.snd := hadj hd hhd_mem
    let dhd : G.Dart := ⟨hd, hhd_adj⟩
    have hiter_hd : ∀ (k : ℕ) (hk : k < (hd :: tl).length),
        ((faceNext R)^[k] dhd).toProd = (hd :: tl)[k] := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm : m < (hd :: tl).length := by omega
        rw [Function.iterate_succ_apply', ← hfp, ih hm, hget m hm, dite_eq_left hk]
    have hper : ((faceNext R)^[(hd :: tl).length] dhd).toProd = hd := by
      have hlen_pos : 1 ≤ (hd :: tl).length := by simp
      have hprev : (hd :: tl).length - 1 < (hd :: tl).length := by omega
      have hsucc : (hd :: tl).length - 1 + 1 = (hd :: tl).length := by omega
      rw [← hsucc, Function.iterate_succ_apply', ← hfp, hiter_hd _ hprev, hget _ hprev]
      simp
    have hper_d : (faceNext R)^[(hd :: tl).length] dhd = dhd := SimpleGraph.Dart.ext _ _ hper
    have horb_hd :
        (permOrbitFinset (faceNext R) dhd).image SimpleGraph.Dart.toProd =
          (hd :: tl).toFinset := by
      ext q
      rw [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨d, hd_m, rfl⟩
        obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) dhd d).mp hd_m
        have hlen_pos : 0 < (hd :: tl).length := by simp
        rw [← Function.IsPeriodicPt.iterate_mod_apply hper_d k, hiter_hd _ (Nat.mod_lt k hlen_pos)]
        exact List.getElem_mem _
      · intro hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        exact ⟨(faceNext R)^[i] dhd, (mem_permOrbitFinset_iff _ dhd _).mpr ⟨i, rfl⟩,
          hiter_hd i hi⟩
    intro p hp
    have hp' : p ∈ hd :: tl := hps_eq ▸ hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    refine ⟨(faceNext R)^[i] dhd, hiter_hd i hi, ?_⟩
    have hsame : permOrbitFinset (faceNext R) ((faceNext R)^[i] dhd) =
        permOrbitFinset (faceNext R) dhd :=
      permOrbitFinset_eq_of_mem ((mem_permOrbitFinset_iff _ dhd _).mpr ⟨i, rfl⟩)
    rw [hsame, horb_hd, ← hps_eq]

/-- Structured certificate describing the dart-face orbits of `R` from an explicit cycle cover
`cycles`. -/
structure FaceCycleCoverSpec (R : GraphRotationSystem G) (cycles : List (List V)) : Prop where
  /-- The number of dart-face orbits equals `cycles.length`. -/
  orbit_count : permOrbitCount (faceNext R) = cycles.length
  /-- Every dart-face orbit matches the directed pair finset and length of a cycle in `cycles`. -/
  face_eq : ∀ O ∈ dartFaceSet R,
    ∃ c ∈ cycles, O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧ O.card = c.length
  /-- For every `k`, the number of `k`-gonal faces matches the number of length-`k` cycles. -/
  card_filter_eq : ∀ k : ℕ,
    ((dartFaceSet R).filter fun O => O.card = k).card =
      (cycles.filter fun c => decide (c.length = k)).length

/-- Fast certificate lemma: if a list of vertex-cycles `cycles` consists of valid `faceNext R`
cycles whose dart pairs cover all darts of `G` with total length `Fintype.card G.Dart`,
then `dartFaceSet R` is in length-preserving bijection with `cycles` and
`permOrbitCount (faceNext R) = cycles.length`. -/
lemma faceSet_of_cycle_cover (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hfp : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    (cycles : List (List V))
    (hvalid : ∀ c ∈ cycles, validFaceCycleBool facePair c = true)
    (hadj : ∀ c ∈ cycles, ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd)
    (hcover : ∀ d : G.Dart, ∃ c ∈ cycles, d.toProd ∈ cyclePairs c)
    (hsum : (cycles.map List.length).sum = Fintype.card G.Dart) :
    FaceCycleCoverSpec R cycles := by
  -- Flatten all cycle pairs and deduce `Nodup` from covering `Fintype.card G.Dart` elements.
  let flat : List (V × V) := (cycles.map cyclePairs).flatten
  have hflat_len : flat.length = Fintype.card G.Dart := by
    rw [List.length_flatten, List.map_map]
    have hmap : List.length ∘ (@cyclePairs V) = List.length := funext cyclePairs_length
    rw [hmap, hsum]
  have hflat_cov :
      (Finset.univ : Finset G.Dart).image SimpleGraph.Dart.toProd ⊆ flat.toFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, -, rfl⟩
    obtain ⟨c, hc, hpc⟩ := hcover d
    rw [List.mem_toFinset]
    exact List.mem_flatten.mpr ⟨cyclePairs c, List.mem_map.mpr ⟨c, hc, rfl⟩, hpc⟩
  have hflat_card_ge : Fintype.card G.Dart ≤ flat.toFinset.card := by
    have h1 := Finset.card_le_card hflat_cov
    rw [Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, Finset.card_univ] at h1
    exact h1
  have hflat_nodup : flat.Nodup := by
    have hle := List.toFinset_card_le flat
    have heq : flat.toFinset.card = flat.length := by omega
    rw [← List.dedup_eq_self]
    apply List.Sublist.eq_of_length (List.dedup_sublist flat)
    have h1 := List.toFinset_card_of_nodup (List.nodup_dedup flat)
    rw [List.toFinset_dedup] at h1
    exact h1.symm.trans heq
  have hnodup_c : ∀ c ∈ cycles, (cyclePairs c).Nodup := fun c hc =>
    (List.nodup_flatten.mp hflat_nodup).left (cyclePairs c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hpw_disj : cycles.Pairwise fun c₁ c₂ =>
      Disjoint (cyclePairs c₁).toFinset (cyclePairs c₂).toFinset := by
    have hpw := (List.nodup_flatten.mp hflat_nodup).right
    rw [List.pairwise_map] at hpw
    exact hpw.imp fun h => by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact h (List.mem_toFinset.mp hp1) (List.mem_toFinset.mp hp2)
  have hcycles_ne : ∀ c ∈ cycles, ∃ p, p ∈ cyclePairs c := fun c hc => by
    have hv := hvalid c hc
    cases h : cyclePairs c with
    | nil => simp [validFaceCycleBool, h] at hv
    | cons p _ => exact ⟨p, List.mem_cons_self⟩
  -- Match each cycle in `cycles` with a dart-face orbit in `dartFaceSet R` and vice versa.
  have horb_of_c : ∀ c ∈ cycles,
      ∃ O ∈ dartFaceSet R,
        O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧ O.card = c.length := by
    intro c hc
    obtain ⟨p, hp⟩ := hcycles_ne c hc
    obtain ⟨d₀, -, himg⟩ :=
      validFaceCycleBool_spec R facePair hfp (hvalid c hc) (hadj c hc) p hp
    refine ⟨permOrbitFinset (faceNext R) d₀,
      Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩, himg, ?_⟩
    rw [← Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, himg,
      List.toFinset_card_of_nodup (hnodup_c c hc), cyclePairs_length]
  have hc_of_orb : ∀ O ∈ dartFaceSet R,
      ∃ c ∈ cycles,
        O.image SimpleGraph.Dart.toProd = (cyclePairs c).toFinset ∧ O.card = c.length := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
    obtain ⟨c, hc, hdc⟩ := hcover d
    obtain ⟨d₀, hd₀_val, himg⟩ :=
      validFaceCycleBool_spec R facePair hfp (hvalid c hc) (hadj c hc) d.toProd hdc
    have hd_eq : d₀ = d := SimpleGraph.Dart.ext _ _ hd₀_val
    subst hd_eq
    refine ⟨c, hc, himg, ?_⟩
    rw [← Finset.card_image_of_injective _ SimpleGraph.Dart.toProd_injective, himg,
      List.toFinset_card_of_nodup (hnodup_c c hc), cyclePairs_length]
  -- Transfer cardinalities via the injective map `O ↦ O.image Dart.toProd`.
  let fC : List V → Finset (V × V) := fun c => (cyclePairs c).toFinset
  have hfC_inj : (cycles.map fC).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · have hpw_ne : cycles.Pairwise fun c₁ c₂ => fC c₁ ≠ fC c₂ := by
        refine hpw_disj.imp_of_mem fun {c₁ c₂} hc₁ _ hdisj heq => ?_
        obtain ⟨p, hp⟩ := hcycles_ne c₁ hc₁
        have hp2 : p ∈ (cyclePairs c₂).toFinset := by
          change p ∈ fC c₂
          rw [← heq]
          exact List.mem_toFinset.mpr hp
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hp) hp2
      exact List.pairwise_iff_getElem.mp hpw_ne |> fun h => by
        intro c₁ hc₁ c₂ hc₂ heq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (h i j hi hj hlt)
        · rfl
        · exact absurd heq.symm (h j i hj hi hgt)
    · have hnodup_cy : cycles.Nodup := by
        rw [List.Nodup, List.pairwise_iff_getElem]
        intro i j hi hj hlt heq
        have hdisj := List.pairwise_iff_getElem.mp hpw_disj i j hi hj hlt
        obtain ⟨p, hp⟩ := hcycles_ne cycles[i] (List.getElem_mem hi)
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hp)
          (heq ▸ List.mem_toFinset.mpr hp)
      exact hnodup_cy
  have himg_eq :
      (dartFaceSet R).image (Finset.image SimpleGraph.Dart.toProd) = (cycles.map fC).toFinset := by
    ext S
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨O, hO, rfl⟩
      obtain ⟨c, hc, himg, -⟩ := hc_of_orb O hO
      exact ⟨c, hc, himg.symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨O, hO, himg, -⟩ := horb_of_c c hc
      exact ⟨O, hO, himg⟩
  have hcnt : permOrbitCount (faceNext R) = cycles.length := by
    change (dartFaceSet R).card = cycles.length
    rw [← Finset.card_image_of_injective _
      (Finset.image_injective SimpleGraph.Dart.toProd_injective),
      himg_eq, List.toFinset_card_of_nodup hfC_inj, List.length_map]
  refine ⟨hcnt, hc_of_orb, fun k => ?_⟩
  have hfilt_eq :
      ((dartFaceSet R).filter fun O => O.card = k).image (Finset.image SimpleGraph.Dart.toProd) =
      ((cycles.filter fun c => decide (c.length = k)).map fC).toFinset := by
    ext S
    rw [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨O, hOf, rfl⟩
      rcases Finset.mem_filter.mp hOf with ⟨hO, hcard⟩
      obtain ⟨c, hc, himg, hclen⟩ := hc_of_orb O hO
      exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true (hclen.symm.trans hcard)⟩, himg.symm⟩
    · rintro ⟨c, hcf, rfl⟩
      rcases List.mem_filter.mp hcf with ⟨hc, hclen⟩
      obtain ⟨O, hO, himg, hOcard⟩ := horb_of_c c hc
      exact ⟨O, Finset.mem_filter.mpr ⟨hO, hOcard.trans (of_decide_eq_true hclen)⟩, himg⟩
  have hsub_nodup : ((cycles.filter fun c => decide (c.length = k)).map fC).Nodup :=
    hfC_inj.sublist ((List.filter_sublist).map fC)
  rw [← Finset.card_image_of_injective _ (Finset.image_injective SimpleGraph.Dart.toProd_injective),
    hfilt_eq, List.toFinset_card_of_nodup hsub_nodup, List.length_map]

end FaceCover

end CycleCoverTools

end Cslib.Combinatorics.PlanarAndRotationSystems
